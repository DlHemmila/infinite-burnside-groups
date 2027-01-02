# The even half: multiples of 8 from 312

This page is a guide to the Lean proof in `InfiniteBurnside/Even`. It explains the steps and names the main files in which each of them is proved. It is not a complete written proof: many estimates are only stated here, and their proofs are in the files. The last part shows how this half gives, together with the odd half, every even exponent from 366 on.

File names without a folder, such as `Runs.lean`, refer to `InfiniteBurnside/Even`.

## What is proved

The **free Burnside group** B(m, n) has m generators, and its only relations are wⁿ = 1 for every product w of generators and their inverses. Burnside asked in 1902 whether such a group must be finite. The number n is the **exponent**.

> **Theorem.** If n is a multiple of 8 and n ≥ 312, then B(2, n) is infinite.

```lean
theorem EB.infinite_free_burnside {n : ℕ} (hn : 311 < n) (d : 8 ∣ n) :
    Infinite (FreeGroup Bool ⧸ Subgroup.normalClosure {x : FreeGroup Bool | ∃ w, x = w ^ n})
```

It is in `Result.lean`. `Bool` has two elements, so `FreeGroup Bool` is the free group on two generators. More generators are treated at the end of this page.

## The idea

Adding all relations wⁿ = 1 at once is hopeless to follow, so we add them in stages. We start with the free group, where no relations hold, and in each stage we kill the n-th powers of the *simplest* periodic motions that are still left, those that contain no long repetition of a shorter one. At every stage each pair of group elements is joined by one chosen path. The chosen paths obey two comparison rules, exchange and fork. We also carry along two rules about the elements that preserve a line, and the existence of axes. The main work is to show that the quotient has chosen paths with the same rules, with the same constants. Then the process never breaks down. In the limit every n-th power is trivial, while infinitely many elements that were different at the start are still different.

## The numbers

All lengths along a periodic path are measured in **laps**, where a lap is one period. These constants occur below:

| laps | role |
| ---: | --- |
| 6 | an element that fixes six laps of a line fixes the whole line |
| 7 | two paths that share seven laps can be exchanged |
| 15 | length of a *block*, the piece along which a path can be controlled when it forks |
| 34, 46 | the two *gates* of the clock |
| 53 | a run of this length along another current line decides a reading |
| 77 | above this distance, one line hides what lies behind it |
| n/2 | half a turn |

The main condition is that half a turn is longer than twice the hiding distance: n/2 > 2 · 77, that is n > 308. The Lean files assume 311 < n. For multiples of 8 both conditions begin at 312.

## The proof, step by step

### 1. Paths, lines, and the rules

*`Seg.lean`, `PathSys.lean`*

A stage is a group G acting on a graph. For any two elements a, b of G there is a chosen finite path P(a, b). The choice is respected by the action of G, and P(b, a) is P(a, b) read backwards. The path P(a, b) is empty exactly if a = b, and only finitely many elements of G fix a given vertex of the graph. This is a **path system**.

A **line** is a path that is infinite in both directions, is shifted along itself by some element of G, and has all its finite pieces on chosen paths. Its shortest shift is its lap. A **block** is a piece of at least 15 laps. (In the Lean files the predicate `Blk` stands for a piece of at least seven laps, as it is used for the exchange.) The structure `Rules` contains four rules:

* **Exchange.** If P(a, b) and P(a′, b′) share a piece of 7 laps of a line, then P(a, b′) follows P(a, b) up to that piece and P(a′, b′) after it.
* **Fork.** Let P(a, b) contain a block of a line, and mark a gap of at least 4 laps in it, such that the gap has at least 8 laps together with the part before it, and also together with the part behind it. Then for every third element z, either P(a, z) starts like P(a, b) up to the gap, or P(z, b) ends like P(a, b) from the gap on.
* **Six laps.** An element that fixes six consecutive laps of a line fixes the line.
* **Powers.** If u shifts a line by j laps, then uⁿ is the jn-th power of the element that shifts it by one lap.

In addition, every element whose n-th power is not 1 shifts some line. Such a line is an **axis** of the element.

### 2. The start

*`FreeStack.lean`, `FreeRules.lean`, `FreeAxis.lean`, `Start.lean`*

The first stage is the free group on two generators. Its graph is a tree, and P(a, b) is the shortest path. In a tree, two paths can be exchanged at any common edge, and three points span a tripod, which gives the fork rule without any loss. Only the element 1 has finite order.

### 3. Two lines cannot run together for long

*`Runs.lean`, `Markers.lean`*

If two different lines have laps of length r ≤ s, they share fewer than 7r + s edges. Otherwise their two shifts would commute on six laps of the shorter line, and by the rule of six laps the lines would be equal.

We call a line **current** if it contains no block of a line with a shorter lap. These are the lines that are treated in this stage. All others are **later** lines. Two different current lines share fewer than 15 laps of either. A later line contains blocks of current lines, whose laps are less than an eighth of its own. They serve as marks along the later line.

### 4. Looking at a line from outside

*`Coord.lean`, `Rays.lean`, `Leave.lean`, `After.lean`, `Common.lean`*

By the fork rule, paths to points far out on a line settle down, so there are also paths to the two ends of a line. Take a current line X and a point z. The two paths from the ends of X to z first run along X, leave it, and finally come together. The two places where they leave X, cut where necessary with the help of the beginning of the common final part, determine a *position* of z on X (`bt` in `Common.lean`). This position is not yet good enough. If z is replaced by the two ends of another current line U, the two positions may differ by several laps, and we need one value for the whole line U.

### 5. The clock

*`ThueMorse.lean`, `Signal.lean`, `Sigs.lean`, `Both.lean`, `Long.lean`*

So positions are corrected to **readings**. Here z is a group element or an end of a current line other than X. A **signal** of z is a run of at least 34 laps along a current line different from X. It lies on the common final part of the two paths to z and starts at a place where it cannot be extended backwards. A signal offers two possible values, and it has a **gate** of 34 or 46 laps. If z follows the line at least up to the gate, it takes one value, otherwise the other. The values are arranged so that the two ends of the next line cannot end up with different readings.

*The exact rule* (`Sigs.lean`). The signals of z are taken in the order in which they occur, and some of them form the **chain** of z. If V is a signal of z, the end of V towards which z follows V is its *front end*, the other one its *back end*.

* The chain begins with the first signal of z, if the two ends of this line have different positions. Otherwise there is no chain, and the reading of z is its position.
* Let U be the last line of the chain so far, with gate g, and let V be the next signal of z. Then V joins the chain if it passes the **link test**, that is, if one of the following holds:
  * z does *not* follow U for g laps, but the path to the back end of V does;
  * z follows U for g laps, but the path to the back end of V does *not* follow U for 34 laps.

  If V does not pass the test, the chain ends with U.
* Each line of the chain has two values A and B. For the first line, A is the mean of the positions of its two ends, and B is the position of its front end, which is also the position of z. When V joins after U, its value B is the one that z takes at U, and its value A is the other value of U.
* The reading of z is decided at the last line of the chain. It is A if z follows this line up to its gate, and B if not.
* The gate of U depends on a number c. Count the earlier lines of the chain that have the same lap length as U, going back only to the last one with a longer lap. The gate is 34 if the term with number c of the **Thue–Morse sequence** 0110 1001 1001 0110 … is 0, and 46 if it is 1. The numbering starts with c = 0, and the term with number c is the parity of the number of ones in the binary form of c.

The result:

* both ends of every current line other than X have the same reading on X (`Both.lean`);
* if the common final part of the two paths to z follows such a line for 53 laps, then z has the reading of that line on X (`Long.lean`).

Why the gates follow the Thue–Morse sequence becomes clear in the next step.

### 6. Seven laps fix a reading

*`Win.lean`, `Strong.lean`, `Gate.lean`, `Window.lean`*

> **Window lemma.** Let X be a current line, and let two paths from the same end of X lead to targets other than the two ends of X. If the paths run together until they have followed a later line for 55/8 laps, then their targets have the same reading on X.

The reason in short: a current line that stays on the later line for 53 laps fixes the reading by itself. If the later line contains no 34 laps of a current line, then no signal lies entirely on it. Signals that begin before it and cross the place where it is entered are covered by the exact form below. In between, the same signals return with every lap of the later line, and two targets could get different readings only if the gates repeated in a way in which the Thue–Morse sequence never repeats.

*The exact form.* Let Y be the later line with lap length R, and let w be the place where the common piece of Y begins. A **marker** is a piece of Y that consists of a given number of laps of a current line Z and cannot be extended backwards. Let r be the lap length of Z. Markers return with every lap of Y, so some marker of the chosen kind starts at a place σ with w < σ ≤ w + R. There are three kinds of markers (`KK` in `Window.lean`):

| what Y contains | marker | the reading is fixed after |
| --- | --- | --- |
| 53 laps of some current line | 53 laps of it | (σ − w) + R + 53r |
| not 53, but 34 laps of some current line | 34 laps, with r as large as possible | (σ − w) + 5R + 15r |
| no 34 laps of a current line | 15 laps | (σ − w) + 4R + 15r |

If N laps of Z lie on Y, then (N − 7)r < R by step 3. So r is less than R/46, R/27 and R/8 in the three cases. Therefore each of these lengths is at most 55/8 laps of Y.

In the second case, look at the places on Y where a run of at least 34 laps of a line with the maximal lap length r starts, that is, where it cannot be extended backwards. Let p be the number of these starts in one lap of Y (`Str`, `Big` and `Kn` in `Strong.lean`). If the chains of both targets end before the window does, they are the same, and so are the readings. Otherwise one chain runs through the whole window, and the runs that start far enough inside the window, together with the signals that follow them, belong to it. At each of these runs the next signal has a lap of length at most r, and then the link test says: the gate is 46 if the path to the back end of the next signal follows the run for 34 laps, and it is 34 if not (`gate_iff` in `Gate.lean`). One lap of Y later the back end of the next signal sees the same (`bk_per`), so the gate there is the same too (`gate_per`). From each of these runs to the next one the number c goes up by one. So p + 1 consecutive terms of the Thue–Morse sequence would agree with the terms p places later. By a classical theorem of Thue, proved in `ThueMorse.lean`, this never happens.

Since 55/8 < 7, the window is shorter than the 7 laps in the exchange rule. This is why the exchange rule can reproduce itself.

### 7. Distances and full turns

*`Move.lean`, `Trans.lean`, `Origin.lean`, `Read.lean`, `Rot.lean`*

Readings are rounded, in a way that respects the symmetries: seen from a suitable origin on the line, to the nearest whole lap, and in case of an exact tie to the half lap between (`rd` in `Origin.lean`). From now on the objects are the elements of G and the current lines. A reading on X is used only for objects different from X. Write d_X(a, b) for the distance of the readings of a and b on X. The structure `Rot` collects what is needed from here on, with lengths counted in half laps. Besides the condition 311 < n it says how readings and full turns (see below) behave under the action of G, and it contains three estimates. In the first two, U and X are two different current lines and z is different from both. In the third, U is different from a and b.

* If d_U(X, z) is more than 77 laps, then z and U have the same reading on X. So a line with a long distance hides what lies behind it.
* If d_U(X, z) is more than 31 laps, then z and U have readings on X that differ by at most 20 laps.
* For given a and b only finitely many lines U have d_U(a, b) above 77 laps.

Choose an element that shifts X by one lap. Its n-th power is the **full turn** about X in this direction. By the powers rule it does not depend on the choice. Let D be the subgroup generated by the full turns about all current lines. The next stage is the quotient G/D.

### 8. What the full turns do

*`Peaks.lean`, `Kernel.lean`, `Chain.lean`, `Free.lean`*

A pair (a, b) is **tight** if no distance d_X(a, b) is more than half a turn. Here X runs through the current lines other than a and b. Such a line with exactly half a turn is a **tie** of the pair. By full turns about suitable lines every pair can be made tight. This ends, because a suitable full turn about a line with more than half a turn lowers an **energy**. The energy of (a, b) is a whole number, the sum of max(0, d_X(a, b) − 108 laps) over all current lines X other than a and b, counted in half laps. Only finitely many terms are not zero. Here a and b may be elements of G or current lines. Two ways to lower the energy can always be joined without passing a higher level. This gives (`Kernel.lean`):

* two tight pairs with the same image in the quotient differ, after moving one of them by an element of D, only by turns at ties, where both directions are equally long;
* the only elements of D that preserve a current line X are the full turns about X itself and their powers, and no element of D other than 1 fixes a point.

It also follows that D contains no element of finite order except 1 (`Free.lean`).

### 9. The new paths

*`Joint.lean`, `Graph.lean`, `NewSys.lean`, `Lift.lean`, `Newline.lean`, `Newline2.lean`*

To join two elements of G/D, lift them to a tight pair. In short, the path of this pair is cut at its ties. Each tie becomes one new edge, and between two ties we keep what all the old paths there have in common.

In detail, let u and v be the two objects, elements of G or current lines.

* If u = v, the new path is empty.
* If the pair has a tie X, its new path is the path of (u, X), then a **crossing edge** for X, then the path of (X, v). The two parts are cut in the same way, until no ties are left. The crossing edge records the line X and the positions on its two sides only up to full turns. So it does not tell in which direction the half-turn was made.
* If u ≠ v and the pair has no tie, take the old paths from u to v, and if u or v is a line, those for both of its ends. If they have a common piece that contains seven laps of a line, the longest such piece is used. If u is a line, one more edge is added where the piece leaves it, and if v is a line, one where the piece enters it (`Mx` in `Joint.lean`, `jt` in `Graph.lean`).
* If u ≠ v, the pair has no tie, and there is no such common piece, the new path is a single **corner edge**.

Finally everything is taken modulo D. By step 8 the result does not depend on the lift. Note that a path can change even if there is no tie: a nonempty path between two elements of G that contains no seven laps of any line becomes one corner edge.

A line of the new stage either contains a crossing edge in every lap, or comes from a later line of the old stage with a lap of the same length. So all current lines are gone.

### 10. The exchange rule survives

*`Reads.lean`, `Splice.lean`, `Exch.lean`*

Let two new paths share 7 laps of a line. If the shared piece contains a tie, the paths can be recombined there, because the two sides of a tie do not influence each other. If not, the piece comes from 7 laps of a later line, and we recombine the old paths there. Take a current line on which the new pair has a distance of half a turn or more. Then, seen from one of the two sides, there is a long run along this line that ends at least two laps of the later line before the end of the shared piece (`early_or` in `Reads.lean`). The two targets in question have the same reading on it (`early_same`). There are two cases. If the run begins before the shared piece or at its start, this is the window lemma. If it begins inside the piece, the next lap of the later line contains a translate of the run, and 61 laps of this translate are enough to give both targets the same reading (`same_long`). So the new pair is tight again and has the expected ties.

### 11. The fork rule survives

*`Fork1.lean` to `Fork6.lean`, `Balance.lean`, `Flank.lean`, `Tighten.lean`*

If the block contains a crossing edge, it comes back with every lap, and we can choose three of them in the gap of 4 laps. The middle one decides on which side the third point z lies (`Fork6.lean`). Otherwise choose a piece of exactly 15 laps in the block, suitably placed around the gap. This piece comes from 15 laps of a later line. Positions on it are counted in laps from the side of a. In short: what leaves the block within the first 7 laps from the side of a, but behind the first marker, is seen from the side of b for at least 15 − 7 − 9/8 = 55/8 laps, exactly what the window lemma needs.

More exactly (`Lf.step` in `Fork3.lean`): count places in edges on the path from a to b. Let w be the place where the block begins and R the lap length of the later line. Take the marker of step 6, of whichever of the three kinds it is, and let σ be its beginning and r the lap length of its line. Only its first 15 laps are used here. Let c be a place with σ + 15r ≤ c ≤ w + 7R. If the path from a to some target does not follow the path from a to b up to c, then the path from b to this target follows it back to every place F with F ≥ c + 9R/8.

On each side two places are fixed: a guard E at or beyond the end of the first 15 laps of the marker, and a reading place D, at E or behind it, that is far enough for the window lemma. The inequalities in `sides` say that between the reading places of the two sides there is still room for 9/8 laps, and between the guards room for 31/8 laps. By the first, every target is read correctly from at least one side. By the second, both ends of a current line can be treated from a common side (`Lf.both`).

The two ends of a current line may leave the block at different places, but not far apart. This is why the guards need the larger room. The files `Balance.lean`, `Flank.lean` and `Tighten.lean` choose one lift of z and show that it keeps everything on one of the two sides, and that it can be turned into a tight pair without losing this.

### 12. Finite subgroups

*`Burn.lean`, `Near.lean`, `Small.lean`, `SmallOrbits.lean`, `Sect.lean`, `Conj.lean`, `Line.lean`, `LapRot.lean`, `Section.lean`, `Inh1.lean` to `Inh3.lean`, `Closure.lean`, `Final.lean`*

For large odd n all finite subgroups are cyclic. For even n they need not be: half-turns about different lines can commute, and new finite subgroups can appear when the quotient is taken. Lysenok described what stays under control. We carry along a version of his *Burnside structure* (`Brn` in `Burn.lean`). Its main parts are:

* Every element of finite order has a *rank*. In the quotient it keeps the rank of a lift of finite order, if there is one. Otherwise it gets a new rank, higher than all earlier ones. Conjugate elements have the same rank.
* Some finite subgroups are called *complete*. A complete subgroup C has a homomorphism to the dihedral group of order 2n, the symmetry group of a regular n-gon. So C acts by rotations and reflections on a circle with n marks, and the rotation by one mark occurs. The elements of highest rank in C are exactly those that act as nontrivial rotations.
* Every nontrivial finite subgroup F is contained in a complete subgroup C whose rank is attained by an element of F.
* *Extension and conjugacy.* If conjugation by some x maps such an F into C, then an element of C has the same effect on F. If x normalizes F and x² lies in F, this element can be chosen with the same square as x. If C and C′ are complete of the same rank, and conjugation by x maps F into C′, then some element has the same effect on F and maps C onto C′.
* Every element of finite order has order dividing n, and finite subgroups embed in products of dihedral groups.

After dividing by D, the line X becomes a circle of n laps. A finite subgroup A of G/D falls under one of two cases (`Sect.lean`, `Inh1.lean`):

* it lifts to a finite subgroup of G, and any two lifts are conjugate (`Conj.lean`);
* or it contains a nontrivial rotation of one of the new circles, and then it preserves this circle and no other.

*Small orbits* (`Near.lean`, `Small.lean`, `SmallOrbits.lean`). These arguments need a good point to start from. So one more property is carried along: for every finite subgroup F there is an element y such that for all f in F the path from y to fy contains no block. In the free group F is trivial, and there is nothing to show. In the quotient there are two cases again, in a weaker form that does not use the Burnside structure (`finite_or_circle` in `Section.lean`). If A lifts, the point for the lift can be kept, since paths without blocks stay without blocks. If A preserves the circle of X, take a point y as close to X as possible, that is, one for which the paths to the two ends of X separate as early as possible. For each element of A choose a representative that preserves X, and multiply it by a suitable power of the full turn about X, so that it moves y by at most half a turn in the reading on X. This changes nothing in the quotient. Then the path from y to its image contains no block in the quotient (`nb_new`, `circle_small`). Without blocks all distances between y and its images are at most 20 laps, and this is what the comparison of two lifts uses.

From the two cases, the small orbits and the extension and conjugacy properties of G, the whole structure passes to G/D (`Inh2.lean`, `Inh3.lean`; the induction over the stages is in `Closure.lean` and `Final.lean`).

### 13. Six conjugates

*`Stair.lean`, `Eight.lean`, `Six.lean`, `Normalizer.lean`, `Fusion.lean`, `Realize.lean`, `Torsion.lean`, `Stabilizer.lean`*

> **Theorem** (Lysenok for 16 | n, here for 8 | n). Let G have a Burnside structure of exponent n. If w, x⁻¹wx, …, x⁻⁵wx⁵ lie in a finite subgroup, then x⁻³wx³ = (x⁻¹wx) · w⁻¹ · (x⁻²wx²).

By this recursion all conjugates x⁻ʲwxʲ lie in the same finite subgroup. This gives the rule of six laps: if w fixes six laps of a line with shift x, the six conjugates all fix one common lap, and the elements that fix a given lap form a finite group.

*The induction* (`all_reg` and `chain_reduce` in `Six.lean`). Write wⱼ for x⁻ʲwxʲ. The theorem is proved in a stronger form, for six conjugates w₀, …, w₅ with a *normal part*: a finite subgroup M that contains the four inner ones w₁, …, w₄ and the squares of w₀ and w₅, and is normalized by w₀ and w₅. In the theorem itself M is the given finite subgroup. The induction runs over two numbers. The first is the sum of the highest ranks in ⟨M, w₀⟩ and in ⟨M, w₅⟩, the second is the number of elements of M.

Suppose the formula fails for w₀, …, w₅. By the second number we may assume that no smaller subgroup can take the place of M. Then in every complete subgroup that contains M and has the same rank as M, the elements w₁ and w₄ act as different reflections, while w₂ and w₃ act trivially. Lysenok's *staircase* (`Stair.lean`) is a way to remove the top level of rotations from a finite group without moving a given subgroup. We use it on the side with the higher rank, let us say that of w₀. It gives six new conjugates with the same M, for which the formula fails as well. The highest rank on the side of w₀ has become smaller, and on the other side it has not grown. So the first number has dropped.

*From 16 to 8* (`Eight.lean`). Here one needs a quarter-turn of the circle, a rotation by n/4 marks, that keeps certain elements inside certain subgroups. Let C be a complete subgroup and q the quarter-turn in C, that is, q = c^(n/4) for an element c of C that acts as the rotation by one mark. Fix a reflection of the circle, and let S be the group of all elements of C that act trivially or as this reflection.

> **Lemma** (`eighth`). Let 8 | n. Let E be a subgroup that contains the squares of all elements of S. Let k be an element of E ∩ C that acts trivially on the circle. Suppose there is a *partner*: an element v of C that acts as the fixed reflection and satisfies (k⁻¹v⁻¹kv)^(n/4) = 1. Then q⁻¹kq also lies in E.

If 16 divides n, then q is a fourth power, the partner is not needed, and a short calculation with one square is enough. If n/8 is odd, q is only the square of s = c^(n/8). Then k⁻¹(q⁻¹kq) is an odd power of a product of the inverse of one commutator and a second commutator, each of an element that acts trivially and an element of S. Such a commutator is a product of squares of elements of S, because x⁻¹y⁻¹xy = x⁻² (xy⁻¹)² y². So it lies in E, and its inverse too. The condition on the partner is used for the formula with the odd power. In `chain_reduce` the lemma is applied to w₃ or w₄, and the partner comes from the minimality of M or from the extension property in step 12.

The condition that k acts trivially is needed. This can be seen in the dihedral group alone, where the corresponding statement for arbitrary k is false: let C be the dihedral group of order 2n itself, v the fixed reflection, E = S = {1, v} and k = v, with v as its own partner. All other conditions hold. But conjugation by the quarter-turn takes v to another reflection, v times the half-turn, which is not in E.

*How the powers rule survives* (`Normalizer.lean`, `Fusion.lean`, `Realize.lean`, `Torsion.lean`, `Stabilizer.lean`). The theorem gives the rule of six laps in G/D, but not yet the powers rule. Let t be the j-th power of the element that shifts a line of G/D by one lap, and let K be the group of all elements that fix this line edge by edge. It is finite, and t normalizes it. Every other element with the same shift has the form kt with k in K, so we need (kt)ⁿ = tⁿ.

* There is an element c of finite order with ckc⁻¹ = tkt⁻¹ for all k in K. If t has finite order, take c = t. If not, then K lifts to G, because an element of infinite order cannot normalize a finite subgroup that does not lift. By the conjugacy of lifts, which uses the small orbits, some element of G acts on the lift as t acts on K. The same property in G, which is carried along, gives an element of finite order there, and c is its image.
* In G/D every element of finite order has trivial n-th power. Otherwise it would have an axis by step 14, which uses the rules and the existence of axes in G, but not the new powers rule. A positive power of it that is 1 would then make the edges along this axis repeat. So a chosen path would contain two equal long pieces, and exchanging them would make it shorter, which is impossible (`Torsion.lean`). Since c normalizes K, all elements kc have finite order too. So cⁿ = (kc)ⁿ = 1.
* Written out, (kt)ⁿt⁻ⁿ is a product of conjugates of k by powers of t. With c in place of t we get the same product. So (kt)ⁿt⁻ⁿ = (kc)ⁿc⁻ⁿ = 1.

In the first passage G is the free group, where only 1 has finite order. This case is simpler and is treated separately in `First.lean`.

**Step 13 is the only one that uses divisibility by 8.** The other steps need at most that n is a multiple of 4.

### 14. Axes

*`Compare.lean`, `OrbitCost.lean`, `Reduced.lean`, `Survival.lean`, `Axis.lean`, `HalfAxis.lean`, `Project.lean`, `Pivot.lean`, `Windows.lean`, `Recur.lean`, `Anchor.lean`, `AxesAfter.lean`*

Let an element of G/D have a nontrivial n-th power. Among its lifts to G choose one, g, such that seen from any current line X that g moves, the lines g⁻¹X and gX are at most half a turn apart. Such a lift exists (`reduced_in_coset` in `Reduced.lean`). To see this, look at all pairs of a lift and a current line for which the distance is too long. If there is no such pair, every lift will do. To each pair belongs a whole number, made from the energy of (X, gX) and this distance. Take a pair for which it is smallest. A suitable power of the full turn about X improves the lift at X. If the improved lift still had too long a distance at some line, which may be a different one, the comparison in `Compare.lean` would give a pair with a smaller number. If the distance is exactly half a turn for some X, the translates of X under powers of g are ties, and the ties with the paths between them form a new line that g shifts. Otherwise g shifts an old later line. If this line follows no current line for 129 laps, its image is a line of the new stage. If it does, the translates of that current line serve as fixed marks, from which the new line is built.

### 15. The limit

*`Induction.lean`, `Step.lean`, `Passage.lean`, `Standard.lean`, `Ranks.lean`, `Axis.lean`, `Limit.lean`, `Complete.lean`, `Result.lean`*

Steps 7 to 14 turn a stage into a next stage with the same rules. Starting from the free group we get an infinite sequence of stages.

*Every element settles.* Fix a word w. If it is a product of two words whose paths contain no block, then its path contains no run of 45 laps on any line, by the fork rule. Such a path can change in the next stage, but it does not get longer. So from some stage on all the paths of w have at most a fixed length. If the new path contains a block of a line with lap length r, then the old path contained a block of a line with lap length less than r/8. Going back stage by stage, a block that is still there after many stages would have needed a lap length below 1 at the beginning. So after some stages the path of w contains no block. By induction on the length of the word this holds for every w.

*All n-th powers die.* If wⁿ were nontrivial in every stage, w would always have an axis, and the path of w³¹ would always contain a block of it. This contradicts what we have just seen.

*Infinitely many elements survive.* Take the two generators in the order of the Thue–Morse sequence. This infinite word contains no cube, that is, no piece uuu. So the path between two of its initial pieces contains no block in the free group. A nonempty path without blocks stays nonempty and without blocks in every later stage, although its edges may change and it may become shorter. So the initial pieces stay different in every stage, hence in the limit. The limit is a quotient of B(2, n), since all n-th powers are trivial in it. So they are also different in B(2, n), and B(2, n) is infinite.

## From the two halves to all exponents

*`InfiniteBurnside/Join.lean`, `InfiniteBurnside/Main.lean`*

If d divides n, then B(2, n) maps onto B(2, d), because in B(2, d) the n-th powers are trivial too. And B(m, n) maps onto B(2, n) for m ≥ 2. So if B(2, d) is infinite, B(m, n) is infinite for every multiple n of d and every m ≥ 2 (`inf_of`).

Suppose B(2, k) is infinite for all odd k ≥ q, where q is odd. Then B(m, n) is infinite for all m ≥ 2 and all n with n ≥ 305 and n ≥ 4q − 7. (The Lean theorem `burnside_of_odd` starts from the slightly stronger statement `OddFrom q`, that certain words stay different, and first derives that these B(2, k) are infinite.)

* **n odd:** use n itself.
* **n = 2 · odd:** use n/2.
* **n a multiple of 8:** then n ≥ 312, and we use the theorem above.
* **n = 4 · odd:** use n/4. From n ≥ 4q − 7 we get n/4 > q − 2. As n/4 and q are odd, n/4 ≥ q.

The odd half of this project proves q = 93. For q = 93 the last case decides: 4 · 91 = 364 is not covered, and every n ≥ 4 · 93 − 7 = 365 is (`all365` in `InfiniteBurnside/Main.lean`).

**What is not covered by these theorems.** From 305 on, these are exactly eight exponents: 308, 316, 324, 332, 340, 348, 356 and 364. They are 4 · 77, 4 · 79, …, 4 · 91. None of them is a multiple of 8, and their largest odd divisors are between 77 and 91, below the odd bound 93. The theorems here say nothing about them. All other n ≥ 305 are covered (`all_mod`). Each new odd bound below 93 would remove some of the eight.

## What comes from the literature

Every result used here is proved in this project or in Lean's library Mathlib. Nothing is assumed. The following works are the source of ideas, or the background:

* **I. G. Lysenok**, *Burnside structures of finite subgroups*, Izvestiya: Mathematics 71 (2007), 939–965. The Burnside structure in step 12, the staircase, and the theorem on six conjugates for multiples of 16 (Theorem 1 there; closest to the form used here are Definition 3.3 and Proposition 3.4). This is the most important outside source of the even half. What we add in step 13 is the argument for multiples of 8 in `Eight.lean`, and a formulation of the staircase as one recursion.
* **A. Thue** (1906, 1912). The Thue–Morse sequence contains no piece that repeats for two periods and one more term. See J.-P. Allouche and J. Shallit, *The ubiquitous Prouhet–Thue–Morse sequence* (1999).
* **P. S. Novikov and S. I. Adian** (1968), and Adian's book *The Burnside problem and identities in groups* (1979). The first proof that B(m, n) is infinite for large odd n, and the plan of adding the relations in order of the length of the period.
* **R. Coulon**, *Infinite periodic groups of even exponents*, arXiv:1810.08372. A geometric proof for even exponents, in which the added relations also act as rotations.
* **S. V. Ivanov** (1994) and **I. G. Lysenok** (1996). They proved independently that B(m, n) is infinite for all sufficiently large exponents, including powers of two. Ivanov's construction for even exponents treats n ≥ 2⁴⁸ divisible by 2⁹, and the other large exponents follow from the odd case. Even exponents with a large odd divisor were already covered by the odd case.
