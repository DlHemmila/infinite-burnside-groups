# The even half: multiples of 8 from 312

This page explains the proof in `Burnside381/Even`, and how it gives, together with the odd half, every even exponent from 382 on. File names without a folder, such as `Runs.lean`, refer to `Burnside381/Even`.

## What is proved

The **free Burnside group** B(m, n) has m generators, and its only relations are wⁿ = 1 for every product w of generators and their inverses. Burnside asked in 1902 whether such a group must be finite. The number n is the **exponent**.

> **Theorem.** If n is a multiple of 8 and n ≥ 312, then B(2, n) is infinite.

```lean
theorem EB.infinite_free_burnside {n : ℕ} (hn : 311 < n) (d : 8 ∣ n) :
    Infinite (FreeGroup Bool ⧸ Subgroup.normalClosure {x : FreeGroup Bool | ∃ w, x = w ^ n})
```

It is in `Result.lean`. `Bool` has two elements, so `FreeGroup Bool` is the free group on two generators. More generators are treated at the end of this page.

## The idea

Adding all relations wⁿ = 1 at once is hopeless to follow, so we add them in stages. We start with the free group, where no relations hold, and in each stage we kill the n-th powers of the *simplest* periodic motions that are still left, those that contain no long repetition of a shorter one. At every stage each pair of group elements is joined by one chosen path, and these paths obey two simple rules. The main work is to show that the quotient has chosen paths with the same two rules, with the same constants. Then the process never breaks down. In the limit every n-th power is trivial, while infinitely many elements that were different at the start are still different.

## The numbers

All lengths along a periodic path are measured in **laps**, where a lap is one period. These constants occur below:

| laps | role |
| ---: | --- |
| 6 | an element that fixes six laps of a line fixes the whole line |
| 7 | two paths that share seven laps can be exchanged |
| 15 | length of a *block*, the piece along which a path can be controlled when it forks |
| 34, 46 | the two *gates* of the clock |
| 53 | a run of this length decides a reading |
| 77 | from this distance on, one line hides what lies behind it |
| n/2 | half a turn |

The main condition is that half a turn is longer than twice the hiding distance: n/2 > 2 · 77, that is n > 308. The first multiple of 8 after that is 312.

## The proof, step by step

### 1. Paths, lines, and the rules

*`Seg.lean`, `PathSys.lean`*

A stage is a group G acting on a graph. For any two elements a, b of G there is a chosen finite path P(a, b). The choice is respected by the action of G, and P(b, a) is P(a, b) read backwards. This is a **path system**.

A **line** is a path that is infinite in both directions, is shifted along itself by some element of G, and has all its finite pieces on chosen paths. Its shortest shift is its lap. A **block** is a piece of at least 15 laps. The structure `Rules` contains four rules:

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

By the fork rule, paths to points far out on a line settle down, so there are also paths to the two ends of a line. Take a current line X and a point z. The two paths from the ends of X to z first run along X, leave it, and finally come together. From the places where they leave X we get a *position* of z on X. This position is not yet good enough. If z is replaced by the two ends of another current line U, the two positions may differ by several laps, and we need one value for the whole line U.

### 5. The clock

*`ThueMorse.lean`, `Signal.lean`, `Sigs.lean`, `Both.lean`, `Long.lean`*

So positions are corrected to **readings**. On the common final part of the two paths to z we look at the current lines that are followed for at least 34 laps, the **signals** of z. A signal carries two possible values, and a **gate** of 34 or 46 laps. If z follows the line at least up to the gate, it takes one value, otherwise the other. The values are handed from one signal to the next whenever the two ends of the next line would disagree. The result:

* both ends of every current line have the same reading (`Both.lean`);
* whoever follows a line for 53 laps has the reading of that line (`Long.lean`).

Which gate a signal has depends on how many lines of the same lap length came shortly before it, through the **Thue–Morse sequence** 0110 1001 1001 0110 …, whose k-th term is the parity of the number of ones in the binary form of k. The reason comes in the next step.

### 6. Seven laps fix a reading

*`Win.lean`, `Strong.lean`, `Gate.lean`, `Window.lean`*

> **Window lemma.** Let two paths start at the same end of X and run together until they have followed a later line for 55/8 laps. Then their targets have the same reading on X.

If a current line stays on the later line for 53 laps, it fixes the reading by itself. If no current line stays for 34 laps, there is no signal on the later line, and only what comes before it counts. In the remaining case the same signals return with every lap of the later line. Two targets could then get different readings only if at every signal the gates fell in just the wrong way. Then the sequence of gates would repeat itself for two periods and one more term. The Thue–Morse sequence never does this, which is a classical theorem of Thue and is proved in `ThueMorse.lean`.

Since 55/8 < 7, the window is shorter than the 7 laps in the exchange rule. This is why the exchange rule can reproduce itself.

### 7. Distances and full turns

*`Move.lean`, `Trans.lean`, `Origin.lean`, `Read.lean`, `Rot.lean`*

Readings are rounded to half laps in a way that respects the symmetries. Write d_X(a, b) for the distance of the readings of a and b on X. From now on only three facts about readings are needed (the structure `Rot`, where lengths are counted in half laps):

* If d_U(X, z) is more than 77 laps, then z and U have the same reading on X. So a line with a long distance hides what lies behind it.
* If d_U(X, z) is more than 31 laps, then z and U have readings on X that differ by at most 20 laps.
* For given a and b only finitely many lines U have d_U(a, b) above 77 laps.

The element that shifts X by n laps is a **full turn** about X. It is the n-th power of the shift by one lap. Let D be the subgroup generated by the full turns about all current lines. The next stage is the quotient G/D.

### 8. What the full turns do

*`Peaks.lean`, `Kernel.lean`, `Chain.lean`, `Free.lean`*

A pair (a, b) is **tight** if no distance d_X(a, b) is more than half a turn. A line with exactly half a turn is a **tie** of the pair. By full turns about suitable lines every pair can be made tight. This lowers an energy, a sum of the long distances, and so it ends. Two ways to lower the energy can always be joined without passing a higher level. This gives (`Kernel.lean`):

* two tight pairs with the same image in the quotient differ, after moving one of them by an element of D, only by turns at ties, where both directions are equally long;
* the only elements of D that preserve a current line X are the full turns about X itself and their powers, and no element of D other than 1 fixes a point.

It also follows that D contains no element of finite order except 1 (`Free.lean`).

### 9. The new paths

*`Joint.lean`, `Graph.lean`, `NewSys.lean`, `Lift.lean`, `Newline.lean`, `Newline2.lean`*

To join two elements of G/D, lift them to a tight pair and take the old path between the lifts. Wherever there is a tie, cut out the run along this line, and put in a few new edges that do not remember in which direction the half-turn was made. By step 8 the result does not depend on the lift.

A line of the new stage either contains such a half-turn in every lap, or comes from a later line of the old stage with a lap of the same length. So all current lines are gone.

### 10. The exchange rule survives

*`Reads.lean`, `Splice.lean`, `Exch.lean`*

Let two new paths share 7 laps of a line. If the shared piece contains a tie, the paths can be recombined there, because the two sides of a tie do not influence each other. If not, the piece comes from 7 laps of a later line, and we recombine the old paths there. By the window lemma each line that comes before the piece sees both targets with the same reading, and the same holds in the other direction for the lines behind it. So the new pair is tight again and has the expected ties.

### 11. The fork rule survives

*`Fork1.lean` to `Fork6.lean`, `Balance.lean`, `Flank.lean`, `Tighten.lean`*

If the block contains ties, a gap of 4 laps contains three of them, and the middle one decides on which side the third point z lies. Otherwise the block comes from 15 laps of a later line. Positions on it are counted in laps from the side of a. If the path from a to some target leaves the block at a position c ≤ 7, then the path from b to this target follows the block at least down to position c + 9/8. So it follows the block for at least 15 − 7 − 9/8 = 55/8 laps, exactly what the window lemma needs. So every target is read correctly from at least one side.

The two ends of a current line may leave the block at different places, but not far apart. With a gap of 4 laps, every current line is seen by both of its ends from at least one common side. The files `Balance.lean`, `Flank.lean` and `Tighten.lean` choose one lift of z and show that it keeps everything on one of the two sides, and that it can be turned into a tight pair without losing this.

### 12. Finite subgroups

*`Burn.lean`, `Small.lean`, `Sect.lean`, `Conj.lean`, `Line.lean`, `LapRot.lean`, `Inh1.lean` to `Inh3.lean`*

For large odd n all finite subgroups are cyclic. For even n they are not: half-turns about different lines can commute, and the finite subgroups grow with the stage. Lysenok described what stays under control. We carry along a version of his *Burnside structure* (`Brn` in `Burn.lean`). Every element of finite order has a *rank*, which says at which stage its order became finite. Each nontrivial finite subgroup lies in a largest one of the same rank, and this acts by rotations and reflections on a circle with n marks. The elements of highest rank in it are exactly those that act as nontrivial rotations. Every element of finite order has order dividing n, and finite subgroups embed in products of dihedral groups, the symmetry groups of regular n-gons.

After dividing by D, the line X becomes a circle of n laps. A finite subgroup A of G/D falls under one of two cases (`Sect.lean`, `Inh1.lean`):

* it lifts to a finite subgroup of G, and any two lifts are conjugate (`Conj.lean`);
* or it contains a nontrivial rotation of one of the new circles, and then it preserves this circle and no other.

From this the structure passes to G/D (`Inh3.lean`).

### 13. Six conjugates

*`Stair.lean`, `Eight.lean`, `Six.lean`*

> **Theorem** (Lysenok for 16 | n, here for 8 | n). Let G have a Burnside structure of exponent n. If w, x⁻¹wx, …, x⁻⁵wx⁵ lie in a finite subgroup, then x⁻³wx³ = (x⁻¹wx) · w⁻¹ · (x⁻²wx²).

By this recursion all conjugates x⁻ʲwxʲ lie in the same finite subgroup. This gives the rule of six laps: if w fixes six laps of a line with shift x, the six conjugates all fix one common lap, and the elements that fix a given lap form a finite group.

The proof starts with a counterexample of smallest possible rank. In the circle of its finite group the two outer elements act as different reflections, while the four inner ones act trivially. Lysenok's *staircase* (`Stair.lean`) is a way to remove the top level of rotations from a finite group without moving a given subgroup. It produces a counterexample of smaller rank, a contradiction.

This needs a quarter-turn of the circle, a rotation by n/4 marks, that does not disturb the smaller levels. If 16 divides n, the quarter-turn is a fourth power, and this is enough. If only 8 divides n, it is just a square. `Eight.lean` shows that this suffices too: the quarter-turn changes an element by a factor that is a product of squares of elements on a lower level, and such squares are not disturbed.

**Step 13 is the only one that uses divisibility by 8.** The other steps need at most that n is a multiple of 4.

### 14. Axes

*`Compare.lean`, `Reduced.lean`, `Axis.lean`, `HalfAxis.lean`, `Project.lean`, `Pivot.lean`, `AxesAfter.lean`*

Let an element of G/D have a nontrivial n-th power. Among its lifts to G choose one, g, such that seen from any current line X that g moves, the lines g⁻¹X and gX are at most half a turn apart. Such a lift exists: if the distance is longer, multiplying g by a full turn about X lowers an energy. If the distance is exactly half a turn for some X, the translates of X under powers of g are ties, and the ties with the paths between them form a new line that g shifts. Otherwise g shifts an old later line. If this line follows no current line for 129 laps, its image is a line of the new stage. If it does, the translates of that current line serve as fixed marks, from which the new line is built.

### 15. The limit

*`Induction.lean`, `Step.lean`, `Passage.lean`, `Limit.lean`, `Complete.lean`, `Result.lean`*

Steps 7 to 14 turn a stage into a next stage with the same rules. Starting from the free group we get an infinite sequence of stages.

*Every element settles.* Fix a word w. If it is a product of two words whose paths contain no block, then its path contains no run of 45 laps on any line, by the fork rule. Such a path does not get longer in the next stage. A block on it can only come from a block of the previous stage whose lap was less than an eighth as long. As the path has a fixed length, after some stages it contains no block at all. By induction on the length of the word this holds for every w.

*All n-th powers die.* If wⁿ were nontrivial in every stage, w would always have an axis, and the path of w³¹ would always contain a block of it. This contradicts what we have just seen.

*Infinitely many elements survive.* Take the two generators in the order of the Thue–Morse sequence. This infinite word contains no cube, that is, no piece uuu. So the path between two of its initial pieces contains no block in the free group. Paths without blocks are never changed and never become trivial. So the initial pieces stay different in every stage, hence in the limit. The limit is a quotient of B(2, n), since all n-th powers are trivial in it. So they are also different in B(2, n), and B(2, n) is infinite.

## From the two halves to all exponents

*`Burnside381/Join.lean`, `Burnside381/Main.lean`*

If d divides n, then B(2, n) maps onto B(2, d), because in B(2, d) the n-th powers are trivial too. And B(m, n) maps onto B(2, n) for m ≥ 2. So if B(2, d) is infinite, B(m, n) is infinite for every multiple n of d and every m ≥ 2 (`inf_of`).

Suppose B(2, k) is infinite for all odd k ≥ q, where q is odd. Then B(m, n) is infinite for all n ≥ 4q − 7, as long as n ≥ 305 (`burnside_of_odd`):

* **n odd:** use n itself.
* **n = 2 · odd:** use n/2.
* **n a multiple of 8:** then n ≥ 312, and we use the theorem above.
* **n = 4 · odd:** use n/4. From n ≥ 4q − 7 we get n/4 > q − 2. As n/4 and q are odd, n/4 ≥ q.

The last case decides. The number 4q − 8 = 4(q − 2) is the largest one that is not covered, so the bound is 4q − 7. The odd half of this project proves q = 97, and 4 · 97 − 7 = 381 (`all381` in `Main.lean`).

**What stays open below 381.** From 305 on, exactly ten exponents are not covered: 308, 316, 324, 332, 340, 348, 356, 364, 372 and 380. They are 4 · 77, 4 · 79, …, 4 · 95. None of them is a multiple of 8, and their largest odd divisors are between 77 and 95, below the odd bound 97. The proof says nothing about them. All other n ≥ 305 are covered (`all_mod`). Each new odd bound below 97 would remove some of the ten.

## What comes from the literature

Every result used here is proved in this project or in Lean's library Mathlib. Nothing is assumed. The following works are the source of ideas, or the background:

* **I. G. Lysenok**, *Burnside structures of finite subgroups*, Izvestiya: Mathematics 71 (2007), 939–965. The Burnside structure in step 12, the staircase, and the theorem on six conjugates for multiples of 16. This is the most important outside source of the even half. What we add in step 13 is the argument for multiples of 8 in `Eight.lean`, and a formulation of the staircase as one recursion.
* **A. Thue** (1906, 1912). The Thue–Morse sequence contains no piece that repeats for two periods and one more term. See J.-P. Allouche and J. Shallit, *The ubiquitous Prouhet–Thue–Morse sequence* (1999).
* **P. S. Novikov and S. I. Adian** (1968), and Adian's book *The Burnside problem and identities in groups* (1979). The first proof that B(m, n) is infinite for large odd n, and the plan of adding the relations in order of the length of the period.
* **R. Coulon**, *Infinite periodic groups of even exponents*, arXiv:1810.08372. A geometric proof for even exponents, in which the added relations also act as rotations.
* **S. V. Ivanov** (1994) and **I. G. Lysenok** (1996). The first proofs that B(m, n) is infinite for large even exponents.
