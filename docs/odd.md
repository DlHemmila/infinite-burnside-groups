# The odd exponents from 97 on

**Theorem.** Let n ≥ 97 be odd and m ≥ 2. Then the free Burnside group B(m, n), the free group on m generators modulo all n-th powers, is infinite.

It is enough to treat m = 2, since B(2, n) is a quotient of B(m, n). This text is the written proof. The theorem is also proved in Lean 4. The file names next to the statements say where each part is proved there, relative to the folder `Burnside381/Odd`. Numbers such as 111 or 121 in the names of files and lemmas are left over from earlier bounds and have no meaning now. The Lean proof follows this text closely, and the last table lists where it goes another way. The case of very long repetitions has a text of its own, [long-runs.md](long-runs.md).

**The idea.** We do not kill all n-th powers at once. We start with the free group on two letters, a tree, and kill the n-th powers rank by rank. The rank of a word says how deeply repetitions are nested in it, and every lap of rank i, that is every word whose powers are killed in step i, is longer than i. In each of these groups every element gets one *preferred word*, and we control how the preferred words change. When the n-th power of a word U is killed, n steps along U lead back to the start. So going k times U forward is the same as going n − k times backward, and only preferred words that contain some U at least n/3 times in a row have to be changed. Words without long repetitions are never touched, and there are infinitely many of them. The work lies in one step: after a rank has been killed, the new preferred words must again behave almost as in a tree. What "almost" means are three rules, called (6), (3) and (O) below. We show that they pass from one group to the next, for every odd n ≥ 97.

**How to read this text.** Section 1 explains the words and states the step. Section 2 explains how a line measures the position of points. Sections 3 to 6 prove the step if the new word has no run of 26 laps. Section 7 points to the long runs. Section 8 lists the facts that are only quoted in sections 2 to 6, each with the Lean file that proves it. At its end are the exact definitions, for those places where sections 1 and 2 give only a simple sentence. Section 9 puts everything together.

## 1. The words, and the step

### Words, laps, ranks

Letters are x, y and their inverses. A word is a finite row of letters. It need not be reduced, and its powers are formed by writing it several times one behind the other. W⁻¹ is the inverse word, |W| the number of letters. A *border* of W is a word that is both a proper beginning and a proper end of W and not empty.

Put two words into one class if one is a cyclic rotation of the other one or of its inverse. We use the classes of nonempty words in which no word is a proper power and no word is a cyclic rotation of its own inverse. In each of them we choose one word without a border. The chosen word and its inverse are the two *laps* of the class. So a lap is a word that will be repeated again and again.

Each lap has a *rank*. Go through the classes in the order of their length. For a class with the word V look for sixth powers U⁶ of shorter laps U in the periodic word … V V V …. If there are none, the rank is 0. Otherwise it is one more than the largest rank of such a U, and then the lap V is chosen so that it has no border and itself contains U⁶ for a U with this largest rank. *A lap of rank i is longer than i.* (Lean: `Frame/Burnside/Free/Laps.lean`, `Domain`, and `Frame/Burnside/Free/Grading.lean`, `Design`, `design_exists`.)

### The groups, preferred paths

G₀ is the free group on x and y. In each of the groups G₀, G₁, G₂, … that we construct every element g has a *preferred word*. The one of 1 is empty, and the one of g⁻¹ is the inverse. In G₀ it is the reduced word. For two elements a and b, called *points*, the *path* **a → b** is the preferred word of a⁻¹b, read from a. It leads through points of the group, and b → a is the same path backwards. Multiplication from the left moves paths to paths. A path that is not empty never leads from a point to itself.

At stage i the laps of rank i or more are the *remaining* laps, and those of rank more than i are the *later* laps. A lap U of rank i is a *current* lap if U⁶ occurs in some preferred word of G_i. **G_{i+1} is G_i modulo the n-th powers of the current laps.** If there is no current lap, then no sixth power of any remaining lap occurs, nothing has to be killed any more, and we take the same group for all further stages.

"At the same place" always means: at the same points of the group and with the same letters, not only with the same letters.

### Lines, marks, runs

Repeat a current lap U in both directions, starting at a point of G. This gives an infinite path, a **line** L. Its *period* r(L) is |U|. A line has two *ends* and can be read in two directions. For a directed line, L⁺ is the end in front and L⁻ the one behind. The *laps* of L are the copies of U on it that begin at the marked places, the *lap boundaries*. They follow each other without gaps.

A path runs along L on a part of it if this part goes through the same points as L, with the same letters. A **mark** or *block* is six whole laps of a line, one directly behind the other. A **run** of a path is a part of it that lies on one directed line, contains at least one whole lap, and cannot be made longer on this line at either end. It begins with its first letter on the line, so it may begin and end with a part of a lap. When we count the laps of a run, we mean whole laps. Runs of a periodic word … W W W … are defined in the same way. κ(L) is the largest number of whole laps of L, one directly behind the other and in the same direction, that the path a → b contains. Here a and b are the two points that we talk about.

*Paths to the ends.* If a point moves out to L⁺ along L, the paths to it from a agree on longer and longer beginnings. So there is a path a → L⁺, and from some place on it runs along L. In the same way there are paths L⁻ → b and L⁻ → M⁺. A statement about an end means: it holds for all points of a fixed sequence that runs out to this end, from some point of the sequence on. Which sequence we take is said at the end of section 8. (Lean: `Frame/Burnside/Paths/Lines.lean`, `back`, `IsRay`.)

### The three rules

In (6) and (3) a path a → c is compared with a → b from a on, and c → b is compared with a → b from b backwards. We say that a → c *shows* a lap of a → b if it agrees with a → b from a up to the end of this lap, and c → b shows a lap if it agrees with a → b from the beginning of this lap up to b. A path *touches* a lap if it agrees with a → b at least as far as to the first letter of this lap that it meets. A lap that is not shown is *missed*, even if it is touched.

* **(6)** *Six laps.* Let V be a remaining lap, a → b = P V⁶ D, and c a third point. Then a → c begins with P, the first lap V and one more letter of a → b, or c → b ends with the last lap V, the letter in front of it, and D.
* **(3)** *Three laps.* Let V be a remaining lap whose sixth power occurs in some preferred word of this stage. Let a → b contain m whole laps of V, one directly behind the other, and let a → c show the first of them and c → b the last one. Then there are no three whole laps in a row among them that are touched by neither of the two paths.
* **(O)** *No overlap.* Two preferred paths a → b and o → a never contain the same lap J, in the same direction and at the same place, wherever it lies on them. Here J is any remaining lap.

In a tree all three are clear. There a → c follows a → b up to some point, and from there on c → b does. So the two paths together cover all of a → b. At most one lap contains this point in its inside, and then both paths touch it. So of six laps in a row, a → c shows the first one and the next letter, or c → b shows the last one and the letter in front of it. And a path that starts at a leads away from a on each edge, while a path to a leads toward a.

When we say that one of the paths a → c and c → b contains a part of a → b, we always mean that it shows this part, so together with everything in front of it, or everything behind it. Only in (O) and where (O) is used "contains" means: anywhere.

**The tool.** *If one path to a third point shows exactly q whole laps of a run, and the run has at least q + 6 laps, then the other path shows all laps from number q + 5 on (from number 6 on, if q = 0), and everything behind the run.*
*Proof.* By (6) at the laps q + 1 to q + 6 the other path shows lap q + 6 and everything behind it. If q ≥ 1, the laps q + 2, q + 3, q + 4 cannot all be untouched by (3). So the other path reaches into lap q + 4, and shows lap q + 5. ∎ (Lean: `Short/DecidingD.lean`, `SixWindow.retain`.)

**Crossing over.** At each stage the preferred words have this property: *if P U⁶ D and Q U⁶ E are preferred words, U a remaining lap, then P Uᵏ E is a preferred word for every k ≥ 6.* For k = 6 this says: let two paths a → b and a′ → b′ contain the same mark at the same place. Then a → b′ is the first path up to the mark, followed by the second one. See (8.8). Three consequences are used all the time.

* Two paths with the same start that contain the same mark at the same place agree up to its end.
* Crossing over never gives a path from a point to itself, since it contains a mark and is not empty.
* If a path contains two marks of the same directed line, it stays on this line between them. (By the property above there is a path that runs along the line far beyond both marks. Cross from the given path to this one, once at the first mark and once at the second one. Both results have the same start and the same end, so they are the same word. Comparing them gives the part between the marks. Lean: `Frame/Burnside/Paths/Marks.lean`, `one_stretch`.)

### The step

> **Step.** Let n ≥ 97 be odd. Suppose that at a stage (6) and (O) hold for all remaining laps, and (3) for all remaining laps whose sixth power occurs in a preferred word. Then the same is true at the next stage.

Section 9 explains why the theorem follows from it.

*Numbers.* n = 2h + 1, so h ≥ 48. Three numbers 16, 21, 26 are called *gates*. We write l = 16 for the lowest one and F = 26 for the highest one.

### A failure, and its names

Let W be a later lap. Let (6) fail for it at the next stage. We look at the failure in the old group G, where W⁶ still is an ordinary word.

* a → b = P W⁶ D. This part W⁶ = W₁ W₂ … W₆ is the **strip**. σ is the place where it begins. We measure places in letters along a → b.
* The preferred paths of the next group are the paths of G between *short* pairs of points. This is explained in section 2. a and b are such a pair. The third point of the next group has many points of G above it. Let u be the one that is short for a, and z the one that is short for b.
* The failure means: a → u leaves a → b at σ + |W| or before, and z → b joins it at σ + 5|W| or behind.

```
   a ───P───┬── W₁ ──┬── W₂ ──┬── W₃ ──┬── W₄ ──┬── W₅ ──┬── W₆ ──┬───D─── b
            σ        │   neither path comes here          │
        a → u leaves here or before          z → b joins here or behind
```

W is a later lap, and it occurs on a → b. So it contains a mark of a current line, and no current line contains a whole copy of W, by (8.1). Let M be such a mark inside W and M₁, …, M₆ its copies in W₁, …, W₆. Copies of a mark in different copies of W lie on different lines. Suppose that two of them lie on one line. Then the path stays on this line between them. If the copies of W are not neighbors, the line contains a whole copy of W, against (8.1). If they are neighbors, write W = P V⁶ Q, where V⁶ is the mark. From the beginning of one mark to the beginning of the next one we read V⁶ Q P. Both places are lap boundaries, so V⁶ Q P is a power of V, and W is a cyclic rotation of it. But no rotation of a lap is a proper power.

*A run that begins before the strip ends before W₁ does, and a run that ends behind the strip begins behind the beginning of W₆*, since no line contains a whole copy of W.

## 2. How a line measures points: observers, gates, prices, turns

### Departures

Every current line X is also an **observer**. One of its two ends is its *deciding end* o. It is chosen once for each pair of laps U, U⁻¹, and in the same way for all lines with this lap. Look from o, and count along X in the direction away from o. The path o → z runs along X for a while, and then it leaves X or ends. The place where this happens is the **departure** of z. We measure it in laps from a fixed lap boundary and round up. This number is D_X(z). For another line Y the paths o → Y⁺ and o → Y⁻ leave X, too, and D_X(Y) is the departure of the deciding end of Y.

In a tree the departure would be all we need. Here two observers that look at the same point need not agree well enough, and so the departure is corrected in some cases. The corrected number is the **price**.

### Following a line

Let R be a line other than X, with a direction. From some place on the path o → R⁺ runs along R. We number the whole laps of R on it from there: lap 1, 2, 3, …. A point z *follows R for k laps* if o → z agrees with o → R⁺ up to the end of lap k, including everything in front of lap 1.

### The gates

Let t₀ t₁ t₂ … = 0 1 1 0 1 0 0 1 … be the Thue–Morse sequence (t₀ = 0, t_{2i} = t_i, t_{2i+1} = 1 − t_i). Put

g_i = 26 if t_i < t_{i+1},  g_i = 16 if t_i = t_{i+1},  g_i = 21 if t_i > t_{i+1}.

So the sequence of the **gates** begins 26, 16, 21, 26, 21, 16, 26, …. What matters is this. *The sequence contains no square*: no part of it is repeated directly behind itself. *At its beginning even less is possible:* for s ≥ 2 the equations g_j = g_{j+s} for 1 ≤ j ≤ s − 1 cannot all hold. Here the comparison for j = 0 is left out. (Lean: `Gates/TernaryD.lean`, `square_free`, and `Gates/WordD.lean`, `amended_free`, `erased`.)

### The chain of a point

The observer X assigns to a point z a finite sequence of directed lines, its **chain**.

* *First line.* R₀ is a line whose two ends separate on X, seen from o, such that z follows R₀ for at least l = 16 laps. If there is none, the chain is empty. There is never more than one.
* *The gate at a line R of the chain.* Go back through the earlier lines of the chain, until a line with a larger period comes or the chain begins. Count the lines with the same period as R on the way, and skip those with a smaller one. If there are k of them, the gate at R is g_k. So the first gate is always 26. If the periods are p, q, p with q < p, the gates are 26, 26, 16.
* *Next line.* Let R be the last line so far, with the gate g. The chain goes on to another line N, if
  1. z follows N for at least 16 laps, and further than to the place where it leaves the path to R⁺,
  2. o → z and o → R⁺ agree at least as far as the paths from o to the two ends of N agree with each other,
  3. z follows R for fewer than 26 laps, and
  4. z follows R for at least g laps and the back end N⁻ follows R for fewer than 16, or z follows R for fewer than g laps and N⁻ follows R for at least g.

  There is at most one such line N. If there is none, the chain stops. It always stops, since lap 16 of R ends before lap 6 of N does.

(Lean: `Gates/RuleD.lean`, `Starts`, `Step`, `Starts.unique`, `Leave.unique`, `Leave.seven`, and `Gates/CountD.lean`, `cnt`, `three`.)

### The price

We say that z *reaches the gate* at a line of its chain if it follows this line for at least as many laps as the gate says. The **price** p_X(z) is

* the departure D_X(z), if the chain is empty or z reaches the gate at an even number of its lines, the last one included,
* the larger one of the departures of the two ends R₀⁺ and R₀⁻ of the first line, if this number is odd.

Since z follows R₀, it leaves X together with R₀⁺. So the price is never smaller than the departure. Two cases are used later. *If the price is not the departure, the chain is not empty. If the chain is one line only, and z follows it for fewer than 26 laps, the price is the departure.*

To *read* a point means to assign a price to it. So a *reading* is a price.

The facts that we need about prices are (8.2) to (8.4): the price is at most 9 larger than the departure, both ends of a line have the same price, and a point that follows a line for 26 laps has the price of this line.

### Short points and turns

The n-th power of the lap of X will be killed. So moving all points along X by n laps, a **turn** about X, does not change their images in the next group. On X a turn changes each price by n, and the departure as well, all with the same sign.

Two points a and z are **short** for each other if |p_X(a) − p_X(z)| < n/2 for every current line X, that is, at most h. Above each point of the next group there is exactly one point that is short for a, see (8.5). *The preferred path of the next group is the path of G between two short points.* In the picture of section 1 the pairs a, b and a, u and b, z are short. u and z have the same image in the next group. If they are different points, they are not short for each other, and they are connected by a row of turns.

Consider one turn about V in this row. It leads from c to c′. The row can be chosen such that on V the prices of a and c, of a and b, and of b and c′ are at most h apart. And c and c′ are n = 2h + 1 apart. So **on V the prices lie in the order c, a, b, c′** in one of the two directions, neighbors differ by at least 1 and at most h, and c is at least h + 1 away from b, and c′ from a.

A line V is *hidden* if a and b leave it so close to each other that V does not really separate them, and *visible* otherwise. The exact definition is (8.6). A visible line that is turned is *light* if κ(V) ≤ 15.

### Left and right lines

Suppose in sections 4 to 6 that the periodic word … W W W … has no run with 26 laps. A turned line V with κ(V) ≥ 16 is a *left line* if its run on a → b begins before the strip, a *right line* if it ends behind the strip, and *inside* otherwise. In the row of turns from u to z the left lines come first, then the inside lines, then the right lines. This is (6.9).

**X is the last left line, Z the first right line,** if there are such lines. If both are there and no visible turn lies between them, then the point c at the end of the turn about X has on Z the price of the start of the turn about Z, since hidden turns change no price on Z. So one point c has on X the price of the end of a turn, and on Z the price of the start of a turn. We say that c *serves* X and Z. By the order above p_X(c) ≠ p_X(b) and p_Z(c) ≠ p_Z(a). That is the situation which sections 4 to 6 show to be impossible. The other cases are (5.3), (5.4), (6.4), (6.5) and (6.9).

## 3. Heights, and the rule (O)

Let c be a point. For a directed line L let h(L) be the number of letters that are left on the path L⁻ → c after it leaves L.

**(3.1)** *Let M⁻ → c show the last six laps of a run of L on a path to c, with everything behind them. Then L = M or h(L) < h(M).*

*Proof.* If a path to c shows six laps of L, its part behind them is the one of L⁻ → c, by crossing over. So at least h(L) letters follow the six laps on M⁻ → c. If h(L) ≥ h(M), the six laps lie in front of the place where M⁻ → c leaves M, so on M. Then L = M by (8.1). ∎ (Lean: `Short/RayContact.lean`, `directed_contact`. There the two directions are one statement.)

**(3.2)** *(O) holds at the next stage.*

*Proof.* In the free group (O) is clear, as explained in section 1. Now let (6), (3) hold for the current laps of G, and suppose that (O) fails at the next stage for a lap J. So two paths a → b and o → a of the next group contain J at the same place. Take the short paths of G above them, and move the second one so that the two copies of J lie at the same place. This gives

a → b = P J D and o → z = R J S,

where z and a have the same image in the next group. J is a later lap of G, and it occurs on a path of G. So by (8.1) it contains a mark of a current line, and no current line contains J. Cross over at this mark: a → z = P J S is a path of G. It is not empty, so z ≠ a.

*If a and z are different points with the same image, they are far apart on some line: there is a line Y with |p_Y(a) − p_Y(z)| ≥ n − 38.* Write d_Y for this distance, and suppose that d_Y(a, z) < n − 38 for all Y. Call Y *wrong* for (a, z) if d_Y(a, z) > n/2. Only finitely many lines are wrong. If none is, then a and z are both short for a, and z = a by (8.5). So let X be wrong. Turn z once about X toward a, to the point t. Then

38 < d_X(a, t) = n − d_X(a, z) < n/2.

Let Y be wrong for (a, t). Then Y ≠ X. Since d_X(a, t) ≥ 39, one of a and t is at least 19 away from Y on X. So on Y it is at most 9 away from X, by (8.4). Then the other one is more than 39 away from X on Y, since n/2 − 9 > 39.
* If this is a, then p_X(Y) = p_X(a) by (8.4). Both z and t are at least 39 away from a on X, so p_Y(z) = p_Y(X) = p_Y(t), again by (8.4). Hence d_Y(a, z) = d_Y(a, t), and Y is wrong for (a, z), too.
* If this is t, then p_X(Y) = p_X(t), and p_Y(a) = p_Y(X). Turn Y back, together with t, to the line Y′. Then p_X(Y′) = p_X(z), so p_{Y′}(a) = p_{Y′}(X), and d_{Y′}(a, z) = d_Y(a, t). So Y′ is wrong for (a, z).

In this way each wrong line for (a, t) gives one for (a, z) with the same distance. Different lines give different ones, since in the first case the price on X is that of a, in the second one that of z. X itself does not occur. So (a, t) has fewer wrong lines than (a, z), and all its distances are again less than n − 38. Repeat this until no wrong line is left. Then t = a. But d_X(a, t) > 38. Contradiction.

*End of the proof.* Take this line Y. By (8.3) it has at least (n − 38) − 13 ≥ 46 whole laps on a → z = P J S. J does not lie on Y. So the run of Y ends before J ends, or it begins behind the beginning of J. In the first case a → z and a → b have the run and the letter behind it in common. So z and b leave Y at the same place, and their prices on Y are at most 9 apart by (8.3). Since a and b are short, d_Y(a, z) ≤ h + 9. In the second case the same holds with o instead of b, read from the other side, since o and z are short. But n − 38 = 2h − 37 ≥ h + 11. Contradiction. ∎

(Lean: `Frame/ClosedSplice.lean`, `closed_exposure`, `Frame/NoReturn.lean`, `Frame/AllLaps.lean`, `initial`, `of_grades`, `Frame/Crossless.lean`. The proof does not use (O) at the stage before.)

## 4. What the deciding end sees

Let X be a left line, c the end of its turn, and o its deciding end. Instead of the end of the turn, c may be any other point with the same price on X. Sections 4 to 6 use only this price, unless we say that c is the end of the very turn. For Z, read from the right, it is in the same way the price of the start of its turn. "o lies on the side of a" means that the run of X on a → b leads away from o.

**(4.1)** *The order.* By section 2 the prices on X lie in the order a, b, c, in one of the two directions, and neighbors are different. Which direction it is, we see from the run of X on a → b. It has at least 16 laps. If o lies on the side of a, then D_X(b) ≥ D_X(a) + 10 by (8.3). A price is at least the departure and at most 9 larger. So p_X(a) < p_X(b), and then p_X(b) < p_X(c). If o lies on the side of b, all this is reversed: D_X(a) ≥ D_X(b) + 10, p_X(a) > p_X(b), and **p_X(c) < p_X(b).** In the second case suppose that b and c leave X at the same place. Then D_X(b) = D_X(c) ≤ p_X(c) < p_X(b). So the price of b is not its departure, and *the chain of b is not empty.* (Lean: `Short/EarlyD.lean`, `raised`.)

**(4.2)** *What a and o both see.* Let a → c contain a mark of a → b that lies behind X. Then a → b and a → c leave X at the same place. The prices of a and c on X are at least h + 1 apart, so their departures are at least h − 8 apart, and X has at least h − 12 ≥ 36 laps on a → c by (8.3). The two paths already have a mark of X in common, and by (8.3) the long run on a → c has the same direction. Two such marks on one path belong to one stretch of X (`one_stretch` in `Frame/Burnside/Paths/Marks.lean`). Since a → b and a → c leave X at the same place, these laps lie on a → b as well. If o lies on the side of b, then D_X(a) ≥ D_X(b) + 30 by (8.3). So o → a stays on X longer than o → b.

1. Let Q be a run on a → b that lies behind X, or of which X contains at most five laps, at its beginning. Let a → o show q ≤ 5 of its laps, and let it have at least q + 6. By the tool o → b contains lap q + 5 (lap 6, if q = 0) and everything behind. **b leaves X before this lap ends.** This is clear if o lies on the side of a, since a → b leaves X before lap 6 of Q ends. Otherwise o → a would contain this lap, too, at the same place as a → b. That contradicts (O).
2. Let t be b or c, and let J be the first line of its chain. Then *a → t and o → t have the laps of J from number 10 on in common, and everything behind.* If o lies on the side of b, the common part of o → a and o → t lies on X. So it shows at most five laps of J, and the tool applies. If o lies on the side of a, both paths contain the last six laps of X on a → b. J contains at most five of them, so it begins behind the beginning of the first one, and all its numbered laps lie on a → t. In both cases at least 16 − 9 = 7 laps of J are common.
3. *For every later line of the chain the numbered laps are the laps on a → t.* Such a line goes on beyond the place where t leaves J, and it contains at most five laps of J. So it begins behind lap 16 − 6 = 10 of J, and the common part begins with lap 10 at the latest. So its run begins inside the common part, and both paths number the same laps.
4. So **only the first line J of the chain can be counted differently from its laps on a → t, and only if o lies on the side of b.** Then J has at most 9 numbered laps more than it has laps on a → t, since the laps from number 10 on are common. (It may also have fewer.) And in this case the run of J on a → t does not begin inside the common part of the two paths. Otherwise both paths would reach J at the same place.

In 2 and 3, for t = c, the paths a → c and o → c must contain the same six laps, of X or of J. This is so in all cases below. For t = b the point c is not needed. It is enough that X has 16 laps on a → b. If o lies on the side of b, then D_X(a) ≥ D_X(b) + 10 by (8.3), so o → a stays on X longer than o → b. If o lies on the side of a, both paths contain the last six laps of X on a → b.

(Lean: `Short/DecidingD.lean`, `depart_one`, `forward`, `reverse`, `successor`, and `Medium/Seen97.lean`.)

## 5. Short runs

In this section the periodic word of W has no run with 16 laps.

**(5.1)** *Lemma.* For every mark M inside W:

(a) a → c does not contain all of M₃.

(b) If a → c shows the first lap of M₃ and c → b does not show its last one, then, seen from o, c follows a directed line L for at least 16 laps, and b does not. Let E = L⁻ be its back end. **E → b contains lap 6 of M₂ and everything behind it. L contains everything on a → c from lap 6 of M₂ up to the place where c leaves L. a → c shows at least 16 laps of L.**

*Proof.* Assume the contrary of (a), or the assumption of (b). In both cases a → c contains everything in front of M₃.

1. *b and c leave X at the same place.* By (4.2), 1, for M₂, o → b contains lap 6 of M₂ and everything behind, and b leaves X before this lap ends. In (b) use (6) for o → b and the third point c at M₃: o → c contains the first lap of M₃ and everything in front. In (a) use (6) for a → c and the third point o at M₂: o → c contains M₃, and o → b does, too. So they agree up to its end.
2. *Every line in the chain of b begins before the strip.* Let R be the first one that does not. The back end of R separates from the path to b on X, or no later than the place where b leaves the line before R. That line ends before W₁ does. In both cases this is before lap 6 of M₂ ends.
   * *R goes on behind the strip.* By (6) at M₃ it contains lap 6 of M₃ and all of M₄. But then R is the line of M₄, and it contains a lap of the line of M₃, which has the same period. That contradicts (8.1).
   * *R ends in the strip.* Then it has at most 15 laps on a → b. So by (4.2), 4, it is the first line, o lies on the side of b, and b follows it for at most 15 + 9 = 24 < 26 laps. R ends before σ + 4|W|: if it does not come to the end of M₃, this is clear. Otherwise it contains lap 6 of M₃ by (6), so it begins in W₃ or before, and it contains no whole copy of W. Suppose that the chain of b went on to a line N. Its laps are counted as they are, at least 16, so it would go on behind the strip. Its back end separates no later than the place where b leaves R, so in front of M₅. So by (6) N would contain lap 6 of M₅ and all of M₆, which is impossible as before. So the chain of b is R alone, b follows R for fewer than 26 laps, and p_X(b) = D_X(b). That contradicts (4.1).
3. *o → b contains all of M₂.* This is clear if o lies on the side of a. Otherwise the chain of b is not empty by (4.1). Its first line J ends before W₁ does, by 2, and by (4.2), 2, o → b contains everything behind its lap 10.
4. By 2 all lines in the chain of b end before W₁ does, and c leaves them where b does. So the prices of b and c can differ only if the chain of c goes on to a line L and the one of b does not. L goes on beyond the place up to which o → b and o → c agree by 1, otherwise b would follow it as long as c. Its back end E separates on X or no later than the place where the line before L is left. This is in front of M₂: if o lies on the side of b, X contains at most five laps of J, and the others end before W₁ does, too. Use (6) with the third point E at M₂, once for o → b and once for the path from o to the front end of L. This gives the two statements about E and L.
5. In (a) L would contain lap 6 of M₂ and all of M₃. That is impossible as in 2.
6. *16 laps.* By (4.2), 2 and 3, all numbered laps of L lie on a → c: if o lies on the side of b, L is not the first line of the chain of c, and otherwise nothing is counted differently. ∎

(Lean: `Short/ThirdD.lean`, `no_third`, `first_third`, `Short/ForkD.lean`, `Short/LastLapD.lean`, `Short/BackD.lean`.)

**(5.2)** *X and Z are both there, and one point c serves both.* Use (5.1)(a) from both sides, and (6). Then a → c shows the first lap of M₃ and c → b not its last one. And c → b shows the last lap of M₄ and a → c not its first one. So (5.1)(b) holds on both sides, with a line L and its back end E on the left, and with a line L′ and its back end F′ on the right.

* L contains lap 6 of M₂ and lap 1 of M₃. So r(L) > r(M), and M contains no lap of L. *L has at most five laps on a → b.* Otherwise take six of them in a row. L does not contain all of M₂, so they begin behind the beginning of M₂, and they end before M₃ ends. None of them lies inside M₂ or M₃. So the first one ends behind M₂, and the last one begins before M₃. Move them by one copy of W. Now the first one ends behind M₃, and the last one begins before M₄. So a → c does not show the first and c → b not the last, against (6). The same holds for L′.
* a → F′ contains the first lap of M₅ and everything in front. So it follows a → b beyond the place where c leaves it, and shows at most five laps of L. So by the tool F′ → c shows at least the last 16 − 9 = 7 laps of L, with everything behind. In the same way E → c shows the last seven laps of L′. By (3.1), used in both directions, L = L′. So E = F′.
* But E → b and a → F′ both contain M₃. Crossing over there gives a path from E to E that is not empty. Contradiction. ∎

(Lean: `Short/PairD.lean`, `pair`.)

**(5.3)** *There is no left line.* By (6.9) at most one visible turn comes before Z, and its line is light. a → u leaves a → b at the end of W₁ or before. Lemma (5.1), read from the right, holds for every point c that has on Z the price of the start of the turn about Z.

*No visible turn comes before Z.* Hidden turns change no price on Z. So u has this price, and we may take c = u. But a → u shows no lap of M₃. So by (6) u → b contains all of M₄, against (5.1)(a) from the right.

*One visible turn comes before Z.* Let T be its line, v the start and c the end of this very turn. In front of it and behind it there are only hidden turns. They change no price on T and none on Z. So u and v have the same price on T, and c has on Z the price of the start of the turn about Z. And the departures of v and c on T are exactly n apart. Direct T toward c, and let E = T⁻ be its back end. By (6.6), *arms*, u and v lie at least 11 laps outside of a and b on T. So a → E leaves a → b where a → u does, by the second item of (6.6), and E → b shows lap 6 of M₂ and everything behind.

1. T has at most 15 laps on a → b. The prices of a and c on T are at least h + 1 apart, so a → c shows at least h − 12 laps of T.
2. *a → c does not contain all of M₃.* On T the departures of v and c are n apart, those of v and a at most h + 9, those of a and b at most 19. So c leaves T at least n − (h + 9) − 19 ≥ 21 laps behind b. So b → c shows six laps of T outside of a → b, and E → c contains them, too. Up to the end of these six laps E → c lies on T. E → b does not contain them, otherwise crossing over would give a path from b to b that is not empty. So *everything that E → c and E → b have in common from E on lies on T.* If a → c contained all of M₃, both would contain lap 6 of M₂ and M₃, and they would agree up to the end of M₃. So T would contain a lap of M₂ and all of M₃. That is impossible.
3. So by (6) the assumptions of (5.1)(b) from the right hold, with a line L and its back end F′. a → F′ contains the first lap of M₅ and everything in front, and b → c shows at least 16 laps of L, at most five of them on a → b as in (5.2).
4. a → F′ shows at most the 15 laps of T on a → b. So F′ → c shows at least the last (h − 12) − 19 ≥ 17 laps of T. So T = L or h(T) < h(L), by (3.1). b → E follows b → a beyond the place where c leaves, so it shows at most five laps of L, and E → c shows the last seven. So T = L or h(L) < h(T). So T = L and E = F′, and there is the same contradiction as in (5.2). ∎

(Lean: `Short/TurnD.lean`, `absent`, `turned`. There step 2 is proved by looking along T to its front end.)

**(5.4)** *A light line T between X and Z.* Let T be turned between X and Z, from c to c′. If the turn leaves the price on X or on Z unchanged, one of the two points serves both X and Z, and (5.2) applies. Otherwise D_T(c) is at most 29 away from D_T(X), and D_T(c′) at most 29 from D_T(Z), by (8.7). And D_T(X) and D_T(Z) lie at most 9 outside of the interval between D_T(a) and D_T(b), by (8.4). This interval has at most 15 + 4 laps, by (8.3). So n ≤ 2 · 29 + 18 + 19 = 95 < 97. Contradiction. ∎ (Lean: `Step/Fork.lean`, `between_one`, `Fork.short`.)

So (6) holds at the next stage if W has no run with 16 laps. (Lean: `Short/ShortWork97.lean`, `short97`.)

## 6. Medium runs, and rule (3)

In (6.1) to (6.5) the longest run on the periodic word of W has 16 to 25 laps. Let B be a run of **largest period** among those with at least 16 laps. Only its copies are used. κ is its number of laps.

**(6.1)** *a → c does not contain lap 11 of the first copy of B that begins behind σ + 2|W|.* Mirror image: c → b does not contain the last 11 laps of the last copy that ends before σ + 4|W|.

*Proof.* Let B₁, B₂, B₃ be consecutive copies, B₃ the one in the claim. B₁ begins behind σ. X begins before the strip, so it contains at most five laps of B₁, and none of B₂. Suppose that a → c contains lap 11 of B₃. Then (4.2) applies. By (4.2), 1, for B₁, o → b contains B₁ from lap 10 on and everything behind, and b leaves X before this lap ends.

1. *Let K, K′ be consecutive runs with at least 16 laps, from B₁ on, and K′ in the chain of b. Then the line R before K′ in the chain is K.*
   * *K = B₁.* K′ contains no lap of B₁, since B has the largest period. So by (6) at the last six laps of B₁ the path from o to the back end of K′ contains lap κ − 5 ≥ 11 and everything in front.
   * *K later.* K begins behind lap κ − 6 ≥ 10 of B₁. So o → b contains all of K, and the path from o to the front end of K′ does, too. K′ contains at most five laps of K, at the end of K, by (8.1). So by the tool, read backwards on this path with the back end of K′ as the third point, the path from o to the back end of K′ shows at least the first 16 − 9 = 7 laps of K.
   * So K′ does not separate on X, and R is left behind lap 6 of K and before lap 6 of K′ ends. If R begins with K or before, it contains six laps of K, so R = K.
   * Let R begin behind the beginning of K, R ≠ K. At least six laps of R lie on a → b by (4.2), 2 and 3. So R ends behind K, otherwise they would lie on K. So R begins behind the beginning of the last six laps of K, otherwise it would contain them. These six laps lie on the common part of a → b and o → b, also for K = B₁, since κ − 5 ≥ 11. So the laps of R are counted as they are, at least 16. R begins in front of K′, otherwise they would lie on K′. So it is a run with at least 16 laps between K and K′, and there is none.
2. *B₃ is not in the chain of b.* Otherwise all runs with at least 16 laps from B₁ to B₃ are in it, one directly after the other, by 1. Let C₁ = B₁, …, C_{s+1} = B₂, …, C_{2s+1} = B₃ be those of largest period, and let N_j be the line directly behind C_j in the chain, 1 ≤ j ≤ 2s. N_j carries a run with at least 16 laps, so r(N_j) ≤ r(C_j), and N_j contains no lap of C_j by (8.1). Let p be the point of the path a → b at σ, and let τ be the left multiplication with p W p⁻¹. On the periodic continuation of the strip it moves each place forward by one copy of W. So τC_j = C_{j+s} and τN_j = N_{j+s} for j ≤ s. We say that a number g *separates* N_j on C_j if exactly one of the two ends of N_j follows C_j for g laps, seen from o.
   * *The gate at C_j separates N_j on C_j.* b follows N_j beyond the place where b leaves C_j. So b and the front end N_j⁺ leave C_j at the same place. By the fourth condition for the next line in section 2 the back end N_j⁻ is on the other side of the gate.
   * *At most one of the numbers 16, 21, 26 separates N_j on C_j.* Suppose that g and g′ do, g′ ≥ g + 5. An end that follows C_j for g′ laps follows it for g laps, too. So one end of N_j follows C_j for g′ laps, and the other one not even for g laps. The path from o to the first one contains the laps g to g + 5 of C_j. Use (6) at these six laps, with the other end as the third point. It does not show lap g. So the path between the two ends contains lap g + 5, and this path is N_j. But N_j contains no lap of C_j.
   * *Moving by one copy.* *For j ≤ s the ends of N_{j+s} leave C_{j+s} at the places τp, where p are the places at which the ends of N_j leave C_j.* Let E be an end of N_{j+s}. The path o → E shows where E leaves C_{j+s}. The path τo → E is the image under τ of the path from o to the corresponding end of N_j. We show that the two paths have a mark of C_{j+s} in common. Then by crossing over they agree behind it, and both leave C_{j+s} at the same place.
     Let C_j and C_{j+s} have κ_j ≥ 16 laps on a → b, and number them there. o → b contains the whole run C_{j+s}, since j + s ≥ 2. So the path from o to the front end of N_{j+s} contains it, too. By (6) at its last six laps the path from o to the back end contains its laps 1 to κ_j − 5. For j ≥ 2 the same is true for C_j and N_j, and we put e = 0. For j = 1 let e be the number of laps at the beginning of the run B₁ that o → b misses, because it reaches the line of B₁ only inside the run. If it reaches the line in front of the run or where the run begins, then e = 0. If e > 0, the numbered laps of B₁ are the laps e + 1 to κ₁, and there are at least 16 of them, since B₁ is in the chain. So as before the paths from o to both ends of N₁ contain the laps e + 1 to κ₁ − 5. So in all cases at least the laps e + 1 to κ_j − 5 are common, and these are at least 11.

   Now compare the gates. The gates at C₁, C₂, … are consecutive letters of the sequence of gates, since no line between them has a larger period. For j ≥ 2 the numbered laps of C_j and C_{j+s} are the laps on a → b, by (4.2), 3. So they are numbered from corresponding places. So by the third item the gate at C_j separates N_{j+s} on C_{j+s}, too. By the second item it is equal to the gate at C_{j+s}. If B₁ is numbered from its first lap on a → b as well, this holds for all j from 1 to s, and the sequence contains a square. That is impossible. So B₁ is numbered from another place. By (4.2), 3, it is the first line of the chain, and the gates at C₁, C₂, … are g₀, g₁, …. If s ≥ 2, then g_i = g_{i+s} for 1 ≤ i ≤ s − 1, which is impossible by section 2. So s = 1. The gate at B₁ is 26. So b and N₁⁺ follow B₁ for fewer than 26 laps, and N₁⁻ for at least 26. So N₁⁻ leaves B₁ behind the place where N₁⁺ leaves it. The gate at B₂ is 16, and b and N₂⁺ follow B₂ for at least 16 laps. So N₂⁻ does so for fewer than 16, and leaves B₂ in front of the place where N₂⁺ leaves it. That contradicts the third item.
3. *Equal prices.* a → b and a → c contain B₂. So by crossing over o → b and o → c agree through lap 11 of B₃, and b and c leave X at the same place. By 1 and 2 no line of the chain of b begins behind B₃. So all lines of this chain are left before lap 1 of B₃ ends: those from before the strip end before W₁ does, those in the strip with at least 16 laps on a → b have at most the period of B, and another one can only be a first line that is counted differently, see (4.2), 4. Its run on a → b begins with lap 10 of B₁ or before, since o → b and a → b agree from there on. If it went on beyond B₁, it would contain the last six laps of B₁. So it ends with B₁ at the latest. If the prices of b and c differ, one of the paths goes on from a common line, or from X, to a line N with at least 16 numbered laps, and the other one does not. So N reaches beyond lap 11 of B₃. Its back end does not show lap 1. So by (6) N contains the laps 6 to 11, and N = B₃. But b follows B₃ through all its laps, at least 16. So B₃ would be in the chain of b, against 2. ∎

(Lean: `Medium/Side97.lean`, `one_side_left`, `Medium/Row97.lean`. For step 2 see `Gates/CountD.lean`, `Step.sep`, `Sep.far`, `Sep.unique`, then `Gates/MoveD.lean`, `twin`, and `Gates/FiveD.lean`, `Chain.rounds`. If B₁ is numbered from another place, it is `Gates/HiddenD.lean`, `Chain.veiled`, and `Medium/Hide97.lean`, `hidden_case`.)

*Two cases.* Let B₃ be the first copy of B that begins behind σ + 2|W|. So it begins at σ + 3|W| or before. We measure its beginning and its end in letters. Runs that only touch an edge are allowed. For example, for W = x¹⁶y with the line of x the run begins exactly at the edges. Then B₃ begins at σ + 3|W|, and we are in case (6.3).

**(6.2)** *B₃ ends before σ + 3|W|.* Then the next copy B₄ ends before σ + 4|W|, and the one behind it does not, since B₃ ends behind σ + 2|W|. So the two runs in (6.1) are B₃ and B₄. c → b does not contain the last 11 laps of B₄, so it shows nothing of B₃. So by the tool a → c shows at least κ − 5 ≥ 11 laps of B₃. That contradicts (6.1). ∎

**(6.3)** *B₃ ends at σ + 3|W| or behind.* It ends before σ + 4|W|, since it contains no whole copy of W. The next copy does not. So both runs in (6.1) are the same copy B₃. We call it B\*. a → c shows α ≤ 10 of its laps, c → b shows β ≤ 10. By (6) and (3) both are positive, and α + β ≥ κ − 4 ≥ 12. So one of them is at least 6. Let B₂ be the copy in front of B\*.

Let N be the line along which c leaves a → b, seen from X. It is c that follows N for at least 16 numbered laps and not b, since a → c passes all runs in front of B\*. Both paths agree through B₂. So as in step 3 above the back end E of N leaves before lap 1 of B\* ends. N is not the first line of the chain of c. Otherwise its back end would separate on X and not show lap 1 of B₂. Since a → c contains B₂, N would contain the laps of B₂ from number 6 on, so N = B₂, and b follows B₂, too. So by (4.2), 3, all numbered laps of N lie on a → c, at least 16. Let i be the number of laps of N on a → b.

* *α ≥ 6.* N contains lap 6 of B\*, but not the laps 1 to 6. So it begins inside B\*, and it contains a lap of B\*. So r(N) > r(B), B contains no lap of N, and i = 0.
* *α ≤ 5 and i ≥ 6.* If N contained no whole lap of B\*, it would begin inside B\*, and its six laps would lie on B\*. So N contains a lap of B\*, and r(N) > r(B). N contains at most five laps of B₂, so its copy N₂ in front of B₂ begins behind lap 10 of B₁ and is seen from o. B₂ contains no lap of it. So by (6) the back end of B₂ separates behind the first of the last six laps of N₂. Suppose that B₂ is in the chain of b, and let R be the line before it. By step 1 of (6.1) it is a run with at least 16 laps on a → b. Its period is at most r(B), so it contains no lap of B₂ and ends before lap 1 of B₂ does. N contains lap 1 of B\*, since α ≥ 1, so N₂ contains lap 1 of B₂. So if R began behind the beginning of the first of these six laps, it would lie on N₂, which has a larger period. Otherwise R contains this lap, and r(R) ≥ r(N) > r(B). Both contradict the choice of B. So B₂ is not in the chain of b, and step 3 of (6.1) with B₂ in place of B₃ says that X gives the same price to b and c. Contradiction.
* So *i ≤ 5.* The same holds from the right, for a line N′ with the back end F′.

F′ → b does not show the last lap of B\*. So by (6) a → F′ shows B\* up to lap κ − 5 ≥ 11 and one more letter. So it follows a → b beyond the place where c leaves, and shows at most five of the laps of N on a → c. So by the tool F′ → c shows the last 16 − 9 = 7 laps of N and everything behind. In the same way E → c shows the last seven laps of N′. By (3.1), used in both directions, N = N′. So E = F′. But a → E does not show the first lap of B\*, and F′ → b not the last one, against (6). ∎

(Lean: `Medium/Part97.lean`, `Medium/Left97.lean`, `Medium/Cut97.lean`. There the cases α ≥ 6 and α ≤ 5 are treated together.)

**(6.4)** *An inside line Y with 16 to 25 laps is turned between X and Z.* Let the turn lead from c to c′. As in (5.4) we may assume that it changes the price on both X and Z. We show that D_Y(X) = D_Y(a) and D_Y(Z) = D_Y(b). Then by (8.7) and (8.3) D_Y(c) is at most 29 away from D_Y(a), and D_Y(c′) at most 29 from D_Y(b), and D_Y(a) and D_Y(b) are at most 25 + 4 apart. So n ≤ 29 + 29 + 29 = 87 < 97, a contradiction.

Direct Y from a to b. Its run lies in the strip, so r(Y) ≤ r(B) by the choice of B.

1. *a → Y⁺ contains all of B₂, the copy in front of B₃.* By the first two items of (6.6) c′ → b joins a → b where Y⁺ → b does. Only hidden turns lie between c′ and the turn about Z, so by the third item of (6.6) c′ has on Z the price of the start of this turn. So by (6.1) from the right Y⁺ → b shows at most 10 laps of the last copy B′ that ends before σ + 4|W|. By the tool a → Y⁺ shows its first lap. B′ is B₃ or a later copy. And B₂ ends before lap 1 of B₃ does, since it contains no lap of B₃.
2. Let C be B₂, or B₁ if Y is the line of B₂. Then Y is not the line of C, and r(Y) ≤ r(C). So Y contains no lap of C, by (8.1). a → Y⁺ contains all of C by 1. So by (6) at the last six laps of C, with the third point Y⁻, *a → Y⁻ contains the laps 1 to κ − 5 of C.* So both paths a → Y⁺ and a → Y⁻ contain the laps 1 to 11 of C.
3. The run of X ends before W₁ does. So X contains no lap of B₂ and at most five laps of B₁, and a → o shows at most five laps of C. So by the tool, for a → Y⁺ as well as for a → Y⁻, the path from o to this end of Y agrees with the path from a from lap 10 of C on.
4. The last part of a → Y⁺ and of a → Y⁻ runs along Y. It begins behind the beginning of lap 11 of C, otherwise Y would contain this lap. So by 3 it begins inside the part that the paths from a and from o have in common, and the letter in front of it belongs to this common part, too. So neither of the two paths has reached Y earlier than the other one, and both reach Y at the same place. Read backwards this says: seen from each of the two ends of Y, a and o leave Y at the same place. So D_Y(X) = D_Y(a).

The same argument from the right gives D_Y(Z) = D_Y(b). ∎ (Lean: `Medium/Between97.lean`, `sight_a`, and `Medium/Medium97.lean`.)

**(6.5)** *There is no left line.* Let C′ be the last copy of B that ends before σ + 4|W|, and C the copy in front of it. Let c be any point that has on Z the price of the start of the turn about Z. By (6.1) from the right c → b does not contain the last 11 laps of C′. So it shows nothing of C, and a → c shows at least κ − 5 ≥ 11 laps of C. The whole laps of C fill at most |W| letters, as we show below. Less than one lap is left behind the last whole lap, and C ends at σ + 2|W| or behind. So its first whole lap ends behind σ + |W|, and a → u shows no lap of C. So u does not have this price on Z. Hidden turns change no price on Z. So by (6.9) exactly one visible turn comes before Z, about a line T with at most 25 laps. Now let c be the end of this very turn. Behind it there are only hidden turns, so c has this price on Z. In front of it there are only hidden turns, too, so u has on T the price of the start of the turn. By (6.6), *arms*, u and c lie at least 11 laps outside of a and b on T, on opposite sides. Direct T toward c. Then by the second item of (6.6) a → u leaves a → b together with a → T⁻, and a → c together with a → T⁺.

* T⁻ → b contains C from lap 6 on, by the tool, and a → T⁺ contains the first 11 laps of C. So by crossing over T contains the laps 6 to 11 of C. So *T is the line of C.*
* Then T contains no lap of C′, and a → T⁺ does not show the first lap of C′. So T⁺ → b contains C′ from lap 6 on. c → b joins a → b where T⁺ → b does. So it contains the last κ − 5 ≥ 11 laps of C′. That contradicts (6.1). ∎

*The length of a run.* Let the periodic word … W W W … contain Uᵏ with a current lap U and k ≥ 2, and let r = |U| and v = |W|. Then kr ≤ v. Suppose that kr > v, and compare this Uᵏ with the same one moved by v letters. If r does not divide v, write v = dr + t with 0 < t < r. Then lap d + 1 of Uᵏ and the first lap of the moved one overlap in r − t letters, and U has a border. If r divides v, then the first v letters of Uᵏ are a power of U, and they are a cyclic rotation of W. But no rotation of W is a proper power, and for r = v the laps U and W would be in the same class, although they have different ranks. (Lean: `Medium/Help97.lean`, `fitsTurn97`.)

(Lean: `Medium/Ends97.lean`, `Medium/Work97.lean`. There the last step is a little different.)

So (6) holds at the next stage if the longest run of W has 16 to 25 laps. (Lean: `Medium/Medium97.lean`, `medium_work`.)

### Rule (3) for W without a long run

Now let (3) fail for the later lap W at the next stage: a → b contains at least five copies of W in a row, a → u contains the first one and z → b the last one, and three copies in a row are touched by neither path. The *stretch* is the part of a → b on the periodic word of W.

**(6.6)** *Facts about turns.* A turn about V leads from c to c′. In prices on V the order is c, a, b, c′, and c is at least h + 1 away from b, c′ from a. A line with κ(V) ≥ 16 is visible. Two points that leave V at the same place, seen from one of its ends, have prices at most 9 apart.

* *Arms.* If κ(V) ≤ 25, every point with the price of c leaves V at least (h + 1) − 9 − 29 ≥ 11 laps outside of a and b. The same holds for c′. (Lean: `Step/Fork.lean`, `Turn.arms_of`.)
* *Leaving together with the end.* *Let the departure of a point t on a line V lie at least 10 laps beyond the departures of both a and b, in the direction of the end V⁺. Then a → t and a → V⁺ leave a → b at exactly the same place, and b → t and b → V⁺ leave b → a at the same place.*
  *Proof.* First let V⁺ be the end that is not the deciding one, and let m be the larger one of D_V(a) and D_V(b). Then D_V(t) ≥ m + 10. By (8.3) both a → t and b → t contain the six laps of V between the lap boundaries m + 3 and m + 9, in the direction of V⁺. If V⁺ is the deciding end, let m = D_V(t). Then D_V(a) and D_V(b) are at least m + 10, and both paths contain the six laps between m + 9 and m + 3. So in both cases a → t and b → t contain the same mark of V. By crossing over a → t and a → V⁺ agree up to the end of this mark. But a → b does not contain the mark. Otherwise b → t up to the mark, followed by the rest of a → b, would be a path from b to b that is not empty. So a → t and a → V⁺ leave a → b before the mark ends, where they still agree. The same argument works from b. ∎ (Lean: `Frame/Error10.lean`, `block3`, `Exposed3.shared`, and `Frame/FixedExit.lean`, `base_avoids`.)
* *Hidden turns* change no price on a visible line. A row of hidden turns from u to z has u = z, or a line V, the *pivot*, on which u and z lie at least 10 laps outside of a and b, on opposite sides. (Lean: `Frame/Views.lean`, `Pinned.still`, and `Step/Pivot.lean`, `Steps.compress`, `Row.cases`.)
* *A visible turn about a light line* (κ ≤ 15) changes the price on another visible line by at most 18. (Lean: `Step/NoLeft.lean`, `Turn.drift_of`.)
* *Conflict.* No point lies 10 laps outside of a and b on two visible lines. So *two visible turns that follow each other are never both about lines with κ ≤ 25.* (Lean: `Frame/Error10.lean`, `conflict3`, and `Step/Fork.lean`, `two_short`.)

**(6.7)** *Only lines from inside.* (This does not use that there is no long run.) Call a turned line V with κ(V) ≥ 16 *left* if its run on a → b begins before the stretch. **There is no left line,** and in the same way no right one.

*Proof.* Let V be the first left line in the row and c the start of its turn. Its run ends before the first copy of W does. c is at least h + 1 away from b in price, on the side of a, since the order on V is c, a, b. By (8.3) this is also the side of a in departures, as κ(V) ≥ 16.

* *No line with κ ≥ 16 is turned before V.* a → u contains the first copy of W, so u leaves V where b does, and their prices are at most 9 apart. All visible turns before V are about light lines, so there is at most one. So the prices of c and b are at most 9 + 18 = 27 < h + 1 apart. Contradiction.
* *Let V′ be the last such line before V,* and c″ the end of its turn. V′ is not left. Between V′ and V there is at most one visible turn, about a light line. So c″ is at least h + 1 − 18 away from b on V in price, still on the side of a, and h − 26 ≥ 22 in departure. So b → c″ shows at least 18 laps of V, in the direction in which b → a runs along V. Direct V as it runs on a → b. Then a → b and c″ → b both run along V toward V⁺. Cross from V⁻ over to each of them at a mark of its run. Both times the result is the path V⁻ → b. So a → b and c″ → b leave V at the same place and agree from there on. So b → a and b → c″ agree at least as far as through the last 16 laps of V on a → b. Look at the last six of them. The run of V′ begins behind the beginning of the run of V, since V is left and V′ is not. It ends behind the end of the run of V, otherwise its 16 laps would lie on V. So it begins behind the beginning of these six laps, otherwise it would contain them. So b → c″ leaves V′ where b → a does, and the prices of c″ and a on V′ are at most 9 apart. But they are at least h + 1 apart. Contradiction. ∎

(Lean: `Step/Inside.lean`, `only_inside`.)

**(6.8)** *If the periodic word of W has no run with 26 laps, rule (3) holds for W at the next stage.*

*Proof.* By (6.7) each turned line with κ ≥ 16 has its run inside the stretch. So all turned lines have κ ≤ 25, and by (6.6) at most one visible turn occurs.

* If there is none, u = z, or there is a pivot V. If there is one, about V, the hidden turns do not change the price on V. So by (6.6), *arms*, u and z lie outside on V, too.
* *u = z.* Then a mark M in one of the three copies is touched by neither path, against (6).
* *Otherwise* u and z lie at least 10 laps outside of a and b on V, on opposite sides. Direct V so that u lies toward V⁻ and z toward V⁺. So a → u shows six laps of V that a → b does not show, and by the second item of (6.6) it leaves a → b together with a → V⁻. In the same way b → z leaves b → a together with b → V⁺. Let μ₁, μ₂, μ₃ be the copies of a mark M in the three missed copies of W. a → V⁻ does not show the first lap of μ₁. So by (6) V⁻ → b contains the last lap of μ₁ and everything behind. V⁺ → b does not show the last lap of μ₃. So by (6) on this path V⁻ → V⁺ contains the first lap of μ₃ and everything in front, back to the last lap of μ₁. So V contains the whole middle copy of W. That contradicts (8.1). ∎

(Lean: `Step/LightLoss.lean`, `light_loss`, and `Step/Pieces.lean`, `three_light`.)

### The cases of rule (6)

**(6.9)** Here the assumption is again that (6) fails for W, as in section 1, and that the periodic word of W has no run with 26 laps. Left, right and inside lines are defined in section 2. No run contains a whole copy of W, so no line is left and right.

* *In the row the left lines come first, then the inside lines, then the right lines.* Otherwise a left line V comes directly after a line V′ that is not left, among the lines with κ ≥ 16. Then the second item in the proof of (6.7) gives a contradiction. It does not use that u and z keep a copy of W. From the right it is the same.
* So all visible turns between X and Z are about lines with κ ≤ 25, and by (6.6) there is at most one: none, a light line (5.4), or a line with 16 to 25 laps (6.4). If there is no left line, this holds for all visible turns before Z, see (5.3) and (6.5). The same holds if there is no right line.
* *There is neither a left nor a right line.* Then all turned lines have κ ≤ 25. The common beginning of a → u and a → b ends at σ + |W| or before, and the common end of z → b and a → b begins at σ + 5|W| or behind. So W₂, W₃, W₄ are touched by neither path, and the proof of (6.8) gives a contradiction word for word. ∎

(Lean: `Step/Fork.lean`, `fork`, and `Step/Strip.lean`, `Fails.picture`, `Fails.ne`, `Fails.not_across`.)

## 7. Long runs

What is left is a lap W whose periodic word has a run with 26 laps or more. Then (6) and (3) hold for W at the next stage, too. The proof is in [long-runs.md](long-runs.md). It uses sections 1 and 2, the facts in section 8, and nothing of sections 5 and 6.

In Lean, rule (6) is `Long/LongField97.lean`, `long_field97`. Rule (3) is `Assembly/FinishInside97.lean`, `inside97`, with the pieces in the folder `ThreeLaps`. By (6.7) only lines from inside have to be treated there.

## 8. The facts that are only quoted above

In this section X and Y are different current lines of one stage, seen as observers, and a, b, z are points. κ counts whole laps on a → b. All facts are proved from (6) and (3), and from the size of n where turns are involved.

**(8.1)** *Lines and laps.*
* Different current lines have at most five whole laps in a row in common. (`Frame/Burnside/Paths/Ranks.lean`, `no_mark_on`.)
* If r(X) ≤ r(Y), then X contains no whole lap of Y. (`Step/FollowReal.lean`, `Dir.no_lap`.)
* Every later lap W contains V⁶ for a lap V of the rank that is just being killed. (`Frame/Burnside/Induction/Step.lean`, `inside`.) *If W occurs in a preferred word, then V⁶ occurs, too. So V is a current lap, W contains a mark of a current line, and no current line contains W.* (`Frame/NoReturn.lean`, `Inside` and the private lemma `off_line`, and `Frame/AllLaps.lean`, `of_grades`. If W⁶ occurs, this is also `later_not_on` in `Frame/Burnside/Paths/Ranks.lean`.)

The reasons: a lap has no border, so it has no period shorter than itself, and it lies on its own line only at the lap boundaries. And by the choice of the ranks the sixth power of a shorter lap of the same rank does not occur on a line.

**(8.2)** *The gates give well defined prices.* The first line of a chain and the next one are unique. The two ends of Y have the same price on X, which we call p_X(Y). If z follows a line for 26 laps, z has the price of this line. (`Gates/RuleD.lean`, `Starts.unique`, `Leave.unique`, `End.exists`, and `Gates/LawsD.lean`, `value_ends`, `value_freeze`.)

**(8.3)** *Prices and departures.*
* D_X(z) ≤ p_X(z) ≤ D_X(z) + 9, for points and for ends of other lines. (`Frame/Error10.lean`, `point_cost10`, `line_cost10`.)
* If the paths from one of the two ends of X to two points leave X at the same letter, the prices of these points on X are at most 9 apart. It does not matter which end it is. (`Frame/Crossless.lean`, `same_price`.)
* If D_X(a) and D_X(b) are at least k + 4 apart, k ≥ 6, then a → b contains k whole laps of X. (`Step/KeptCopy.lean`, `wide_laps`.) More exactly, let D_X(t) ≥ D_X(z) + 10 for two points z and t. Then z → t contains all laps of X between the lap boundaries with the numbers D_X(z) + 3 and D_X(t) − 1, in the direction away from the deciding end, and t → z contains them in the other direction. The 3 comes from (8.6), and the 1 from rounding up. (`Frame/Error10.lean`, `block3`.)
* Let a → b contain k ≥ 6 whole laps of X, one directly behind the other. If they lead away from the deciding end, then D_X(b) ≥ D_X(a) + k − 6. If they lead toward it, then D_X(a) ≥ D_X(b) + k − 6. (`Step/Inside.lean`, `ordered`.)

The number 9 is 3 + 6, see (8.6).

**(8.4)** *Two observers.*
* If D_X(Y) and D_X(z) are at least 10 apart, then p_Y(X) and p_Y(z) are at most 9 apart, and the departures as well. If they are at least 30 apart, then p_Y(X) = p_Y(z). (`Frame/Error10.lean`, `thin10`, `fixed35`.)
* In prices: if p_X(Y) and p_X(z) are at least 19 apart, then p_Y(X) and p_Y(z) are at most 9 apart. If they are at least 39 apart, then p_Y(X) = p_Y(z). Here z may also be a third line. (`Frame/Grid111.lean`, `W21`, `lock45`.)
* If D_Y(a) ≠ D_Y(b), then D_X(Y) lies at most 9 outside of the interval between D_X(a) and D_X(b). (`Frame/Error10.lean`, `agree10`, and `Frame/Views.lean`, `between`.)

The reason is that 10 laps between two departures show a mark, and 30 laps show 26 laps in a row. Then crossing over, or (8.2), applies.

**(8.5)** *Short points.* Let a be a point. Above each point of the next group there is exactly one point that is short for a. (`Frame/Chain111.lean`, `lift`. Two points have the same image exactly if turns lead from one to the other, `Frame/LiftRowN.lean`, `pointOrbit`.)

Let (a, b), (a, u), (b, z) be short pairs, and let u and z have the same image. Then one of three things holds. Either u = z. Or there is a hidden line, the *pivot*, on which the departures of u and z lie on opposite sides of the interval between those of a and b, each at least 10 outside of it. Or u and z are connected by a row with one, two or three visible turns. Hidden turns may occur in front of them, between them and behind them. The hidden turns change no price on a visible line. In each visible turn, about V from c to c′, the order on V is c, a, b, c′ as in section 2. (`Step/BaseLaps.lean`, `chain_cases`, from `Frame/UnitCorridor.lean`, `corridor`, and `Step/Pivot.lean`, `Row.cases`.)

**(8.6)** *Hidden and visible.* Look at a point z from both ends of X. From the deciding end o the path to z leaves X at a certain place, and the path from the other end leaves X at another one. In a tree the two places are the same. Here they may differ a little, in both directions. Measure both places in the same coordinate along X, the one that increases away from o. Let A = D_X(z) be the first one and B the second one, both rounded up to laps. The **band** of z on X is the set of all integers i with

B − 3 ≤ i ≤ A.

*X is hidden for a and b if the bands of a and b have a number in common, otherwise visible.* (`Frame/Error10.lean`, `Band3`, and `Frame/Views.lean`, `Pinned`.)

An example in the free group: let X be the line of the one-letter word x, and a and b two points on it, three laps apart. Their departures are 0 and 3, also seen from the other end. Their bands are −3, …, 0 and 0, …, 3. So X is hidden, although a and b leave it at different places.

Rule (3) gives B ≤ A + 3, so the band is never empty and contains A. And A ≤ p_X(z) ≤ B + 6. So each number i in the band satisfies i ≤ p_X(z) ≤ i + 9. This is where the number 9 comes from. (`Frame/LostThree.lean`, `Lost3.narrow`, `Frame/BothEnds.lean`, `fullRange`, and `Frame/Error10.lean`, `Band3.cost`.) In particular, if X is hidden, D_X(a) and D_X(b) are at most 9 apart (`Step/Pivot.lean`, `Pinned.close`). If κ(X) ≥ 16, they are at least 16 − 6 = 10 apart by (8.3), so X is visible (`Step/BaseLaps.lean`, `not_pinned`).

**(8.7)** *A turn that is seen.* Let a turn about T lead from c to c′. Let X be the line of the visible turn before it, and let c have on X the price of the end of that turn. If p_X(c′) ≠ p_X(c), then D_T(X) and D_T(c) are at most 29 apart. In the same way let Z be the line of the visible turn behind it, and let c′ have on Z the price of the start of that turn. If p_Z(c) ≠ p_Z(c′), then D_T(Z) and D_T(c′) are at most 29 apart. (`Frame/ThreeTurns.lean`, `Turn.latch`.)

**(8.8)** *The next stage is a stage.* Take the paths between short points as the preferred paths of the next group. So a word is preferred there exactly if it was preferred before and leads from a point to one that is short for it. Suppose that these paths satisfy (6) for all later laps. Then they have all the properties that section 1 asks of preferred words: the one of g⁻¹ is the inverse word, and if P U⁶ D and Q U⁶ E are preferred, U a later lap, then so is P Uᵏ E for every k ≥ 6. (`Frame/AdvanceN.lean`, `path_iff`, `advance`, `advance_framed`, and `Frame/PatchN.lean`, `splice_close`.)

**(8.9)** *Powers.* At each stage let g be an element with gⁿ ≠ 1. Then g is conjugate to a power Uᵐ, m ≥ 1, of a remaining lap U, *and U⁶ occurs in some preferred word of this stage.* This holds in the free group, and it goes over to the next stage. For this the point above g has to be chosen well: there is one, t, such that |p_X(t⁻¹X) − p_X(tX)| < n/2 for each current line X with t⁻¹X ≠ X. (`Frame/Burnside/Paths/Framework.lean`, `Old.Carries`, `Frame/CyclicLiftN.lean`, `small_lift`, and `Frame/PeriodN.lean`, `periodic_step`.)

**(8.10)** *What is lost.* Let w be a preferred word at one stage that is not preferred at the next one. Then for each k ≥ 0 with 2k + 30 ≤ n + 1 there is a remaining lap U such that w contains Uᵏ. For n ≥ 97 this includes k = 34. (`Frame/LossN.lean`, `loss`.)

*The size of n.* The facts (8.1) to (8.10) need three conditions on the highest gate F: 2(F + 23) ≤ n + 1, 5(F + 12) < 2n, and F ≤ 32. For F = 26 they say exactly n ≥ 97. (`Frame/ReadingModel.lean`, `Room`, and `Gates/ModelD.lean`, `room_six`.)

### Some exact definitions

These are needed only by readers who compare this text with the Lean files.

* *Current laps.* In the Lean files `Cur` means only that the lap has the rank that is being killed. That U⁶ occurs in a preferred word is added in `Good`, when a line is built. A current lap in this text has both properties. (`Frame/Burnside/Induction/Step.lean`, `ranks`, and `Frame/Burnside/Reading/Lines.lean`, `Good`.)
* *Departure.* Number the vertices of X by integers, in the direction away from o, such that the multiples of r(X) are lap boundaries. Let e be the number of the vertex where o → z leaves X or ends. It may be negative. Then D_X(z) is e / r(X), rounded up. For the line Y take the path to its deciding end. (`Frame/SceneReadings.lean`, `raw`, `sight`.)
* *Deciding end.* By (6) both U and U⁻¹ have the property `Deep` that the Lean files use for looking along a line. `StrongPos` makes one fixed choice between the two. The back end of the chosen direction is the deciding end. (`Frame/Burnside/Reading/Lines.lean`, `StrongPos`.)
* *Paths to ends.* Let A U⁶ B be a preferred word that contains the mark of the line, and let v_j be the lap boundaries, in order. The points v_j·B run out to the front end, and the points v_{−j}·A⁻¹ to the back end. By crossing over the paths between them run along the line, except for A and B at the two ends. (`Frame/Burnside/Paths/Lines.lean`, `cross_pow`, `back`.)
* *Following a line.* R[k] is the end of lap k of R on the path from o to R⁺, where lap 1 begins at the first lap boundary on the run. "z follows R for k laps" means: o → z and the paths from o to all points far enough out toward R⁺ agree up to R[k]. (`Frame/Burnside/Clock/Agreement.lean`.)
* *Turn.* Let q be a lap boundary on X and U its lap. The turn multiplies each point from the left with q Uⁿ q⁻¹, or with the inverse of this. (`Frame/Burnside/Reading/Rotation.lean`, `Raw.turn`.)

## 9. Why the theorem follows

**The start.** In G₀ the rules (6), (3) and (O) hold for all laps, as explained in section 1. (`Frame/FirstFrame.lean`, `first_framed`, `Frame/TowerD.lean`, `first_three`, `Frame/AllLaps.lean`, `initial`.)

**The step.** Let the three rules hold at a stage that has a current lap. Let W be a later lap.
* *(6) for W.* A word that is preferred at the next stage is preferred now, too. So if W⁶ occurs in no preferred word now, nothing has to be shown. Otherwise the periodic word … W W W … has no run with 16 laps (section 5), or a longest run with 16 to 25 laps (6.1 to 6.5), or a run with 26 laps or more (section 7). Runs may go across the boundary between two copies of W. In each case (6) holds for W at the next stage. By (8.8) the next group is then a stage.
* *(3) for W,* if W⁶ occurs in a preferred word of the next stage. This is (6.8) or section 7.
* *(O) for W* is (3.2).

(`Step/Pieces.lean`, `laps_of`, `three_of`, `steps_of`, and `Frame/TowerD.lean`, `next`.) So we get a sequence of groups G₀, G₁, G₂, …, and the three rules hold in all of them. If there is a current lap at stage i, all remaining laps are longer than i. If there is none, the group and the preferred words do not change any more.

**Every n-th power dies.** Each G_{i+1} is a quotient of G_i. We show that for each word w there is a stage at which wⁿ = 1.

1. *For each fixed word, the preferred word of its element stops changing.* This is an induction on the number of letters. The empty word and the words with one letter never change by (8.10), since they contain no eighth power. For a longer word take its first letter and the rest. Let p and q be their preferred words, and suppose that they have stopped changing. Let i be larger than their lengths, and suppose that the preferred word of the product changes at stage i. By (8.10) it contains U⁸ for a remaining lap U, and |U| > i. By (6) at the six laps in the middle p contains the first lap U, or q contains the last one. So p or q is longer than i. Contradiction. (`Frame/Limit121.lean`, `stable`.)
2. *If wⁿ ≠ 1 at stage i, then the preferred word of w⁸ is longer than i.* Let g be the element of w. By (8.9) g = a Uᵐ a⁻¹ with a remaining lap U such that U⁶ occurs in a preferred word. So there is a current lap, and |U| > i. There are fixed words P and T and a number c such that the element a U^{c+k} a⁻¹ has the preferred word P Uᵏ T, for every k ≥ 6. (Let A U⁶ B be a preferred word. Then A Uᴺ B is preferred for every N ≥ 6. Write its element as the product of A Uᴺ a⁻¹ and a B, and apply (6) at the copies 6 to 11 of U. If N is large, the preferred word of a B, which does not depend on N, is too short to contain copy 11 and everything behind it. So the preferred word of the first factor has the form A U⁶ T, where T stands for the element U^{N−6} a⁻¹. In the same way, read from the other end, there is a preferred word P U⁶ B, where P stands for a U^{N−6}. Now crossing over gives P Uᵏ T, with c = 2(N − 6).) Take j so large that jm ≥ c + 6, and put k = jm − c. Then the preferred word of gʲ is P Uᵏ T, and the one of gʲ⁺⁸ is P U^{k+8m} T. Write T = Uˢ T′, where T′ does not begin with U. Now apply (6) to gʲ⁺⁸ = gʲ · g⁸, at the six copies of U with the numbers k + s + 2 to k + s + 7 in P U^{k+8m+s} T′. The preferred word P U^{k+s} T′ of gʲ does not show copy number k + s + 1. So the preferred word of g⁸ contains copy number k + s + 7 and everything behind it. So it is longer than |U|, and longer than i. (`Frame/Burnside/Induction/Stride.lean`, `middle`, and `Frame/Burnside/Induction/Limit.lean`, `long_power`.)
3. By 1 the preferred word of w⁸ stops changing. So its length is bounded, and by 2 we have wⁿ = 1 at all late stages. (`Frame/Limit121.lean`, `power`.)

Say that two words are related if they are equal in some G_i. Then they are equal in all later groups as well. So this is an equivalence relation that is compatible with products. It contains the cancellation of inverse letters, and wⁿ = 1 for every word w. So two words that are equal in B(2, n) are equal in some G_i. (`Frame/Limit121.lean`, `congruence`, `reflect`.)

**Infinitely many elements.** Take the beginnings of the Thue–Morse sequence, written with the letters x and y. These words contain no cube UUU. So by (8.10) each of them is its own preferred word at every stage. Two of them with different lengths are therefore different in every G_i, and so in B(2, n). So B(2, n) is infinite. ∎ (`Frame/Limit121.lean`, `separate`, `Frame/Burnside/Basis/ThueMorse.lean`, `tm_no_cube`, and `Assembly/Join97.lean`, `burnside97`.)

For m ≥ 2 generators use that B(m, n) maps onto B(2, n) (`Burnside381/Join.lean`, `inf_of`).

### Where the Lean proof goes another way

The Lean proof follows this text. In some places it takes a shorter path, or one that is easier to check. Three lines of the table are only about notation.

| here | in Lean |
| --- | --- |
| The gates 26, 16, 21 | `Gates/TernaryD.lean` has the numbers 31, 25, 19 for t_i < t_{i+1}, equality, t_i > t_{i+1}. `amended` in `Gates/WordD.lean` interchanges 25 and 19, and `three` in `Gates/CountD.lean` turns 31, 19, 25 into 26, 16, 21. |
| The price, an integer number of laps | `Gates.value` works with a code for the departure that keeps its letters. `Policy.lap` in `Frame/PhaseGrid.lean` turns it into the price here. Short points are defined with 20100 times the price and the bound 10050 · n. |
| (4.2), 1, in the medium runs | The suffix that is used begins with lap 11 of B₁, not lap 10. For this rule (6) is enough. If o lies on the side of b, the place where b leaves X uses (O) as here. |
| (5.3), 2 | The path to the front end of T is cut at its back end. If it reached all of M₃, a lap of M₂ and M₃ would lie on T. |
| (6.3) | From each side it is used only that the path to c shows the first lap of B\*, counted from that side, and not the eleventh. The cases α ≥ 6 and α ≤ 5 are treated together. |
| (6.1), 2 | Another proof of the same comparison of gates. The case that B₁ is numbered from another place is a lemma of its own. |
| (6.4) | The line Y need not lie in the strip there, see the last line of this table. If the departures of a and b on it are at most 20 apart, one point serves both X and Z. Otherwise Y has 17 laps on a → b, and the places where the paths reach Y are compared with the help of (O). |
| (6.5), last step | T would contain the last laps of C and the letter behind them. This is impossible for the line of C and for every other line. |
| Left and right lines, (6.9) | Put g = 16 for the short runs and g = 26 for the medium ones. A line is left if g whole laps of it, one behind the other, lie on a → b and the first of them begins with the strip or before. Right is the mirror image. For every other visible line the departures of a and b are at most g + 3 apart, that is 19 or 29, and only this is used in (5.3), (5.4), (6.4) and (6.5). The order left, inside, right is not stated. The row is followed turn by turn, which gives the same list of cases. |
