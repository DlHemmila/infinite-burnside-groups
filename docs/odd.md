# The odd exponents from 93 on

**Theorem.** Let n ≥ 93 be odd and m ≥ 2. Then the free Burnside group B(m, n), the free group on m generators modulo all n-th powers, is infinite.

It is enough to treat m = 2, since B(2, n) is a quotient of B(m, n). The theorem is proved in Lean 4, without any gap. This text explains the proof. It contains the whole induction step by hand, except for five statements that are only quoted. They are listed at the beginning of section 8. For them the proof is in Lean only. The file names next to the statements say where each part is proved there, relative to the folder `InfiniteBurnside/Odd`. Numbers in the names of files and lemmas have no meaning for the reader. The Lean proof follows this text closely, and the last table lists where it goes another way. The case of very long repetitions has a text of its own, [long-runs.md](long-runs.md).

**The idea.** We do not kill all n-th powers at once. We start with the free group on two letters, a tree, and kill the n-th powers rank by rank. The rank of a word says how deeply repetitions are nested in it. In step i we kill the n-th powers of those words of rank i, called laps, whose sixth powers still occur. A lap of rank i is longer than i. In each of these groups every element gets one *preferred word*, and we control how the preferred words change. When the n-th power of a word U is killed, n steps along U lead back to the start. So going k times U forward is the same as going n − k times backward, and only preferred words that contain some U at least n/3 times in a row have to be changed. Words without long repetitions are never touched, and there are infinitely many of them. The work lies in one step: after a rank has been killed, the new preferred words must again behave almost as in a tree. What "almost" means are four rules, called (6), (3), (O) and (C) below. We show that they pass from one group to the next, for every odd n ≥ 93.

**How to read this text.** Section 1 explains the words and states the step. Section 2 explains how a line measures the position of points. Section 3 treats the rules (O) and (C). Sections 4 to 6 prove the step for (6) and (3) if the new word has no run of 25 laps. Section 7 points to the long runs. Section 8 contains the facts that sections 1 to 6 use, with their proofs, and the list of the five statements that are proved only in Lean. At its end are the exact definitions, for those places where sections 1 and 2 give only a simple sentence. It can be read after section 2 or when a fact is needed. Section 9 puts everything together.

## 1. The words, and the step

### Words, laps, ranks

Letters are x, y and their inverses. A word is a finite row of letters. It need not be reduced, and its powers are formed by writing it several times one behind the other. W⁻¹ is the inverse word, |W| the number of letters. A *border* of W is a word that is both a proper beginning and a proper end of W and not empty.

Put two words into one class if one is a cyclic rotation of the other one or of its inverse. We use the classes of nonempty words in which no word is a proper power and no word is a cyclic rotation of its own inverse. In each of them we choose one word without a border. The chosen word and its inverse are the two *laps* of the class. So a lap is a word that will be repeated again and again.

Each lap has a *rank*. Go through the classes in the order of their length. For a class with the word V look for sixth powers U⁶ of shorter laps U in the periodic word … V V V …. If there are none, the rank is 0. Otherwise it is one more than the largest rank of such a U, and then the lap V is chosen so that it has no border and itself contains U⁶ for a U with this largest rank. That such a choice is possible is a theorem about words, statement 1 of the list in section 8. *A lap of rank i is longer than i,* since a lap of positive rank contains six copies of a lap whose rank is smaller by one. (Lean: `Frame/Burnside/Free/Laps.lean`, `Domain`, and `Frame/Burnside/Free/Grading.lean`, `Design`, `design_exists`.)

### The groups, preferred paths

G₀ is the free group on x and y. In each of the groups G₀, G₁, G₂, … that we construct every element g has a *preferred word*. The one of 1 is empty, and the one of g⁻¹ is the inverse. In G₀ it is the reduced word. For two elements a and b, called *points*, the *path* **a → b** is the preferred word of a⁻¹b, read from a. It leads through points of the group, and b → a is the same path backwards. Multiplication from the left moves paths to paths. A path that is not empty never leads from a point to itself.

At stage i the laps of rank i or more are the *remaining* laps, and those of rank more than i are the *later* laps. A lap U of rank i is a *current* lap if U⁶ occurs in some preferred word of G_i. **G_{i+1} is G_i modulo the n-th powers of the current laps.** If there is no current lap, then no sixth power of any remaining lap occurs, since a later lap contains the sixth power of a lap of rank i. So nothing has to be killed any more, and we take the same group for all further stages.

"At the same place" always means: at the same points of the group and with the same letters, not only with the same letters.

### Lines, marks, runs

Repeat a current lap U in both directions, starting at a point of G. This gives an infinite path, a **line** L. Its *period* r(L) is |U|. A line has two *ends* and can be read in two directions. For a directed line, L⁺ is the end in front and L⁻ the one behind. The *laps* of L are the copies of U on it that begin at the marked places, the *lap boundaries*. They follow each other without gaps.

A path runs along L on a part of it if this part goes through the same points as L, with the same letters. A **mark** or *block* is six whole laps of a line, one directly behind the other. A **run** of a path is a part of it that lies on one directed line, contains at least one whole lap, and cannot be made longer on this line at either end. It begins with its first letter on the line, so it may begin and end with a part of a lap. When we count the laps of a run, we mean whole laps. Runs of a periodic word … W W W … are defined in the same way. κ(L) is the largest number of whole laps of L, one directly behind the other and in the same direction, that the path a → b contains, in one of the two directions. It is 0 if there is none. Here a and b are the two points that we talk about.

*Paths to the ends.* If a point moves out to L⁺ along L, the paths to it from a agree on longer and longer beginnings. So there is a path a → L⁺, and from some place on it runs along L. In the same way there are paths L⁻ → b and L⁻ → M⁺. A statement about an end means: it holds for all points of a fixed sequence that runs out to this end, from some point of the sequence on. Which sequence we take, and why such paths exist, is (8.14). (Lean: `Frame/Burnside/Paths/Lines.lean`, `back`, `IsRay`.)

### The four rules

In (6) and (3) a path a → c is compared with a → b from a on, and c → b is compared with a → b from b backwards. We say that a → c *shows* a lap of a → b if it agrees with a → b from a up to the end of this lap, and c → b shows a lap if it agrees with a → b from the beginning of this lap up to b. A path *touches* a lap if it agrees with a → b at least as far as to the first letter of this lap that it meets. A lap that is not shown is *missed*, even if it is touched.

* **(6)** *Six laps.* Let V be a remaining lap, a → b = P V⁶ D, and c a third point. Then a → c begins with P, the first lap V and one more letter of a → b, or c → b ends with the last lap V, the letter in front of it, and D.
* **(3)** *Three laps.* Let V be a remaining lap whose sixth power occurs in some preferred word of this stage. Let a → b contain m whole laps of V, one directly behind the other, and let a → c show the first of them and c → b the last one. Then there are no three whole laps in a row among them that are touched by neither of the two paths.
* **(O)** *No overlap.* Two preferred paths a → b and o → a never contain the same lap J, in the same direction and at the same place, wherever it lies on them. Here J is any remaining lap.
* **(C)** *Covered paths.* Let two preferred paths a → v = P J S and u → b = Q J T contain the same remaining lap J, in the same direction and at the same place. Cross over at this one lap, and let D be the word P J T. If there is a place m on the path a → b such that D begins with a → b up to m and ends with a → b from m on, then D is the path a → b.

*(O) is the special case b = a of (C).* Then the path a → b is empty, and every word begins and ends with it. But D contains J and is not empty. We keep (O) as a rule of its own, since it is used so often.

In a tree all four are clear. There a → c follows a → b up to some point, and from there on c → b does. So the two paths together cover all of a → b. At most one lap contains this point in its inside, and then both paths touch it. So of six laps in a row, a → c shows the first one and the next letter, or c → b shows the last one and the letter in front of it. And a path that starts at a leads away from a on each edge, while a path to a leads toward a. In (C) the words P J and J T are reduced, as parts of paths, and J is not empty. So P J T is reduced, too, and it is always the path a → b.

When we say that one of the paths a → c and c → b contains a part of a → b, we always mean that it shows this part, so together with everything in front of it, or everything behind it. Only in (O) and (C), and where we speak of marks and of crossing over, "contains" means: anywhere.

**The tool.** *If one path to a third point shows exactly q whole laps of a run, and the run has at least q + 6 laps, then the other path shows all laps from number q + 5 on (from number 6 on, if q = 0), and everything behind the run.*
*Proof.* By (6) at the laps q + 1 to q + 6 the other path shows lap q + 6 and everything behind it. If q ≥ 1, the laps q + 2, q + 3, q + 4 cannot all be untouched by (3). So the other path reaches into lap q + 4, and shows lap q + 5. ∎ (Lean: `Short/DecidingD.lean`, `SixWindow.retain`.) So if at most five of 15 laps are shown from one side, at least the last six are shown from the other one. (`Frame/LostThree.lean`, `Framed.clip`.)

**Crossing over.** At each stage the preferred words have this property: *if P U⁶ D and Q U⁶ E are preferred words, U a remaining lap, then P Uᵏ E is a preferred word for every k ≥ 6.* For k = 6 this says: let two paths a → b and a′ → b′ contain the same mark at the same place. Then a → b′ is the first path up to the mark, followed by the second one. See (8.8). Four consequences are used all the time.

* Two paths with the same start that contain the same mark at the same place agree up to its end.
* Crossing over never gives a path from a point to itself, since it contains a mark and is not empty.
* If a path contains two marks of the same directed line, it stays on this line between them. (By the property above there is a path that runs along the line far beyond both marks. Cross from the given path to this one, once at the first mark and once at the second one. Both results have the same start and the same end, so they are the same word. Comparing them gives the part between the marks. Lean: `Frame/Burnside/Paths/Marks.lean`, `one_stretch`.)
* *A path does not contain marks of one line in both directions.* Suppose that a → b does. Direct the line L such that the first one of the two marks leads toward L⁺. Let v be a point far out toward L⁻. By crossing over at the first mark, v → b runs along L up to this mark and then follows a → b. So it contains the second mark as well, and b → v contains it in the direction of L⁺. The path from v to a point far out toward L⁺ also contains these six laps in the direction of L⁺. Crossing over there gives a path from v to v that is not empty. Contradiction. (Lean: `Frame/Burnside/Paths/Marks.lean`, `no_opposite`.)

**No lap twice.** *A preferred path does not contain the same remaining lap J twice, in the same direction and at the same place.* Otherwise let D be the path up to the end of the later occurrence, followed by what comes behind the earlier one. Then D begins with the path up to the end of the earlier occurrence, and ends with it from there on. By (C) D is the path itself. But D is longer. ∎ (Lean: `Medium/Align93.lean`, `unique_lap`.)

### The step

> **Step.** Let n ≥ 93 be odd. Suppose that at a stage (6), (O) and (C) hold for all remaining laps, and (3) for all remaining laps whose sixth power occurs in a preferred word. Then the same is true at the next stage.

Section 9 explains why the theorem follows from it.

*Numbers.* n = 2h + 1, so h ≥ 46. Three numbers 15, 20, 25 are called *gates*. We write l = 15 for the lowest one and F = 25 for the highest one.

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

W is a later lap, and it occurs on a → b. So it contains a mark of a current line, and no current line contains a whole copy of W, by (8.1). Let M be such a mark inside W and M₁, …, M₆ its copies in W₁, …, W₆. Copies of a mark in different copies of W lie on different lines. Suppose that two of them lie on one line. Then the path stays on this line between them. If the copies of W are not neighbors, the line contains a whole copy of W, against (8.1). If they are neighbors, write W = P V⁶ Q, where V⁶ is the mark. From the beginning of one mark to the beginning of the next one we read V⁶ Q P. Both places are lap boundaries, so V⁶ Q P is a power of V, with an exponent of at least six, and W is a cyclic rotation of it. But no rotation of a lap is a proper power.

*A run that begins before the strip ends before W₁ does, and a run that ends behind the strip begins behind the beginning of W₆*, since no line contains a whole copy of W.

## 2. How a line measures points: observers, gates, prices, turns

### Departures

Every current line X is also an **observer**. One of its two ends is its *deciding end* o. It is chosen once for each pair of laps U, U⁻¹, and in the same way for all lines with this lap. Look from o, and count along X in the direction away from o. The path o → z runs along X for a while, and then it leaves X or ends. The place where this happens is the **departure** of z. We measure it in laps from a fixed lap boundary and round up. This number is D_X(z). For another line Y the paths o → Y⁺ and o → Y⁻ leave X, too, and D_X(Y) is the departure of the deciding end of Y.

In a tree the departure would be all we need. Here two observers that look at the same point need not agree well enough, and so the departure is corrected in some cases. The corrected number is the **price**.

### Following a line

Let R be a line other than X, with a direction. From some place on the path o → R⁺ runs along R. We number the whole laps of R on it from there: lap 1, 2, 3, …. A point z *follows R for k laps* if o → z agrees with o → R⁺ up to the end of lap k, including everything in front of lap 1.

### The gates

Let t₀ t₁ t₂ … = 0 1 1 0 1 0 0 1 … be the Thue–Morse sequence (t₀ = 0, t_{2i} = t_i, t_{2i+1} = 1 − t_i). Put

g_i = 25 if t_i < t_{i+1},  g_i = 15 if t_i = t_{i+1},  g_i = 20 if t_i > t_{i+1}.

So the sequence of the **gates** begins 25, 15, 20, 25, 20, 15, 25, …. What matters is this. *The sequence contains no square*: no part of it is repeated directly behind itself. *At its beginning even less is possible:* for s ≥ 2 the equations g_j = g_{j+s} for 1 ≤ j ≤ s − 1 cannot all hold. Here the comparison for j = 0 is left out. The proofs are in (8.12). (Lean: `Gates/TernaryD.lean`, `square_free`, and `Gates/WordD.lean`, `amended_free`, `erased`.)

### The chain of a point

The observer X assigns to a point z a finite sequence of directed lines, its **chain**.

* *First line.* We say that the two ends of a line R separate on X if the paths from o to them agree at most as far as o → R⁺ runs along X. R₀ is a line whose two ends separate on X, such that z follows R₀ for at least l = 15 laps. If there is none, the chain is empty. There is never more than one.
* *The gate at a line R of the chain.* Go back through the earlier lines of the chain, until a line with a larger period comes or the chain begins. Count the lines with the same period as R on the way, and skip those with a smaller one. If there are k of them, the gate at R is g_k. So the first gate is always 25. If the periods are p, q, p with q < p, the gates are 25, 25, 15.
* *Next line.* Let R be the last line so far, with the gate g. The chain goes on to another line N, if
  1. z follows N for at least 15 laps, and further than to the place where it leaves the path to R⁺,
  2. o → z and o → R⁺ agree at least as far as the paths from o to the two ends of N agree with each other,
  3. z follows R for fewer than 25 laps, and
  4. z follows R for at least g laps and the back end N⁻ follows R for fewer than 15, or z follows R for fewer than g laps and N⁻ follows R for at least g.

  There is at most one such line N. If there is none, the chain stops. It always stops, since lap 15 of R ends before lap 6 of N does. The proofs are in (8.13).

(Lean: `Gates/RuleD.lean`, `Starts`, `Step`, `Starts.unique`, `Leave.unique`, `Leave.seven`, and `Gates/CountD.lean`, `cnt`, `three`.)

### The price

We say that z *reaches the gate* at a line of its chain if it follows this line for at least as many laps as the gate says. The **price** p_X(z) is

* the departure D_X(z), if the chain is empty or z reaches the gate at an even number of its lines, the last one included,
* the larger one of the departures of the two ends R₀⁺ and R₀⁻ of the first line, if this number is odd.

Since z follows R₀, it leaves X together with R₀⁺. So the price is never smaller than the departure. Two cases are used later. *If the price is not the departure, the chain is not empty. If the chain is one line only, and z follows it for fewer than 25 laps, the price is the departure.*

To *read* a point means to assign a price to it. So a *reading* is a price.

The facts that we need about prices are (8.2) to (8.4): the price is at most 9 larger than the departure, both ends of a line have the same price, and a point that follows a line for 25 laps has the price of this line. In the same way as points we treat the ends of other lines: z may be an end.

### Comparing two chains

**(2.1)** *Let z and t leave X at the same place. Let R₀, …, R_i be the first lines of the chain of z, and let t leave the path to R_j⁺, for each j ≤ i, at the same place as z. Then they are the first lines of the chain of t, too, with the same gates.*

*Suppose in addition that the chain of z ends with R_i (or is empty), and that z and t have different prices on X. Then the chain of t goes on, to a line N behind R_i (or with a first line N). t follows N for at least 15 laps, and lap 15 of N ends behind the place where o → z and o → t separate. The paths from o to the two ends of N separate at the place where t leaves the path to R_i⁺ or before (or on X, if N is the first line).*

*Proof.* The gate at a line depends only on the lines in front of it. The conditions for the first line and for the next line speak only of the number of laps that the point follows R and N, and of the places where it leaves them. For R₀, …, R_i these are the same for z and t. First lines and next lines are unique. So the first part follows by induction. If the chain of t ended with R_i, too, both points would reach the same gates, and would have the same departure and the same price. So there is a line N. The last sentence is condition 2, or the condition for a first line. If lap 15 of N ended at the place where z and t separate or before, z would follow N for 15 laps, too. If there is a line R_i, this is beyond the place where z leaves the path to R_i⁺, by (8.13) (n). So all conditions would hold for z, and N would be in the chain of z. ∎ (Lean: `Medium/Part97.lean`, `fork_line`, and `Medium/Decision93.lean`, `fork_last`.)

### Short points and turns

The n-th power of the lap of X will be killed. So moving all points along X by n laps, in one of the two directions, does not change their images in the next group. This is a **turn** about X. On X a turn changes each price by n, and the departure as well, all with the same sign.

Two points a and z are **short** for each other if |p_X(a) − p_X(z)| < n/2 for every current line X, that is, at most h. Above each point of the next group there is exactly one point that is short for a, see (8.5). *The preferred path of the next group is the path of G between two short points.* In the picture of section 1 the pairs a, b and a, u and b, z are short. u and z have the same image in the next group. If they are different points, they are not short for each other, and they are connected by a row of turns, see (8.5).

Consider one turn about V in this row. It leads from c to c′. The row can be chosen such that the following holds for each of its turns. This is (T) in (8.5). In sections 4 to 7, and for the rows in section 8, a turn always means a turn of such a row. Only in (3.2), and where we say that turns lead from one point to another with the same image, we use arbitrary turns. On V the prices of a and c, of a and b, and of b and c′ are at most h apart. And c and c′ are n = 2h + 1 apart. So **on V the prices lie in the order c, a, b, c′** in one of the two directions, neighbors differ by at least 1 and at most h, and c is at least h + 1 away from b, and c′ from a.

A line V is *hidden* if a and b leave it so close to each other that V does not really separate them, and *visible* otherwise. The exact definition is (8.6). A visible line that is turned is *light* if κ(V) ≤ 14.

### Left and right lines

Suppose in sections 4 to 6 that the periodic word … W W W … has no run with 25 laps. A visible turned line V with κ(V) ≥ 15 is a *left line* if its run on a → b begins before the strip, a *right line* if it ends behind the strip, and *inside* otherwise. In the row of turns from u to z the left lines come first, then the inside lines, then the right lines. This is (6.9).

**X is the last left line, Z the first right line,** if there are such lines. If both are there and no visible turn lies between them, then the point c at the end of the turn about X has on Z the price of the start of the turn about Z, since hidden turns change no price on Z. So one point c has on X the price of the end of a turn, and on Z the price of the start of a turn. We say that c *serves* X and Z. By the order above p_X(c) ≠ p_X(b) and p_Z(c) ≠ p_Z(a). That is the situation which sections 4 to 6 show to be impossible. The other cases are (5.3), (5.4), (6.4), (6.5) and (6.9).

## 3. Heights, and the rules (O) and (C)

Let c be a point. For a directed line L let h(L) be the number of letters that are left on the path L⁻ → c after it leaves L.

**(3.1)** *Let M⁻ → c show the last six laps of a run of L on a path to c, with everything behind them. Then L = M or h(L) < h(M).*

*Proof.* If a path to c shows six laps of L, its part behind them is the one of L⁻ → c, by crossing over. So at least h(L) letters follow the six laps on M⁻ → c. If h(L) ≥ h(M), the six laps lie in front of the place where M⁻ → c leaves M, so on M. Then L = M by (8.1). ∎ (Lean: `Short/RayContact.lean`, `directed_contact`. There the two directions are one statement.)

**(3.2)** *(O) and (C) hold at the next stage.*

*Proof.* (O) is a special case of (C), so we only need (C). In the free group it is clear, as explained in section 1. Let J be a later lap of G, and let P J S and Q J T be preferred paths of the next group that contain J at the same place. Take the short paths of G above them, and move the second one so that the two copies of J lie at the same place. This gives

a → v = P J S and u → b₁ = Q J T.

J occurs on a path of G. So by (8.1) it contains a mark of a current line, and no current line contains J. Cross over at this mark: **a → b₁ is the path D = P J T of G.** Let b₀ be the point with the same image as b₁ that is short for a. Then a → b₀ is the path of the next group from a to the image of b₁. Let a → b₀ be the word L M, where the place m lies between L and M. The assumption of (C) says that D begins with L and ends with M. These two parts of D may overlap, or leave a gap. We show b₀ = b₁.

For two points s and t and a line Y write d_Y(s, t) = |p_Y(s) − p_Y(t)|. Call Y *wrong* for t if d_Y(a, t) ≥ h + 1. A line that is wrong for t has a mark on a → t, by (8.3) (c), and this mark determines the line. So only finitely many lines are wrong for a given point. None is wrong for b₀.

1. *d_Y(a, b₁) ≤ h + 9 for each line Y.* Suppose it is larger. Then Y has a run with many laps on D, by (8.3). J does not lie on Y. So the run ends before J ends, or it begins behind the beginning of J. In the first case D and a → v have the run and the letter behind it in common. So b₁ and v leave Y at the same place, and their prices on Y are at most 9 apart by (8.3). Since a and v are short, d_Y(a, b₁) ≤ h + 9. In the second case the same holds with u and a, read from b₁, since u and b₁ are short.

2. *The wrong lines in a row.* A line that is wrong for b₁ has at least (h + 1) − 9 − 4 = h − 12 ≥ 34 whole laps on D, by (8.3). Let X₁, X₂, …, X_k be these lines in the order of their runs along D. (If one of two runs began first and ended last, the other line would have a mark on it.) **For i < j**

   p_{X_i}(X_j) = p_{X_i}(b₁)  and  p_{X_j}(X_i) = p_{X_j}(a).  (1)

   For direct X_i along D. The path from a to its front end runs along D up to the end of the run of X_i, and then along X_i. So it shows at most five laps of X_j on D. The path from a to its back end leaves D before the run of X_i ends. Otherwise it would contain marks of X_i in both directions. So it shows at most five laps of X_j, too. So by the tool the path from this end to b₁ shows all laps of X_j from number 10 on, at least 34 − 9 = 25. So b₁ has on X_i the price of X_j, by (8.2). The second equation is the same, read from b₁.

3. *Turning.* We turn the point b₁ step by step toward a, about the lines of this list. Let t be the point reached so far, at first b₁. Let X be the first line of the list that is still wrong for t. Turn t once about X toward a, to t′, and turn all later lines of the list along with it. X and the earlier lines stay where they are. We claim that (1) stays true for the new list and for t′ in place of t, that the gap of X is now between h − 8 and h and has the other sign, and that the gaps of all other lines of the list do not change.
   * *The gap of X* was between h + 1 and h + 9, and a turn changes it by n. So now it is between n − (h + 9) = h − 8 ≥ 38 and n − (h + 1) = h, on the other side of a.
   * *A later line Y, now Y′.* p_X(Y) and p_X(t) have changed by the same amount, so p_X(Y′) = p_X(t′). This is at least 38 away from p_X(a). So by (8.4) p_{Y′}(a) = p_{Y′}(X). Before the turn p_Y(a) = p_Y(X). X is mapped to itself by the turn. So the price of a on Y′, compared with the one of X, is the same as before, and the one of t′ is, too. So the gap is the old one.
   * *An earlier line T.* p_X(T) = p_X(a) is at least 38 away from p_X(t) and from p_X(t′). So by (8.4) p_T(t′) = p_T(X) = p_T(t).
   * *An earlier line T and a later line Y′.* Seen from X they have the prices of a and of t′, at least 38 apart. So by (8.4) p_T(Y′) = p_T(X) = p_T(t′) and p_{Y′}(T) = p_{Y′}(X) = p_{Y′}(a). Two later lines are moved together. (A left multiplication maps lines, chains, gates and deciding ends to lines, chains, gates and deciding ends. So differences of prices do not change if the observer and both points are moved.)

4. *No other line becomes wrong.* Let Y ≠ X be wrong for t′. On X the points a and t′ are at least 38 apart. So one of them is at least 19 away from Y. On Y this one is at most 9 away from X, by (8.4). So the other one, e, is at least (h + 1) − 9 ≥ 38 away from X on Y, and p_X(Y) = p_X(e), by (8.4).
   * If e = a, then p_X(Y) = p_X(a) is at least 38 away from p_X(t) and p_X(t′). So p_Y(t) = p_Y(X) = p_Y(t′), and Y was wrong for t.
   * If e = t′, turn Y back with t′. The result Y₀ has on X the price of t. So p_{Y₀}(a) = p_{Y₀}(X), and as above the gap of Y₀ for t is the one of Y for t′. So Y₀ was wrong for t.

   All lines that are wrong for t are in the list, X is the first of them, and by (1) the others have on X the price of t, not the one of a. So the first case does not occur, and in the second case Y₀ is a later line and Y is a turned later line. So the wrong lines for t′ are exactly the turned later lines, since their gaps have not changed.

5. *At the end.* After k turns no line is wrong. So the point reached is short for a, and it is b₀. Let γ be the product of the k turns. Then γ b₁ = b₀. Suppose that k ≥ 1. X₁ has not been moved, and the last line of the list is now γX_k. On both the gap between a and b₀ has the other sign than the one between a and b₁, or between γa and γb₁ = b₀. Each line of the final list has a gap of at least 38. So by (8.3) it has at least 38 − 9 − 4 = 25 laps on a → b₀, in the direction that belongs to the sign. If k ≥ 2, the run of X₁ lies in front of the one of γX_k. Otherwise, as in 2, the path from an end of X₁ to a would contain at least 25 − 9 = 16 laps of γX_k, and they would lie on the path to an end of γX_k as well. So a and this end would leave X₁ at the same letter, and their prices on X₁ would be at most 9 apart. But by (1) the price of γX_k is the one of b₀, and this is at least 38 away from the one of a.
   * The first six laps of the run of X₁ do not lie on a → b₀ in front of m. Otherwise they would lie on D. But D contains a run of X₁ in the other direction, and no path contains marks of one line in both directions.
   * The last six laps of the run of γX_k do not lie on a → b₀ behind m. Otherwise they would lie on the path γa → b₀, which is D moved by γ. But this path contains a run of γX_k in the other direction.
   * The first six laps of the first run end before the last six laps of the last run begin. For one run this is clear, since 25 ≥ 12. For two runs the last one begins and ends behind the first one. If its last six laps began before the first six laps of the first run end, all its other laps, at least 19, would lie on X₁.

   So m cannot lie anywhere. So k = 0, no line is wrong for b₁, and b₁ = b₀. ∎

(Lean: `Frame/Covered.lean`, `Covered`, `Covered.separated`, `initial_covered`, `Cover/Straighten.lean`, `Cover/TwoMarks.lean`, `Cover/Cover93.lean`, `covered_word`, `cover93`. The proof uses only facts about G, and not the rule (C) for G. (O) has a proof of its own there, `Frame/ClosedSplice.lean`, `closed_exposure`, and `Frame/AllLaps.lean`, `initial`, `of_grades`.)

## 4. What the deciding end sees

Let X be a left line, c the end of its turn, and o its deciding end. Instead of the end of the turn, c may be any other point with the same price on X. Sections 4 to 6 use only this price, unless we say that c is the end of the very turn. For Z, read from the right, it is in the same way the price of the start of its turn. "o lies on the side of a" means that the run of X on a → b leads away from o.

**(4.1)** *The order.* By section 2 the prices on X lie in the order a, b, c, in one of the two directions, and neighbors are different. Which direction it is, we see from the run of X on a → b. It has at least 15 laps. If o lies on the side of a, then D_X(b) ≥ D_X(a) + 14 by (8.3) (d). A price is at least the departure and at most 9 larger. So p_X(a) < p_X(b), and then p_X(b) < p_X(c). If o lies on the side of b, all this is reversed: D_X(a) ≥ D_X(b) + 14, p_X(a) > p_X(b), and **p_X(c) < p_X(b).** In the second case suppose that b and c leave X at the same place. Then D_X(b) = D_X(c) ≤ p_X(c) < p_X(b). So the price of b is not its departure, and *the chain of b is not empty.* (Lean: `Short/EarlyD.lean`, `raised`.)

**(4.2)** *What a and o both see.* Let a → c contain a mark of a → b that lies behind X. Then a → b and a → c leave X at the same place. The prices of a and c on X are at least h + 1 apart, so their departures are at least h − 8 apart, and X has at least h − 12 ≥ 34 laps on a → c by (8.3). a → b and a → c agree up to the mark behind X, so they have the run of X on a → b in common, with a mark of X. All marks of X on a → c have the same direction and belong to one stretch of X, see section 1. Since a → b and a → c leave X at the same place, these laps lie on a → b as well. If o lies on the side of b, then D_X(a) ≥ D_X(b) + 33 by (8.3) (d). So o → a stays on X longer than o → b.

1. Let Q be a run on a → b that lies behind X, or of which X contains at most five laps, at its beginning. Let a → o show q ≤ 5 of its laps, and let it have at least q + 6. By the tool o → b contains lap q + 5 (lap 6, if q = 0) and everything behind. **b leaves X before this lap ends.** This is clear if o lies on the side of a, since a → b leaves X before lap 6 of Q ends. Let o lie on the side of b, and suppose that o → b is still on X when this lap ends. o → a stays on X longer. So it contains this lap, too, in the same direction as a → b. That contradicts (O).
2. Let t be b or c, and let J be the first line of its chain. Then *a → t and o → t have the laps of J from number 10 on in common, and everything behind.* If o lies on the side of b, the common part of o → a and o → t lies on X. So it shows at most five laps of J, and the tool applies. If o lies on the side of a, both paths contain the last six laps of X on a → b. J contains at most five of them, so it begins behind the beginning of the first one, and all its numbered laps lie on a → t. In both cases at least 15 − 9 = 6 laps of J are common, a mark.
3. *For every later line of the chain the numbered laps are the laps on a → t.* Such a line goes on beyond the place where t leaves J, and it contains at most five laps of J. So it does not contain all six laps from 10 to 15, and it is reached behind the beginning of lap 10 of J. The common part begins with lap 10 at the latest. So both paths reach this line at the same place, inside the common part, and number the same laps.
4. So **only the first line J of the chain can be counted differently from its laps on a → t, and only if o lies on the side of b.** Then J has at most 9 numbered laps more than it has laps on a → t, since the laps from number 10 on are common. (It may also have fewer.) And in this case the run of J on a → t does not begin inside the common part of the two paths. Otherwise both paths would reach J at the same place.

In 2 and 3, for t = c, the paths a → c and o → c must contain the same six laps, of X or of J. This is so in all cases below. For t = b the point c is not needed. It is enough that X has 15 laps on a → b. If o lies on the side of b, then D_X(a) ≥ D_X(b) + 14 by (8.3) (d), so o → a stays on X longer than o → b. If o lies on the side of a, both paths contain the last six laps of X on a → b.

(Lean: `Short/DecidingD.lean`, `depart_one`, `forward`, `reverse`, `successor`, and `Medium/Seen97.lean`.)

## 5. Short runs

In this section the periodic word of W has no run with 15 laps.

**(5.1)** *Lemma.* For every mark M inside W:

(a) a → c does not contain all of M₃.

(b) If a → c shows the first lap of M₃ and c → b does not show its last one, then, seen from o, c follows a directed line L for at least 15 laps, and b does not. Let E = L⁻ be its back end. **E → b contains lap 6 of M₂ and everything behind it. L contains everything on a → c from lap 6 of M₂ up to the place where c leaves L. a → c shows at least 15 laps of L.**

*Proof.* Assume the contrary of (a), or the assumption of (b). In both cases a → c contains everything in front of M₃.

1. *b and c leave X at the same place.* By (4.2), 1, for M₂, o → b contains lap 6 of M₂ and everything behind, and b leaves X before this lap ends. In (b) use (6) for o → b and the third point c at M₃: o → c contains the first lap of M₃ and everything in front. In (a) use (6) for a → c and the third point o at M₂: o → c contains M₃, and o → b does, too. So they agree up to its end.
2. *Every line in the chain of b begins before the strip.* Let R be the first one that does not. The back end of R separates from the path to b on X, or no later than the place where b leaves the line before R. That line ends before W₁ does. In both cases this is before lap 6 of M₂ ends.
   * *R goes on behind the strip.* By (6) at M₃ it contains lap 6 of M₃ and all of M₄. But then R is the line of M₄, and it contains a lap of the line of M₃, which has the same period. That contradicts (8.1).
   * *R ends in the strip.* Then it has at most 14 laps on a → b. So by (4.2), 4, it is the first line, o lies on the side of b, and b follows it for at most 14 + 9 = 23 < 25 laps. R ends before σ + 4|W|: if it does not come to the end of M₃, this is clear. Otherwise it contains lap 6 of M₃ by (6), so it begins in W₃ or before, and it contains no whole copy of W. Suppose that the chain of b went on to a line N. Its laps are counted as they are, at least 15, so it would go on behind the strip. Its back end separates no later than the place where b leaves R, so in front of M₅. So by (6) N would contain lap 6 of M₅ and all of M₆, which is impossible as before. So the chain of b is R alone, b follows R for fewer than 25 laps, and p_X(b) = D_X(b). That contradicts (4.1).
3. *o → b contains all of M₂.* This is clear if o lies on the side of a. Otherwise the chain of b is not empty by (4.1). Its first line J ends before W₁ does, by 2, and by (4.2), 2, o → b contains everything behind its lap 10.
4. By 2 all lines in the chain of b end before W₁ does, and c leaves them where b does. So by (2.1) the chain of b is the beginning of the chain of c. The prices of b and c on X are different. So the chain of c goes on, to a line L, and the 15th lap of L ends behind the place up to which o → b and o → c agree by 1. Its back end E separates on X or no later than the place where the last common line is left. This is in front of M₂: if o lies on the side of b, X contains at most five laps of J, and the others end before W₁ does, too. Use (6) with the third point E at M₂, once for o → b and once for the path from o to the front end of L. This gives the two statements about E and L.
5. In (a) L would contain lap 6 of M₂ and all of M₃. That is impossible as in 2.
6. *15 laps.* By (4.2), 2 and 3, all numbered laps of L lie on a → c: if o lies on the side of b, L is not the first line of the chain of c, and otherwise nothing is counted differently. ∎

(Lean: `Short/ThirdD.lean`, `no_third`, `first_third`, `Short/ForkD.lean`, `Short/LastLapD.lean`, `Short/BackD.lean`.)

**(5.2)** *X and Z are both there, and one point c serves both.* Use (5.1)(a) from both sides, and (6). Then a → c shows the first lap of M₃ and c → b not its last one. And c → b shows the last lap of M₄ and a → c not its first one. So (5.1)(b) holds on both sides, with a line L and its back end E on the left, and with a line L′ and its back end F′ on the right.

* L contains lap 6 of M₂ and lap 1 of M₃. So r(L) > r(M), and M contains no lap of L. The run of L on a → c begins behind the beginning of M₂, since L does not contain all of M₂. *At most five whole laps of this run end at or before the place where c leaves a → b.* Otherwise take six of them in a row. They end before M₃ ends, since a → c does not contain all of M₃. None of them lies inside M₂ or M₃. So the first one ends behind M₂, and the last one begins before M₃. Look at the same part of the strip one copy of W later. It consists of six laps of a line, too. Now the first one ends behind M₃, and the last one begins before M₄. So a → c does not show the first and c → b not the last, against (6). The same holds for L′.
* a → F′ contains the first lap of M₅ and everything in front. So it follows a → b beyond the place where c leaves it, and shows at most five laps of L. So by the tool F′ → c shows at least the last 15 − 9 = 6 laps of L, with everything behind. In the same way E → c shows the last six laps of L′. By (3.1), used in both directions, L = L′. So E = F′.
* But E → b and a → F′ both contain M₃. Crossing over there gives a path from E to E that is not empty. Contradiction. ∎

(Lean: `Short/PairD.lean`, `pair`.)

**(5.3)** *There is no left line.* By (6.9) at most one visible turn comes before Z, and its line is light. a → u leaves a → b at the end of W₁ or before. Lemma (5.1), read from the right, holds for every point c that has on Z the price of the start of the turn about Z.

*No visible turn comes before Z.* Hidden turns change no price on Z. So u has this price, and we may take c = u. But a → u shows no lap of M₃. So by (6) u → b contains all of M₄, against (5.1)(a) from the right.

*One visible turn comes before Z.* Let T be its line, v the start and c the end of this very turn. In front of it, and between it and the turn about Z, there are only hidden turns. They change no price on T and none on Z. So u and v have the same price on T, and c has on Z the price of the start of the turn about Z. And the departures of v and c on T are exactly n apart. Direct T toward c, and let E = T⁻ be its back end. By (6.6), *arms*, u and v lie at least 10 laps outside of a and b on T. So a → E leaves a → b where a → u does, by the second item of (6.6), and E → b shows lap 6 of M₂ and everything behind.

1. T has at most 14 laps on a → b. The prices of a and c on T are at least h + 1 apart, so a → c shows at least h − 12 laps of T.
2. *a → c does not contain all of M₃.* On T the departures of v and c are n apart, those of v and a at most h + 9, those of a and b at most 18. So c leaves T at least n − (h + 9) − 18 ≥ 20 laps behind b. So b → c shows six laps of T outside of a → b, and E → c contains them, too. Up to the end of these six laps E → c lies on T. E → b does not contain them, otherwise crossing over would give a path from b to b that is not empty. So *everything that E → c and E → b have in common from E on lies on T.* Suppose that a → c contains all of M₃. a → E does not show the first lap of M₂. So by (6) on a → c at M₂, E → c contains lap 6 of M₂ and all of M₃, like E → b. So both would agree up to the end of M₃. So T would contain a lap of M₂ and all of M₃. That is impossible.
3. So by (6) the assumptions of (5.1)(b) from the right hold, with a line L and its back end F′. a → F′ contains the first lap of M₅ and everything in front, and b → c shows at least 15 laps of L. As in (5.2), read from b, at most five of them end at or before the place where c leaves b → a.
4. a → F′ shows at most the 14 laps of T on a → b. So F′ → c shows at least the last (h − 12) − 14 − 4 ≥ 16 laps of T, by the tool. So T = L or h(T) < h(L), by (3.1). b → E follows b → a beyond the place where c leaves, so it shows at most five laps of L, and E → c shows the last six. So T = L or h(L) < h(T). So T = L and E = F′, and there is the same contradiction as in (5.2). ∎

(Lean: `Short/TurnD.lean`, `absent`, `turned`. There step 2 is proved by looking along T to its front end.)

**(5.4)** *A light line T between X and Z.* Here W may be any lap whose periodic word has no run with 25 laps. Let T be turned between X and Z, from c to c′. If the turn leaves the price on X or on Z unchanged, one of the two points serves both X and Z. In this section (5.2) applies, in section 6 (6.2), (6.3) and (6.10). Otherwise D_T(c) is at most 28 away from D_T(X), and D_T(c′) at most 28 from D_T(Z), by (8.7). And D_T(X) and D_T(Z) lie at most 9 outside of the interval between D_T(a) and D_T(b), by (8.4) (c). This interval has at most 14 + 4 laps, by (8.3) (c). So n ≤ 2 · 28 + 18 + 18 = 92 < 93. Contradiction. ∎ (Lean: `Step/Fork.lean`, `between_one`, `Fork.short`.)

So (6) holds at the next stage if W has no run with 15 laps. (Lean: `Short/ShortWork93.lean`, `fork93`, `short93`.)

## 6. Medium runs, and rule (3)

In (6.1) to (6.5) and in (6.10) the longest run on the periodic word of W has 15 to 24 laps. Let B be a run of **largest period** among those with at least 15 laps, and among these one with the most laps. (By the remark on the length of a run at the end of (6.5) these periods are smaller than |W|. So there is a largest one.) Only its copies are used. κ is its number of laps.

**(6.1)** *a → c does not contain lap 11 of the first copy of B that begins behind σ + 2|W|.* Mirror image: c → b does not contain the last 11 laps of the last copy that ends before σ + 4|W|.

*Proof.* Let B₁, B₂, B₃ be consecutive copies, B₃ the one in the claim. B₁ begins behind σ. X begins before the strip, so it contains at most five laps of B₁, and none of B₂. Suppose that a → c contains lap 11 of B₃. Then (4.2) applies. By (4.2), 1, for B₁, o → b contains B₁ from lap 10 on and everything behind, and b leaves X before this lap ends.

1. Here we look at all runs on a → b with at least 15 laps, from B₁ on, in the order on a → b. They may also lie behind the strip. *Let K, K′ be two neighboring ones of these runs, and let K′ be in the chain of b. Then the line R before K′ in the chain is K.*
   * *K = B₁.* K′ is B₂ or lies in front of B₂, so it lies in the strip. So r(K′) ≤ r(B), and K′ contains no lap of B₁. So by (6) at the last six laps of B₁ the path from o to the back end of K′ contains lap κ − 5 ≥ 10 and everything in front.
   * *K later.* K begins behind the beginning of lap κ − 5 ≥ 10 of B₁. So o → b contains all of K, and the path from o to the front end of K′ does, too. K′ contains at most five laps of K, at the end of K, by (8.1). So by the tool, read backwards on this path with the back end of K′ as the third point, the path from o to the back end of K′ shows at least the first 15 − 9 = 6 laps of K.
   * So K′ does not separate on X. The path from o to the front end of K′ leaves the path to R⁺ behind lap κ − 5 of K if K = B₁, and behind lap 6 of K otherwise, and before lap 6 of K′ ends. Now look at the run of R on a → b. If it begins with K or before, R contains the first six laps of K, so R = K.
   * Let R begin behind the beginning of K, R ≠ K. At least six laps of R lie on a → b by (4.2), 2 and 3. So R ends behind K, otherwise they would lie on K. So R begins behind the beginning of the last six laps of K, otherwise it would contain them. These six laps lie on the common part of a → b and o → b, also for K = B₁, since κ − 5 ≥ 10. So the laps of R are counted as they are, at least 15. R begins in front of K′, otherwise they would lie on K′. So it is a run with at least 15 laps between K and K′, and there is none.

   So if a run is in the chain of b, all runs of this row in front of it are in the chain as well, back to B₁.
2. *B₃ is not in the chain of b.* Otherwise all runs with at least 15 laps from B₁ to B₃ are in it, one directly after the other, by 1. All of them lie in the strip, so their periods are at most r(B). Let C₁ = B₁, …, C_{s+1} = B₂, …, C_{2s+1} = B₃ be those of largest period, and let N_j be the line directly behind C_j in the chain, 1 ≤ j ≤ 2s. N_j carries a run with at least 15 laps, so r(N_j) ≤ r(C_j), and N_j contains no lap of C_j by (8.1). Let p be the point of the path a → b at σ, and let τ be the left multiplication with p W p⁻¹. On the periodic continuation of the strip it moves each place forward by one copy of W. So τC_j = C_{j+s} and τN_j = N_{j+s} for j ≤ s. We say that a number g *separates* N_j on C_j if exactly one of the two ends of N_j follows C_j for g laps, seen from o.
   * *The gate at C_j separates N_j on C_j.* b follows N_j beyond the place where b leaves C_j. So b and the front end N_j⁺ leave C_j at the same place. By the fourth condition for the next line in section 2 the back end N_j⁻ is on the other side of the gate.
   * *At most one of the numbers 15, 20, 25 separates N_j on C_j.* Suppose that g and g′ do, g′ ≥ g + 5. An end that follows C_j for g′ laps follows it for g laps, too. So one end of N_j follows C_j for g′ laps, and the other one not even for g laps. The path from o to the first one contains the laps g to g + 5 of C_j. Use (6) at these six laps, with the other end as the third point. It does not show lap g. So the path between the two ends contains lap g + 5, and this path is N_j. But N_j contains no lap of C_j.
   * *Moving by one copy.* *For j ≤ s the ends of N_{j+s} leave C_{j+s} at the places τp, where p are the places at which the ends of N_j leave C_j.* Let E be an end of N_{j+s}. The path o → E shows where E leaves C_{j+s}. The path τo → E is the image under τ of the path from o to the corresponding end of N_j. We show that the two paths have a mark of C_{j+s} in common. Then by crossing over they agree behind it, and both leave C_{j+s} at the same place.
     Let C_j and C_{j+s} have κ_j ≥ 15 laps on a → b, and number them there. o → b contains the whole run C_{j+s}, since j + s ≥ 2. So the path from o to the front end of N_{j+s} contains it, too. By (6) at its last six laps the path from o to the back end contains its laps 1 to κ_j − 5. For j ≥ 2 the same is true for C_j and N_j, and the laps are counted from the first one of the run C_j, by (4.2), 3. We put e = 0. For j = 1 let e be the number of laps at the beginning of the run B₁ that o → b misses, because it reaches the line of B₁ only inside the run. If it reaches the line in front of the run or where the run begins, then e = 0. If e > 0, the numbered laps of B₁ are the laps e + 1 to κ₁, and there are at least 15 of them, since B₁ is in the chain. So as before the paths from o to both ends of N₁ contain the laps e + 1 to κ₁ − 5. So in all cases at least the laps e + 1 to κ_j − 5 are common, and these are at least 10.

   Now compare the gates. The gates at C₁, C₂, … are consecutive letters of the sequence of gates, since no line between them has a larger period. For j ≥ 2 the numbered laps of C_j and C_{j+s} are the laps on a → b, by (4.2), 3. So they are numbered from corresponding places. So by the third item the gate at C_j separates N_{j+s} on C_{j+s}, too. By the second item it is equal to the gate at C_{j+s}. If B₁ is numbered from its first lap on a → b as well, this holds for all j from 1 to s, and the sequence contains a square. That is impossible. So B₁ is numbered from another place. By (4.2), 3, it is the first line of the chain, and the gates at C₁, C₂, … are g₀, g₁, …. If s ≥ 2, then g_i = g_{i+s} for 1 ≤ i ≤ s − 1, which is impossible by section 2. So s = 1. The gate at B₁ is 25. So b and N₁⁺ follow B₁ for fewer than 25 laps, and N₁⁻ for at least 25. So N₁⁻ leaves B₁ behind the place where N₁⁺ leaves it. The gate at B₂ is 15, and b and N₂⁺ follow B₂ for at least 15 laps. So N₂⁻ does so for fewer than 15, and leaves B₂ in front of the place where N₂⁺ leaves it. That contradicts the third item.
3. *Equal prices.* a → b and a → c contain B₂. So by crossing over o → b and o → c agree through lap 11 of B₃, and b and c leave X at the same place. By 2, and by the last sentence of 1, no run from B₃ on is in the chain of b. So b leaves all lines of this chain before lap 1 of B₃ ends: those from before the strip end before W₁ does, those in the strip with at least 15 laps on a → b have at most the period of B, and another one can only be a first line that is counted differently, see (4.2), 4. Its run on a → b begins with lap 10 of B₁ or before, since o → b and a → b agree from there on. If it went on beyond B₁, it would contain the last six laps of B₁. So it ends with B₁ at the latest. So c leaves all these lines where b does. Suppose that the prices of b and c differ. By (2.1) the chain of c goes on behind the one of b, to a line N, and lap 15 of N ends behind lap 11 of B₃. The back end of N leaves the path to c in front of the end of lap 1 of B₃. So by (6) N contains the laps 6 to 11 of B₃, and N = B₃. But b follows B₃ through all its laps, at least 15, and leaves the last common line where c does. So B₃ would be in the chain of b, against 2. ∎

*What was used.* The steps 1 and 2, and the statement in 3 about the places where b leaves the lines of its chain, do not use c. And step 3 holds for B₂ in place of B₃, too: *if B₂ is not in the chain of b, and a → c contains all of B₂, then X gives the same price to b and c.* For o → b contains B₁ from lap 10 on, and everything behind it. a → c contains the last six laps of B₁, and B₂. So by crossing over o → c contains them, too, and o → b and o → c agree up to the end of B₂.

(Lean: `Medium/Side97.lean`, `one_side_left`, `Medium/Row97.lean`. For step 2 see `Gates/CountD.lean`, `Step.sep`, `Sep.far`, `Sep.unique`, then `Gates/MoveD.lean`, `twin`, and `Gates/FiveD.lean`, `Chain.rounds`. If B₁ is numbered from another place, it is `Gates/HiddenD.lean`, `Chain.veiled`, and `Medium/Hide97.lean`, `hidden_case`.)

*Two cases.* Let B₃ be the first copy of B that begins behind σ + 2|W|. So it begins at σ + 3|W| or before. We measure its beginning and its end in letters. Runs that only touch an edge are allowed. For example, for W = x¹⁵y with the line of x the run begins exactly at the edges. Then B₃ begins at σ + 3|W|, and we are in case (6.3).

**(6.2)** *B₃ ends before σ + 3|W|.* Then the next copy B₄ ends before σ + 4|W|, and the one behind it does not, since B₃ ends behind σ + 2|W|. So the two runs in (6.1) are B₃ and B₄. c → b does not contain the last 11 laps of B₄, so it shows nothing of B₃. So by (6) a → c shows at least κ − 5 ≥ 10 laps of B₃. By (6.1) κ = 15, and a → c shows exactly the laps 1 to 10 of B₃. In the same way c → b shows exactly the laps 6 to 15 of B₄.

*The line N.* We use the following also in (6.3) and (6.10). *Let a → c show lap 1 of B₃, but not lap 11.* The paths a → b and a → c agree through B₂. So as in step 3 of (6.1) b and c leave X at the same place, b leaves all lines of its chain before lap 1 of B₃ ends, and c leaves them where b does. b and c have different prices on X. So by (2.1) the chain of c goes on behind the one of b, to a line **N**. Let **E** = N⁻ be its back end. c follows N for at least 15 counted laps, and lap 15 ends behind the place where b and c separate.
* *a → E does not show lap 1 of B₃.* By (2.1) o → E leaves the path to c no later than c leaves the line before N, or on X, if N is the first line. In both cases this is before lap 1 of B₃ ends. So o → E does not show this lap. If a → E did, it would contain the last six laps of B₂, like o → c. By crossing over o → E would contain lap 1 of B₃, too.
* *N is not the first line of the chain of c.* Otherwise its ends would separate on X, and o → E would not show lap 1 of B₂. But o → c contains B₂. So by (6) N would contain the laps of B₂ from number 6 on, and N = B₂. But b follows B₂, too. So N would be the first line for b, against the choice of N.
* So by (4.2), 3, *all counted laps of N lie on a → c.*

*When we speak of the laps of N on a → c, we mean this run.* From the right we get in the same way a line **N′** with its back end **F**, if c → b shows the last lap of the run in question, but not the last eleven.

Now back to (6.2). a → c shows the laps 1 to 10 of B₃, and a → E not the first one. So by (6) N contains the laps 6 to 10 of B₃. N is not the line of B₃, since c follows that one for ten laps only. So N contains a lap of B₃, but does not lie on its line, and r(N) > r(B). So its run begins inside the run B₃, and c leaves a → b inside this run. So *no whole lap of N ends at or before the place where c leaves a → b,* since B₃ contains no whole lap of N. The same holds for N′ and B₄, from the right.

F → b does not show the last lap of B₄. So by (6) a → F shows B₄ up to lap 10, and so all of B₃. It goes beyond the place where c leaves a → b, and shows no lap of N on a → c. So by (6) F → c shows the last six laps of N, and everything behind. In the same way E → c shows the last six laps of N′. By (3.1), used in both directions, N = N′ and E = F. But a → F shows lap 1 of B₃, and a → E does not. Contradiction. ∎

*This proof uses only that B₄ lies behind B₃.* We need this in (6.10).

**(6.3)** *B₃ ends at σ + 3|W| or behind.* It ends before σ + 4|W|, since it contains no whole copy of W. The next copy does not. So both runs in (6.1) are the same copy B₃. We call it B\*. a → c shows exactly α ≤ 10 of its laps, c → b shows exactly β ≤ 10. If κ = 15 and one of the two numbers is 10, we are in the case (6.10). So let κ ≥ 16, or let α and β be at most 9. Then both are positive, since otherwise the other one would be at least κ − 5 by (6). So α + β ≥ κ − 4 ≥ 11 by (6) and (3), and one of them is at least 6. Let N, E and N′, F be as in (6.2), for B\* from both sides. Let i be the number of whole laps of the run of N on a → c that end at or before the place where c leaves a → b.

* *α ≥ 6.* N contains lap 6 of B\*, but not the laps 1 to 6. So it begins inside B\*, and it contains a lap of B\*. So r(N) > r(B), B contains no lap of N, and i = 0.
* *α ≤ 5 and i ≥ 6.* Let N° be the part of the run of N from its first counted lap up to the place where c leaves a → b. It lies on a → b and contains at least six laps of N.
  * *N° contains lap 1 of B\*.* c leaves a → b inside B\*, behind lap 1. If N° began behind the beginning of lap 1 of B\*, its six laps would lie on B\*. So N contains a lap of B\*, and r(N) > r(B).
  * *N° lies in the strip, and we move it one copy back.* N contains at most five laps of B₂. So N° begins behind the beginning of lap κ − 5 ≥ 10 of B₂, and it ends inside B\*. Let N₂ be the line of the moved part. So the moved part begins behind the beginning of lap 10 of B₁, and it contains lap 1 of B₂. It lies on o → b, by (4.2), 1.
  * *B₂ is not in the chain of b.* Let J be the first one of the last six laps of N₂ in the moved part. Since r(N₂) > r(B), the line B₂ contains no lap of N₂. So by (6) on the path from o to the front end of B₂, the path to the back end of B₂ contains J. Suppose that B₂ is in the chain of b, and let R be the line before it. By condition 2 b follows R beyond the end of J. By step 1 of (6.1) R is a run with at least 15 laps on a → b, in the strip, and r(R) ≤ r(B). So R contains no lap of B₂, and its run ends before lap 1 of B₂ does. If the run of R began behind the beginning of J, all its laps would lie on the moved part, and N₂ would contain a mark of R. That contradicts (8.1). Otherwise R contains J, and r(R) ≥ r(N₂) > r(B). Contradiction.
  * So step 3 of (6.1), with B₂ in place of B₃, says that X gives the same price to b and c. Contradiction.
* So *i ≤ 5.* The same holds from the right for N′.

F → b does not show the last lap of B\*. So by (6) a → F shows B\* up to lap κ − 5 and one more letter. By assumption α ≤ κ − 6. So a → F follows a → b beyond the place where c leaves, and shows at most five of the laps of N on a → c. So by the tool F → c shows the last 15 − 9 = 6 laps of N and everything behind. In the same way E → c shows the last six laps of N′. By (3.1), used in both directions, N = N′. So E = F. But a → E does not show the first lap of B\*, and F → b not the last one, against (6). ∎

(Lean: `Medium/Part97.lean`, `Medium/Left97.lean`, `Medium/Cut97.lean`, `medium`. There the cases α ≥ 6 and α ≤ 5 are treated together.)

**(6.4)** *An inside line Y with 15 to 24 laps is turned between X and Z.* Let the turn lead from c to c′. As in (5.4) we may assume that it changes the price on both X and Z. By (8.7) D_Y(c) is at most 28 away from D_Y(X), and D_Y(c′) at most 28 from D_Y(Z). By (8.3) (c) D_Y(a) and D_Y(b) are at most 24 + 4 apart. We show that **D_Y(X) is at most 4 away from D_Y(a), and D_Y(Z) at most 4 from D_Y(b).** Then n ≤ 28 + 4 + 28 + 4 + 28 = 92 < 93, a contradiction.

Direct Y from a to b. Its run lies in the strip, so r(Y) ≤ r(B) by the choice of B. We look from Y⁺.

1. *a → Y⁺ shows the laps 1 to 10 of B₂, the copy in front of B₃.* By the first two items of (6.6) c′ → b joins a → b where Y⁺ → b does. Only hidden turns lie between c′ and the turn about Z, so by the third item of (6.6) c′ has on Z the price of the start of this turn. So by (6.1) from the right Y⁺ → b does not contain all of the last copy B′ that ends before σ + 4|W|. So it does not show the last lap of the copy in front of B′, and by (6) a → Y⁺ shows at least the first κ − 5 ≥ 10 laps of this copy. It is B₂ or a later one.
2. *If Y is not the line of B₂:* the run of X ends before W₁ does, so it contains no lap of B₂, and a → o shows none. By (6) o → Y⁺ shows B₂ from lap 6 on, with everything behind, like a → Y⁺. Y contains no lap of B₂, by (8.1). So the last part of a → Y⁺, the one on Y, begins behind the beginning of lap 10.
3. *If Y is the line of B₂:* a → Y⁺ contains all of B₁, and X at most five laps of it. So by the tool o → Y⁺ shows B₁ from lap 10 on, with everything behind, like a → Y⁺. Y contains no lap of B₁. So the last part of a → Y⁺ begins behind the beginning of the last lap of B₁.

In both cases it begins inside the part that the two paths have in common. So both reach Y at the same place. In other words, seen from Y⁺ the points a and o leave Y at the same letter. So by (8.3) (b) D_Y(a) and D_Y(X) are at most 4 apart. This is the place where (O) is needed for the number 93: (6) and (3) alone would give 9 in place of 4. In the same way, from the right and seen from Y⁻, D_Y(Z) is at most 4 away from D_Y(b). ∎ (Lean: `Medium/Between97.lean`, `sight_a`, `Medium/Width93.lean`, `up_diff4`, and `Medium/TwoArms93.lean`, `between`.)

**(6.5)** *There is no left line.* Let C′ be the last copy of B that ends before σ + 4|W|, and C the copy in front of it. Let c be any point that has on Z the price of the start of the turn about Z. By (6.1) from the right c → b does not contain the last 11 laps of C′. So it shows nothing of C, and a → c shows at least κ − 5 ≥ 10 laps of C. The whole laps of C fill at most |W| letters, as we show below. Less than one lap is left behind the last whole lap, and C ends at σ + 2|W| or behind. So its first whole lap ends behind σ + |W|, and a → u shows no lap of C. So u does not have this price on Z. Hidden turns change no price on Z. So by (6.9) exactly one visible turn comes before Z, about a line T with at most 24 laps. Now let c be the end of this very turn. Between it and the turn about Z there are only hidden turns, so c has this price on Z. In front of it there are only hidden turns, too, so u has on T the price of the start of the turn. By (6.6), *arms*, u and c lie at least 10 laps outside of a and b on T, on opposite sides. Direct T toward c. Then by the second item of (6.6) a → u leaves a → b together with a → T⁻, and a → c together with a → T⁺.

a → T⁺ shows at least the first ten laps of C, and a → T⁻ not the first one. So by (6) T contains lap 6 of C and everything that follows on a → T⁺.

* *T is not the line of C.* Then T contains at most five laps of C. So a → T⁺ shows lap 10 of C, but not lap 11. T contains a lap of C, so C contains no lap of T. *D_T(a) and D_T(b) are at most 9 apart.* Otherwise they lie in the same order as the prices, and T is directed toward c, so beyond b. So by (8.3) (c) a → b contains a mark of T in the direction of T⁺. a → T⁺ agrees with a → b up to the end of this mark, and runs along T from there on. So the mark ends before a → T⁺ leaves a → b, and so before lap 11 of C ends. C contains no lap of T. So the mark begins in front of C, and T contains the laps 1 to 10 of C. Contradiction. Z begins behind σ + 5|W|, so it contains no lap of C′ and none of the next copy, and b → o_Z shows none of their laps. T⁻ → b contains all of C′. a → T⁺ does not show the first lap of C′. So by (6) T⁺ → b contains C′ from lap 6 on, and so the whole next copy. So by (6) the paths from T⁻ to b and to o_Z agree through ten laps of C′, and those from T⁺ through ten laps of the next copy. T contains no six laps of them. So D_T(Z) = D_T(b), whichever end of T is the deciding one. On the other hand the prices of a and c on T are at least h + 1 apart, so their departures at least h − 8 ≥ 38. By (8.7) D_T(Z) is at most 28 away from D_T(c). So D_T(a) and D_T(Z) = D_T(b) are at least 10 apart. Contradiction.
* *T is the line of C.* Then T contains no lap of C′, and a → c, which leaves a → b with a → T⁺, does not show the first lap of C′. So by (6) c → b shows C′ from lap 6 on. These are κ − 5 ≥ 10 laps, and by (6.1) not 11. So κ = 15, and c → b shows exactly the laps 6 to 15 of C′. As in (6.2), from the right, there is a line N′ with r(N′) > r(B), which c follows for at least 15 laps, with no whole lap on a → b behind the place where c → b joins, and its back end F. a → F shows the laps 1 to 10 of C′, so all of C, and it leaves T at the end of the run C. So it shows 15 laps of T. a → c shows at least h − 12 ≥ 34 of them, by (A) below. So by the tool F → c shows at least the last 34 − 15 − 4 = 15 laps of T. T⁻ → b shows C from lap 6 on, so all of C′, and no lap of N′ on b → c. So T⁻ → c shows the last six laps of N′. By (3.1), in both directions, T = N′. But r(T) = r(B) < r(N′). Contradiction. ∎

(A) The prices of a and c on T are at least h + 1 apart, since c is the end of the turn about T. So the departures are at least h − 8 apart, and a → c shows at least h − 12 laps of T, by (8.3).

*The length of a run.* Let the periodic word … W W W … contain Uᵏ with a current lap U and k ≥ 2, and let r = |U| and v = |W|. Then kr ≤ v. Suppose that kr > v, and compare this Uᵏ with the same one moved by v letters. If r does not divide v, write v = dr + t with 0 < t < r. Then lap d + 1 of Uᵏ and the first lap of the moved one overlap in r − t letters. So the last r − t letters of U are its first r − t letters, and U has a border. If r divides v, then the first v letters of Uᵏ are a power of U, and they are a cyclic rotation of W. But no rotation of W is a proper power, and for r = v the laps U and W would be in the same class, although they have different ranks. (Lean: `Medium/Help97.lean`, `fitsTurn97`.)

(Lean: `Medium/Ends97.lean`, `Medium/Work97.lean`, `no_left`, and `Medium/SingleArm93.lean`, `no_left_turn`. There the last step is a little different.)

So (6) holds at the next stage if the longest run of W has 15 to 24 laps, up to the case (6.10) at the end of this section. (Lean: `Medium/MediumWork93.lean`, `medium_work`. There this case is an assumption, `Edge93` in `Medium/Cut97.lean`.)

### Rule (3) for W without a long run

Now let (3) fail for the later lap W at the next stage: a → b contains at least five copies of W in a row, a → u contains the first one and z → b the last one, and three copies in a row are touched by neither path. The *stretch* is the part of a → b on the periodic word of W.

**(6.6)** *Facts about turns.* All turns are turns of the row that belongs to a and b, so they satisfy (T) in (8.5). A turn about V leads from c to c′. In prices on V the order is c, a, b, c′, and c is at least h + 1 away from b, c′ from a. Two points that leave V at the same letter, seen from one of its ends, have prices at most 9 apart, by (8.3) (b).

* *Arms.* If κ(V) ≤ 24, every point with the price of c leaves V at least (h + 1) − 9 − 28 ≥ 10 laps outside of a and b. For a light line it is at least (h + 1) − 9 − 18 ≥ 20. The same holds for c′. (Lean: `Step/Fork.lean`, `Turn.arms_of`.)
* *Leaving together with the end.* *Let the departure of a point t on a line V lie at least 10 laps beyond the departures of both a and b, in the direction of the end V⁺. Then a → t and a → V⁺ leave a → b at exactly the same place, and b → t and b → V⁺ leave b → a at the same place.*
  *Proof.* First let V⁺ be the end that is not the deciding one, and let m be the larger one of D_V(a) and D_V(b). Then D_V(t) ≥ m + 10. By (8.3) (c) both a → t and b → t contain the six laps of V between the lap boundaries m + 3 and m + 9, in the direction of V⁺. If V⁺ is the deciding end, let m = D_V(t). Then D_V(a) and D_V(b) are at least m + 10, and both paths contain the six laps between m + 9 and m + 3. So in both cases a → t and b → t contain the same mark of V. By crossing over a → t and a → V⁺ agree up to the end of this mark. But a → b does not contain the mark. Otherwise b → t up to the mark, followed by the rest of a → b, would be a path from b to b that is not empty. So a → t and a → V⁺ leave a → b before the mark ends, where they still agree. The same argument works from b. ∎ (Lean: `Frame/Error10.lean`, `block3`, `Exposed3.shared`, and `Frame/FixedExit.lean`, `base_avoids`.)
* *Hidden turns* change no price on a visible line. A row of hidden turns from u to z has u = z, or a line V, the *pivot*, on which u and z lie at least 10 laps outside of a and b, on opposite sides. This is (8.5) and (8.7) (a). (Lean: `Frame/Views.lean`, `Pinned.still`, and `Step/Pivot.lean`, `Steps.compress`, `Row.cases`.)
* *A visible turn about a light line* (κ ≤ 14) changes the price on another visible line by at most 18. This is (8.7) (b). (Lean: `Step/NoLeft.lean`, `Turn.drift_of`.)
* *Conflict.* No point lies 10 laps outside of a and b on two visible lines, by (8.6) (d). So *two visible turns that follow each other are never both about lines with κ ≤ 24.* The two lines are different by (T). Hidden turns between them do not change the prices on them. So the end of the first turn has on the second line the price of the start of the second turn, and by *arms* it would lie outside on both lines. (Lean: `Frame/Error10.lean`, `conflict3`, and `Step/Fork.lean`, `two_short`.)

**(6.7)** *Only lines from inside.* (This does not use that there is no long run.) Call a visible turned line V with κ(V) ≥ 15 *left* if its run on a → b begins before the stretch. **There is no left line,** and in the same way no right one.

*Proof.* Let V be the first left line in the row and c the start of its turn. Its run ends before the first copy of W does. c is at least h + 1 away from b in price, on the side of a, since the order on V is c, a, b. By (8.3) this is also the side of a in departures, as κ(V) ≥ 15.

* *No visible line with κ ≥ 15 is turned before V.* a → u contains the first copy of W, so u leaves V where b does, and their prices are at most 9 apart. All visible turns before V are about light lines, so there is at most one. So the prices of c and b are at most 9 + 18 = 27 < h + 1 apart. Contradiction.
* *Let V′ be the last such line before V,* and c″ the end of its turn. V′ is not left. Between V′ and V there is at most one visible turn, about a light line. So c″ is at least h + 1 − 18 away from b on V in price, still on the side of a, and h − 26 ≥ 20 in departure. So b → c″ shows at least 16 laps of V, in the direction in which b → a runs along V. Direct V as it runs on a → b. Then a → b and c″ → b both run along V toward V⁺. Cross from V⁻ over to each of them at a mark of its run. Both times the result is the path V⁻ → b. So a → b and c″ → b leave V at the same place and agree from there on. On a → b there are at least 15 laps of V in front of this place, and on c″ → b at least 16, with the same lap boundaries. So b → a and b → c″ agree at least as far as through the last 15 laps of V on a → b. Look at the last six of them. The run of V′ begins behind the beginning of the run of V, since V is left and V′ is not. It ends behind the end of the run of V, otherwise its 15 laps would lie on V. So it begins behind the beginning of these six laps, otherwise it would contain them. So b → c″ leaves V′ where b → a does, and the prices of c″ and a on V′ are at most 9 apart. But they are at least h + 1 apart. Contradiction. ∎

(Lean: `Step/Inside.lean`, `only_inside`.)

**(6.8)** *If the periodic word of W has no run with 25 laps, rule (3) holds for W at the next stage.*

*Proof.* By (6.7) each visible turned line with κ ≥ 15 has its run inside the stretch. So all visible turned lines have κ ≤ 24, and by (6.6) at most one visible turn occurs.

* If there is none, u = z, or there is a pivot V. If there is one, about V, the hidden turns do not change the price on V. So by (6.6), *arms*, u and z lie outside on V, too.
* *u = z.* By (8.1) each copy of W contains a mark of a current line. The one in the middle copy is touched by neither path, against (6).
* *Otherwise* u and z lie at least 10 laps outside of a and b on V, on opposite sides. Direct V so that u lies toward V⁻ and z toward V⁺. So a → u shows six laps of V that a → b does not show, and by the second item of (6.6) it leaves a → b together with a → V⁻. In the same way b → z leaves b → a together with b → V⁺. Let μ₁, μ₂, μ₃ be the copies of a mark M in the three missed copies of W. a → V⁻ does not show the first lap of μ₁. So by (6) V⁻ → b contains the last lap of μ₁ and everything behind. V⁺ → b does not show the last lap of μ₃. So by (6) on this path V⁻ → V⁺ contains the first lap of μ₃ and everything in front, back to the last lap of μ₁. So V contains the whole middle copy of W. That contradicts (8.1). ∎

(Lean: `Step/LightLoss.lean`, `light_loss`, and `Step/Pieces.lean`, `three_light`.)

### The cases of rule (6)

**(6.9)** Here the assumption is again that (6) fails for W, as in section 1, and that the periodic word of W has no run with 25 laps. Left, right and inside lines are defined in section 2. No run contains a whole copy of W, so no line is left and right.

* *In the row the left lines come first, then the inside lines, then the right lines.* Otherwise a left line V comes directly after a line V′ that is not left, among the visible lines with κ ≥ 15. Then the second item in the proof of (6.7) gives a contradiction. It does not use that u and z keep a copy of W. From the right it is the same.
* So all visible turns between X and Z are about lines with κ ≤ 24, and by (6.6) there is at most one: none, a light line (5.4), or a line with 15 to 24 laps (6.4). If there is no left line, this holds for all visible turns before Z, see (5.3) and (6.5). The same holds if there is no right line.
* *There is neither a left nor a right line.* Then all visible turned lines have κ ≤ 24. The common beginning of a → u and a → b ends at σ + |W| or before, and the common end of z → b and a → b begins at σ + 5|W| or behind. So W₂, W₃, W₄ are touched by neither path, and the proof of (6.8) gives a contradiction word for word. ∎

(Lean: `Step/Fork.lean`, `fork`, and `Step/Strip.lean`, `Fails.picture`, `Fails.ne`, `Fails.not_across`.)

### The case of fifteen laps

**(6.10)** *Let κ = 15, let one point c serve X and Z, and let B₃ = B\* be as in (6.3). Then neither a → c nor c → b shows exactly ten laps of B\*.*

Suppose that a → c shows exactly the laps 1 to 10. The other case is the mirror image. Then c → b shows at most five laps of B\*, by (O). Otherwise lap 10 would lie on a → c and on c → b. It is possible that c → b shows none.

*Names.* In (6.10) P, C and Q are the lines of B₂, B₃ and B₄, directed from a to b. They are three different lines. For the 15 laps of B are not longer than W, so at most one of them goes across the boundary between two copies of W. So at least seven of them in a row lie inside one copy. They contain a mark, and the corresponding occurrences of this mark in different copies of W lie on different lines, by section 1. They have the same period r = r(B). So no two of them have a whole lap in common, by (8.1). P₁, …, P₁₅ are the laps of the run B₂, and we number the laps of the whole line P in the same way: …, P₋₁, P₀, P₁, …, P₁₅, P₁₆, …. The laps Cᵢ and Qᵢ are defined in the same way from B₃ and B₄. The multiplication τ from (6.1) moves everything by one copy of W, so τPᵢ = Cᵢ and τCᵢ = Qᵢ. a → b contains P₁₅, but not P₁₆, and Q₁, but not Q₀. We number from a to b in every case. So b → t may contain the laps Q₁₅, Q₁₄, … in this order, each of them backwards.

*Starting on the line.* If a → t contains six of the laps C₁, …, C₁₅ in a row, then C⁻ → t runs along C up to the place where a → t leaves it, and from there on it is a → t. This is crossing over. It holds for the other lines, and from the right, as well.

**1. The copies.** *Every run with at least 15 laps and the period r is a copy of B.*

By the choice of B it has exactly 15 laps. Suppose that it is not a copy of B. (6.1), (6.2) and the first sentences of (6.3) hold for this run in place of B, too. So there is a copy B̃ of it of which a → c shows at most ten laps and c → b at most ten. The lines of B\* and B̃ contain no whole lap of each other. So one of the two runs comes first.
* *B̃ comes before B\*.* Then it ends before C₁ does, and a → c shows all its laps. Contradiction.
* *B̃ comes behind B\*.* Then its first lap ends behind C₁₅, and a → c does not show it. So by (6) c → b shows its laps 6 to 15, and no others. So we have the situation of (6.2), with B̃ in place of B₄. The proof there uses only the order of the two runs. Contradiction. ∎

(Lean: `Medium/Peak93.lean`, `unique`, and `Medium/Pair93.lean`, `second`.)

**2. The left chain.** *There is no run with at least 15 laps between two neighboring copies of B. The chain of b ends with the lines of B₁ and B₂, one directly behind the other, and the chain of c goes on from P directly to the line N of (6.2).*

* *P is in the chain of b.* Otherwise step 3 of (6.1), with B₂ in place of B₃, says that X gives the same price to b and c.
* *It is the last line.* Otherwise by step 1 of (6.1) the next run L behind B₂ with at least 15 laps is in the chain. By step 2 it is not B₃, so it comes before B₃, and r(L) < r by 1. So τ⁻¹L is the line directly behind the one of B₁. Now step 2 of (6.1) gives the same contradiction as there, with s = 1 and with the lines τ⁻¹L and L in place of N₁ and N₂.
* So the chain of c goes on from P to N, and N⁻ = E. From (6.2) we know: the run of N on a → c contains C₆, …, C₁₀, and no whole lap of it ends at or before the place where c leaves a → b. N does not contain C₅, since otherwise it would contain a mark of C. So *E → c contains C₆, …, C₁₀, but not C₅, and a → E does not contain C₁.*
* *No run between.* Let L be a run with at least 15 laps between B₂ and B₃. It ends before C₁ does. So it lies on a → c, and on o → c. It begins behind the beginning of B₂, and P contains at most five of its laps. E leaves o → c no later than c leaves P. So o → E shows at most five laps of L, and by the tool E → c shows the last six. They lie in front of the place where c leaves N, so on N. So L = N. But r(L) ≤ r < r(N). Contradiction. By τ the same holds between any two neighboring copies. So by step 1 of (6.1) B₁ comes directly before B₂ in the chain of b. ∎

(Lean: `Medium/Gates93.lean`, `left`, and `Medium/RowStop93.lean`.)

**3. What a gate says about the next copy.** *If the gate at B₁ is 15, then a → C⁻ does not contain P₁₅. If it is 20 or 25, then a → C⁻ contains P₁, …, P₂₀.*

*Proof.* Let H be the line of B₁, with the laps Hᵢ, so τHᵢ = Pᵢ. P is the next line behind H in the chain of b. So by the fourth condition in section 2 its back end P⁻ and b lie on different sides of the gate at H. We show first that o → P⁻ does not contain H₁₅ if the gate is 15, and that it contains H₂₀ otherwise.

* If the laps of H are counted from H₁ on, then b follows H for 15 laps, and this is clear.
* Otherwise H is the first line of the chain by (4.2), 3, and its gate is 25. b follows H for t laps, 15 ≤ t < 25, and the last one of them is H₁₅. P⁻ follows H for at least 25. So o → P⁻ contains H up to the lap with the number 15 + (25 − t). We need **t ≤ 20.** Let t > 15. Then o lies on the side of b by (4.2), 4. b and c leave X at the same place. So by (4.1) the price of b on X is larger than its departure. So it is the departure of H⁻, and o → H⁻ runs along X farther than o → b does. Suppose that o → a shows the first counted lap of H on o → b. By (4.2) o → a stays on X longer than o → b. So this lap lies on X, and so on o → H⁻. But it also lies on H⁻ → H⁺, against (O). So o → a does not show this lap. By (6) a → b contains the counted laps from number 6 on. So t − 5 ≤ 15.

Now move by τ. The path τo → C⁻ does not contain P₁₅, or it contains P₂₀. o → P⁺ agrees with o → b through H₁₅, and P contains no lap of H. So by (6) at the laps H₁₀, …, H₁₅ of o → P⁺, with the third point P⁻, o → P⁻ contains H₁₀ and everything in front of it. In the same way a → C⁺ contains P₁₅, and C no lap of P. So a → C⁻ contains P₁₀ and everything in front of it. So τo → C⁻ and a → C⁻ have a mark of P in common, and they leave P at the same place. ∎

*From the right.* *If Q is in the chain of a, seen from the deciding end o′ of Z, then it is the last line of this chain, and the line of B₅ comes directly before it. If the gate at B₅ is 15, then b → C⁺ does not contain Q₁. If it is 20 or 25, then b → C⁺ contains Q₁₅, …, Q₋₄.* This is the mirror image of 2 and 3. Here we do not know how much of B\* c → b shows. But a → c does not contain Q₁. So by (6) b → c contains Q₁₅, …, Q₆, and with it all of B₅. So a and c leave Z at the same place, and the arguments of 2 and 3 for the chain of a do not use more.

(Lean: `Medium/Hidden93.lean`, `price_five`, `Medium/Gates93.lean`, `left`, and `Medium/Right93.lean`, `right`.)

**4. The gate at B₂.** *It is 20 or 25, and a → E contains P₁, …, P₂₀.*

*Proof.* C⁻ → c runs along C up to C₁₀ at least, and E → c shows exactly five of these laps. So by the tool, read from c, *C⁻ → E runs along C up to the end of C₁ at least.* (∗)

By 2 the gates at B₁ and B₂ are consecutive letters of the sequence of gates. So they are different. Suppose that the gate at B₂ is 15. c follows P for 15 laps, so o → E does not contain P₁₅. And the gate at B₁ is 20 or 25, so a → C⁻ contains P₂₀ by 3. Use (6) at P₁₀, …, P₁₅ on a → c and on o → c, with the third point E. E → c does not contain C₅, so it does not contain P₁₅ with everything behind it. So a → E and o → E contain P₁₀ and everything in front of it. So they have a mark of P in common, and leave P at the same place. So a → E does not contain P₁₅ either. Now use (6) for a → C⁻ at P₁₅, …, P₂₀, with the third point E. So E → C⁻ contains P₂₀ and everything behind it. In other words, C⁻ → a and C⁻ → E agree up to the end of P₂₀, which both contain backwards. But C⁻ → a does not contain C₁, by (O), since a → b contains it. So by (∗) everything that these two paths have in common lies on C. So C contains P₂₀ backwards. That contradicts (8.1).

So the gate at B₂ is 20 or 25. c follows P for 15 laps and does not reach it. So E follows P for at least 20 laps. As before this holds for a → E, too. ∎ (Lean: `Medium/High93.lean`, `no_low`, `Window.high`, and `Medium/FarLap93.lean`, `no_reversed_lap`.)

**5. Two comparisons.** In both we move a point back by one copy of W.

(a) *There is no point t such that b → t contains Q₁₅, …, Q₋₄, and a → t contains C₁₀, but not C₁₁.*

(b) *b → C⁺ does not contain Q₋₄.*

*Proof of (a).* Let y = τ⁻¹t. C⁻ → t contains C₁₀, but not C₁₁. So P⁻ → y contains P₁₀, but not P₁₁. b → t, read backwards, contains the laps Q₋₄, …, Q₁₅. Cross over from there to Q⁺. So t → Q⁺ contains Q₋₄ and everything on Q behind it. So y → C⁺ contains C₋₄, C₋₃, …. Cross over from y → C⁺ to a → c at the laps C₁ to C₆. So y → c contains C₋₄, …, C₁₀, and then it is a → c.

* E → c shows exactly five of these laps. So by the tool y → E agrees with y → c up to the end of C₁ at least. So y → E contains the six laps C₋₄, …, C₁.
* P⁻ → E contains P₁, …, P₂₀ by 4, and P⁻ → y shows these laps up to P₁₀ only. So by the tool y → E contains P₁₅, …, P₂₀ and everything that follows on P⁻ → E. This is the same as what follows on a → E.

So both marks lie on the one path y → E. Let e be the place on it where C₁ ends. We do not know the order of the two marks, so there are three cases.

* *e lies at the end of P₂₀ or behind it.* Then y → c contains the mark P₁₅, …, P₂₀, too. Cross over there from a → E to y → c. So a → c contains P₁₆. But a → c agrees with a → b up to the end of C₁, and a → b leaves P in front of this place, before P₁₆ ends. Contradiction.
* *e lies behind the end of P₁₅, but before the end of P₂₀.* So e lies less than 5r letters behind the end of P₁₅, and less than 6r letters behind its beginning. So P₁₅ lies inside the six laps of C that end at e. That contradicts (8.1).
* *e lies at the end of P₁₅ or in front of it.* The paths a → C⁺ and y → E both contain the lap C₁. Cross over at this single lap. Let D be the result, a word that leads from a to E. Write a → E = A B, where A ends with P₁₅. *D begins with A.* For up to the end of C₁ it is a → C⁺, and this path agrees there with a → b, and contains P₁, …, P₁₅, so it agrees with a → E up to the end of P₁₅. *D ends with B.* For behind C₁ it is y → E from e on. On y → E the end of P₁₅ is not in front of e, and behind the end of P₁₅ the path y → E is B. (A and B may overlap in D, or leave a gap.) **So by (C) D is the path a → E.** But D leaves P where a → b does, before P₁₆ ends. And a → E contains P₁₆. Contradiction. ∎

*Proof of (b).* Suppose that b → C⁺ contains Q₋₄. As in (a), with t = C⁺ and y = P⁺, the path P⁺ → C⁺ contains C₋₄, C₋₃, …, and P⁺ → E agrees with it up to the end of C₁. The path P⁻ → C⁺ arises from a → b by crossing over at a mark of P and at a mark of C. So it runs along P and leaves it where a → b does, behind P₁₅ and before P₁₆ ends. We compare it with P⁻ → P⁺, which is the line P. So by the tool C⁺ → P⁺ contains P₂₀ and everything behind it. So P⁺ → C⁺ begins on P and runs along it through P₂₀, backwards. This lap ends before C₁ does, since otherwise C₁ would lie on P. So P⁺ → E contains it, too. So P₂₀ lies on a → E and on E → P⁺, in the same direction. That contradicts (O). ∎

(Lean: `Medium/Transport93.lean`, `translated_test`, `Medium/Rectangle93.lean`, `rectangle`, and `Medium/Strip93.lean`, `barrier_of_high`. There (a) and (b) are one statement: if b → t contains Q₋₄, then a → t contains C₁₁, but not C₂₅. In `Medium/Return93.lean`, `right_gate`, it is used for points far out on C.)

**6. The right chain.** *b → c contains Q₁₅, …, Q₁. From the deciding end o′ of Z, the chain of c goes on from Q to a line J. Its back end F satisfies: b → F contains Q₁₅, …, Q₋₄. And b → C⁺ does not contain Q₁.*

*Proof.* Let q be the number of laps of Q, one directly behind the other, that b → c contains, beginning with Q₁₅. So these are Q₁₅, Q₁₄, …, and the last one has the number 16 − q. a → c does not show Q₁, so q ≥ 10 by (6). By 5 (a) with t = c the lap Q₋₄ is not one of them, so q ≤ 19.

As in step 3 of (6.1) a and c leave Z at the same place. All lines of the chain of a, except possibly Q, are left before Q₁₅ ends, seen from b, and c leaves them where a does. So by (2.1) the lines of the chain of a, without Q, are the first lines of the chain of c, with the same gates.

*If Q is in the chain of a,* then the gate at B₅ is 15 by 3 and 5 (b), and the gate at Q is different from it, so 20 or 25. a follows Q for 15 laps only, so it does not reach this gate. So Q does not count for the price of a. If q ≥ 15, then Q is the next line for c as well, since all conditions are the same for a and c. But c does not reach the gate either, since q ≤ 19. *If Q is in the chain of c, it is in the chain of a.* For by (8.13) (n) c leaves all lines in front of Q before lap 6 of Q ends, counted from b. a and c agree through the tenth lap. So by (2.1) these lines are the first lines of the chain of a as well. a follows Q for 15 laps, and all other conditions are the same. So Q is the next line for a, too.

So if the chain of c had no other line than these, a and c would reach the same gates, and their prices would be equal. But these prices are different. So the chain of c contains another line. Let **J** be the first such line, and **F** = J⁻ its back end. J is not Q. c follows J for 15 laps, and *they end behind the place where c leaves b → a.* Otherwise a would follow J for 15 laps, too. If there is a line before J, c leaves it before lap 6 of J ends, by (8.13) (n), and a leaves it at the same place. This holds also if it is Q. So all conditions for J would be the same for a and c, and J would be in the chain of a.

* *Suppose that the line before J is not Q.* Then o′ → F leaves the path to c before Q₁₅ ends, and as in (6.2) b → F does not contain Q₁₅. And J is not the first line of the chain of c. Otherwise F would separate from the path to c on Z, and by (4.2), 1, read from the right, this is before lap 10 of B₅ ends, counted from b. o′ → c contains the laps 10 to 15 of B₅ in this counting, and the ten laps Q₁₅, …, Q₆ behind them. So by (6) at these six laps of B₅, with the third point F, F → c contains everything behind them. c leaves J only behind the place where it leaves b → a. So Q₁₅, …, Q₆ lie on J, and J = Q. Contradiction. So all counted laps of J lie on b → c. So by (6) J contains Q₁₀ and everything that follows on b → c, up to the place where c leaves J. If q ≥ 11, these are at least six laps of Q, and J = Q. Contradiction. So q = 10. So a → c shows exactly the laps 1 to 10 of B₃, and c → b exactly the laps 6 to 15 of B₄. That is the situation of (6.2), with J as the line N′. The proof there gives a contradiction.
* *So the line before J is Q.* Then Q is in both chains, q ≥ 15, and the gate at Q is 20 or 25. c does not reach it. So by the fourth condition in section 2 F follows Q for at least 20 laps. o′ → F and b → c both contain the last six laps of B₅. So by crossing over b → F contains Q₁₅, …, Q₋₄, too. The gate at B₅ is 15, so b → C⁺ does not contain Q₁ by 3. ∎

(Lean: `Medium/Right93.lean`, `Outcomes`, `right`, `Medium/Return93.lean`, `right_gate`, and for q = 10 `Medium/Pair93.lean`, `split_ends`.)

**7. F → c shows the last six laps of N, and everything behind.** b → a leaves Q before Q₀ ends, and b → F runs along Q beyond this place. So everything that the two paths have in common ends there. C₁₅ does not lie on Q. So F → b does not show C₁₅, and by (6) a → F contains C₁₀. By 5 (a) with t = F it contains C₁₁ as well. So a → F follows a → b beyond the place where c leaves, and shows no whole lap of N. So by (6) at the first six laps of N on a → c, F → c contains lap 6 of N and everything behind it. There are at least 15 laps.

**8. E → c shows the last six laps of J, and everything behind.** Then by (3.1), used in both directions, N = J and E = F. But a → F contains C₁, and a → E does not. This contradiction proves (6.10).

*Proof.* Let J₁, J₂, … be the laps of J on b → c, at least 15, and write R for the sixth one. If b → E shows at most five of them, the tool gives the claim. So suppose that **b → E shows J₁, …, J₆.** Let I be the lap C₁₅, read backwards, so in the direction from b to a.

* (i) *C⁺ → c and C⁺ → a agree up to the end of I at least, and up to there they lie on C.* Take a point far out toward C⁺, behind C₁₆. Read from a, a → c shows exactly the ten laps C₁, …, C₁₀ of the run on a → C⁺. So by the tool c → C⁺ contains C₁₅ and everything behind it.
* (ii) *C⁺ → c contains R and everything that follows on b → c.* By (O) b → F does not contain J₁, since F → c does. But b → F and b → c agree up to the end of Q₁. So J₁ ends behind Q₁. b → C⁺ does not contain Q₁, so it does not show J₁. Now use (6) at J₁, …, J₆.
* (iii) *J₁, …, J₆ lie on b → a, in front of the place where c leaves.* a → E does not contain C₁. So by (6) b → E agrees with b → a through C₁₅, …, C₆. But b → c shows at most five laps of C. So b → E follows b → a beyond the place where c leaves.
* (iv) *J does not lie on the line C, in either direction.* Otherwise F would be C⁺ or C⁻. But b → F contains Q₋₄, b → C⁺ does not contain Q₁, and b → C⁻ agrees with b → a up to C₁₅ at least, so it does not contain Q₀.

**First case: b → c contains I.** J₁ begins in front of I. Otherwise J₁, …, J₆ would lie behind the beginning of I and in front of the place where c leaves, so on C, against (iv). c follows J beyond the place where it leaves b → a. So J contains I, and r(J) > r by (8.1). So R does not lie on C, and R begins in front of I as well. By (ii) C⁺ → c contains everything that lies on b → c from the beginning of R on, so also I. By "no lap twice" this is the same I as in (i). So the part of R up to the end of I lies on C, by (i). What may be left of R behind I lies on C, too, since there b → c still follows b → a along C. So R lies on C. Contradiction.

**Second case: b → c does not contain I.** So c leaves b → a before I ends. We measure places on b → a, and on C⁺ → c, in letters from the beginning of I, so that I goes from 0 to r on both. Let R end at i on b → a, and at j on C⁺ → c. Both numbers may be negative. By (iii) i < r.

* *If j ≥ 0 and i ≤ min(j, r), then i = j.* Both paths contain the lap R. Cross over at it from C⁺ → c to b → a, and let D be the result, a word from C⁺ to a. (Again we take a point far out toward C⁺.) Let m = max(0, i) be a place on C⁺ → a, so m ≤ min(j, r). *D begins with the part of C⁺ → a up to m,* since up to j it is C⁺ → c, and this agrees with C⁺ → a up to r, by (i). *D ends with the part of C⁺ → a from m on,* since it ends with b → a from i on, and behind 0 the paths b → a and C⁺ → a are the same. So by (C) D is the path C⁺ → a. Up to R the word D has j letters behind 0, and then it continues as b → a from i on. So it is longer than C⁺ → a by j − i letters. So i = j.
* *So j < r.* For if j ≥ r, then i < r = min(j, r), and so i = j ≥ r.
* *0 < j − r(J).* On C⁺ → c the lap R lies in front of r, so on C, and r(J) < r by (iv) and (8.1). At least nine more laps of J follow. They do not all end at r or before, since otherwise C would contain a mark of J. So J goes on beyond r. So if R began at 0 or in front of it, J would contain I. That is impossible, since r(J) < r.
* *i = j.* If i ≤ j, this is the first item. Suppose that i > j. Then on b → a the lap R lies between i − r(J) > 0 and i < r, so inside I. On C⁺ → c it lies between j − r(J) > 0 and j < r, inside I as well. In both cases it is the same lap of J, with the same points of the group. So C⁺ → a contains this lap twice, once ending at i and once at j. That contradicts "no lap twice".

So on both paths R ends at the same place inside I, and it begins inside I. b → c agrees with b → a up to the end of R, and from there on with C⁺ → c, which goes on along I up to its end. So b → c contains I. Contradiction. ∎

(Lean: `Medium/Finish93.lean`, `contact_after`, `Medium/Contact93.lean`, `back_off`, `across_ten`, `v_prefix`, `late_off`, and `Medium/Align93.lean`, `square_prefix`, `no_six`. All steps together are `Medium/Edge93.lean`, `edge`.)

So (6) holds at the next stage if the longest run of W has 15 to 24 laps. (Lean: `Medium/Medium93.lean`, `medium93`.)

## 7. Long runs

What is left is a lap W whose periodic word has a run with 25 laps or more. Then (6) and (3) hold for W at the next stage, too. The proof is in [long-runs.md](long-runs.md). It uses sections 1 and 2 and the facts in section 8. From section 6 it uses only (6.6), (6.7) and the remark on the length of a run in (6.5), and nothing of section 5.

In Lean, rule (6) is `Long/LongField97.lean`, `long_field93`. Rule (3) is `Assembly/FinishInside97.lean`, `inside93`, with the pieces in the folder `ThreeLaps`. By (6.7) only lines from inside have to be treated there.

## 8. The facts about one stage

In this section X and Y are different current lines of one stage, seen as observers, and a, b, z are points. κ counts whole laps on a → b. Here are the facts that sections 2 to 6 use. Most of them are proved here. They rest on the choice of the laps, on the properties of preferred words in section 1, on the rules (6) and (3), and sometimes on (O). **Five statements are not proved in this text, only in Lean:**

1. *The laps can be chosen as in section 1:* each of the classes contains a word without a border. If the periodic word of the class contains sixth powers of shorter laps, there is one that itself contains U⁶, for such a lap U of the largest rank. (`Frame/Burnside/Free/Grading.lean`, `design_exists`, and `Frame/Burnside/Words/PowerExtension.lean`, `power_extension`.)
2. *Short points:* for each point a, above each point of the next group there is exactly one point that is short for a. And two points have the same image in the next group exactly if a finite row of turns, in either direction, leads from one to the other. See (8.5). (`Frame/Chain111.lean`, `lift`, and `Frame/LiftRowN.lean`, `pointOrbit`.)
3. *The row of turns* from u to z in (8.5) can be chosen such that every turn in it satisfies (T). (`Frame/UnitCorridor.lean`, `corridor`, and `Frame/Chain111.lean`, `shift_raw`, `unit111`, `corridor111`.)
4. *Crossing over* holds for the preferred words of the next stage, see (8.8). (`Frame/PatchN.lean`, `splice_close`.)
5. *Powers:* see (8.9). (`Frame/PeriodN.lean`, `periodic_step`.)

Everything else that sections 1 to 6 and 9 need is proved in this text. Lean proves it as well, sometimes with other steps in between or with slightly weaker numbers. This is said at the places in question.

### Lines

**(8.1)** *Lines and laps.*
* Different current lines have at most five whole laps in a row in common. (`Frame/Burnside/Paths/Ranks.lean`, `no_mark_on`.)
* If r(X) ≤ r(Y), then X contains no whole lap of Y. (`Step/FollowReal.lean`, `Dir.no_lap`.)
* Every later lap W contains V⁶ for a lap V of the rank that is just being killed. *If W occurs in a preferred word, then V⁶ occurs, too. So V is a current lap, W contains a mark of a current line, and no current line contains W.* (`Frame/Burnside/Induction/Step.lean`, `inside`, and `Frame/Burnside/Paths/Ranks.lean`, `later_not_on`.)

*Proof.* Let U be the lap of X, and let V be a lap of Y, in the direction in which X runs there.
* *Let |U| < |V|, and let X contain V.* Then V is a part of … U U U …, so its letters repeat at the distance |U| < |V|, and V has a border. Impossible.
* *Let |U| = |V|, and let X contain V.* Then V is a cyclic rotation of U. So both are laps of one class, and V is U or U⁻¹. No word of the class is a rotation of its own inverse. So V = U. U has no border, so it occurs in … U U U … only at the lap boundaries. So X and Y have a lap in common, with the same place and direction, and X = Y. This proves the second item.
* *Let |U| > |V|, and let X contain V⁶.* Then the periodic word of U contains a sixth power of the shorter lap V. So the rank of U is larger than the one of V. But both are current. This proves the first item.
* *The third item.* Let the rank of W be larger than the current one. By the choice of the laps W contains U⁶ for a lap U whose rank is smaller by one. If this is the current rank, take V = U. Otherwise go on with U. If W occurs in a preferred word, then V⁶ occurs there as well. So V is a current lap, and W contains a mark of a current line Y. If W lay on a current line X, then X = Y by the first item. But W is longer than its period, so W would have a border. ∎

**(8.2)** *The gates give well defined prices.* The first line of a chain and the next one are unique, and the chain stops. The two ends of Y have the same price on X, which we call p_X(Y). If z follows a line N for 25 laps, z has the price of N. This is proved at the end of this section, in (8.13).

**(8.3)** *Prices and departures.* Let x⁺ be the end of X that is not the deciding one. Look at z from both ends of X. o → z leaves X at a certain place, and x⁺ → z leaves it at another one. Measure both in the coordinate along X that increases away from o, in laps, and round both up. Let A = D_X(z) be the first number and B the second one. Then

B − 3 ≤ A ≤ B + 1,  and  A ≤ p_X(z) ≤ B + 6 ≤ A + 9.

This holds for points z, and for ends of other lines. It follows:
* (a) *D_X(z) ≤ p_X(z) ≤ D_X(z) + 9.* (`Frame/Error10.lean`, `point_cost10`, `line_cost10`.)
* (b) *If the paths from one of the two ends of X to two points leave X at the same letter, the prices of these points on X are at most 9 apart, and their departures at most 4.* It does not matter which end it is. (`Frame/Crossless.lean`, `same_price`, and `Medium/Width93.lean`, `up_diff4`.)
* (c) *If D_X(t) ≥ D_X(z) + 10, then z → t contains all laps of X between the lap boundaries with the numbers D_X(z) + 3 and D_X(t) − 1, in the direction away from the deciding end,* and t → z contains them in the other direction. So if D_X(a) and D_X(b) are at least k + 4 apart, k ≥ 6, then a → b contains k whole laps of X. (`Frame/Error10.lean`, `block3`, and `Step/KeptCopy.lean`, `wide_laps`.)
* (d) *Let a → b contain k ≥ 6 whole laps of X, one directly behind the other. If they lead away from the deciding end, then D_X(b) ≥ D_X(a) + k − 1. If they lead toward it, then D_X(a) ≥ D_X(b) + k − 1.* (Lean mostly uses the weaker k − 6, `Step/Inside.lean`, `ordered`. See also `Long/Boundary95.lean`, `departure95`.)

*Proof.*
* *B ≤ A + 3.* Otherwise the three laps between the boundaries A and A + 3 are touched neither by o → z nor by x⁺ → z. But o → z shows laps of X far in front of them, and x⁺ → z far behind them. That contradicts (3). (`Frame/LostThree.lean`, `Lost3.narrow`.)
* *A ≤ B + 1.* Otherwise o → z contains the lap from B to B + 1. And x⁺ → z runs along X down to B, so z → x⁺ contains this lap as well, in the same direction. That contradicts (O). (`Medium/Width93.lean`, `up_overlap`.)
* *p_X(z) ≤ B + 6.* If the price is the departure, this is clear. Otherwise let R be the first line of the chain of z. So z follows R for at least 15 laps, z leaves X together with R⁺, and the price is the departure of R⁻. X contains at most five laps of R. So by the tool, for o → z and for o → R⁺ with the third point x⁺, both x⁺ → z and x⁺ → R⁺ contain the laps 10 to 15 of R. So they agree through these laps, and z and R⁺ leave X at the same letter, seen from x⁺, too. Suppose that D_X(R⁻) ≥ B + 7. Then o → R⁻ contains the six laps of X from B to B + 6. And R⁺ → x⁺ contains them, in the same direction. Crossing over gives the path R⁺ → R⁻, so R contains a mark of X. Contradiction. (`Frame/BothEnds.lean`, `fullRange`.)
* *(a)* is clear. *(b)* For o both prices lie between A and A + 9. For x⁺ they lie between B − 3 and B + 6, and the departures between B − 3 and B + 1.
* *(c)* o → t runs along X beyond the boundary D_X(t) − 1, and x⁺ → z runs along X down to the boundary D_X(z) + 3, by B ≤ A + 3. Between these two places there are at least six laps. Cross over there, from z → x⁺ to o → t.
* *(d)* Let the laps lie between the boundaries s and s + k, away from o. By crossing over, o → b contains them, so D_X(b) ≥ s + k. By (O) o → a does not contain the first of them, so D_X(a) ≤ s + 1. ∎

**(8.4)** *Two observers.*
* (a) *If D_X(Y) and D_X(z) are at least 10 apart, then z leaves Y, seen from o_Y, at the same letter as an end of X:* as x⁺, if z has the larger departure, and as o_X otherwise. (The same holds for the other end y⁺ of Y, if its departure on X is at least 10 away from D_X(z).) So p_Y(X) and p_Y(z) are at most 9 apart, and the departures as well. If D_X(Y) and D_X(z) are at least 29 apart, then p_Y(X) = p_Y(z). (`Frame/Error10.lean`, `thin10`, `fixed35`, and `Frame/Symmetric.lean`, `exit_laps`.)
* (b) *In prices:* if p_X(Y) and p_X(z) are at least 19 apart, then p_Y(X) and p_Y(z) are at most 9 apart. If they are at least 38 apart, then p_Y(X) = p_Y(z). Here z may also be a third line. (`Frame/Grid111.lean`, `W21`, `lock45`.)
* (c) *If D_Y(a) ≠ D_Y(b), then D_X(Y) lies at most 9 outside of the interval between D_X(a) and D_X(b).* (`Frame/Error10.lean`, `agree10`, and `Frame/Views.lean`, `between`.)
* (d) *The symmetric test.* p_X(Y) and p_X(z) at least 10 apart, and p_Y(X) and p_Y(z) at least 10 apart: these two never hold at the same time. This is (8.11).

*Proof.* (a) Let D_X(z) ≥ D_X(Y) + 10. By (8.3) (c) o_Y → z contains a mark of X, in the direction of x⁺. o_Y → x⁺ contains it, too, by crossing over. So the two paths agree up to its end. Y does not contain it, so they leave Y at the same letter. If z has the smaller departure, take the direction of o_X. Both ends of X have the price p_Y(X). So the prices are at most 9 apart by (8.3). D_Y(X) is the departure of o_X. It lies between p_Y(X) − 9 and p_Y(X), like the one of x⁺. So the departures are at most 9 apart. If the distance is at least 29, o_Y → z contains 25 laps of X in a row, and z has the price of X by (8.2). (b) follows from (a), since a price is at least the departure and at most 9 larger. (c) Otherwise D_X(a) and D_X(b) are both at least 10 larger than D_X(Y), or both at least 10 smaller. Then by (a) both leave Y together with the same end of X. So D_Y(a) = D_Y(b). ∎

### Short points and rows of turns

**(8.5)** *Short points.* Let a be a point. *Above each point of the next group there is exactly one point that is short for a. Two points have the same image exactly if turns lead from one to the other.* This is statement 2 of the list above.

Let (a, b), (a, u), (b, z) be short pairs, and let u and z have the same image. *Then u and z are connected by a row of turns with the following property.* This is statement 3.

> **(T)** Let a turn of the row be about V, from c to c′. On V the prices of a and c, of a and b, and of b and c′ are at most h apart, the prices of b and c and of a and c′ are at least h + 1 apart, and c and c′ are n apart, in price and in departure.

So on V the prices lie in the order c, a, b, c′, in one of the two directions, and neighbors are different.

*How the row looks. Either u = z. Or there is a hidden line, the* pivot, *on which the departures of u and z lie on opposite sides of the interval between those of a and b, each at least 10 outside of it. Or the row has one, two or three visible turns,* and hidden turns in front of them, between them and behind them, which change no price on a visible line. The proof follows after (8.7). (`Step/Pivot.lean`, `Row.cases`, and `Step/BaseLaps.lean`, `chain_cases`.)

In (8.6), (8.7) and the rest of (8.5), as in sections 4 to 7, *a turn* always means a turn of such a row. For other turns most of the statements are wrong.

**(8.6)** *Hidden and visible.* Let A and B be as in (8.3). The **band** of z on X is the set of all integers i with

B − 3 ≤ i ≤ A.

It is never empty, and contains A and B − 3. Each number i in the band satisfies i ≤ p_X(z) ≤ i + 9. *X is hidden for a and b if the bands of a and b have a number in common, otherwise visible.* (`Frame/Error10.lean`, `Band3`, and `Frame/Views.lean`, `Pinned`.)

An example in the free group: let X be the line of the one-letter word x, and a and b two points on it, three laps apart. Their departures are 0 and 3, also seen from the other end. Their bands are −3, …, 0 and 0, …, 3. So X is hidden, although a and b leave it at different places.

* (a) *If a and b leave X at the same letter, seen from one of its ends, then X is hidden.* For A or B − 3 is a common number. In particular, if X is visible, then D_X(a) ≠ D_X(b).
* (b) *If X is hidden, D_X(a) and D_X(b) are at most 9 apart.* For i ≤ D_X ≤ p_X ≤ i + 9 holds for both. (`Step/Pivot.lean`, `Pinned.close`.) So X is visible if κ(X) ≥ 11, by (8.3) (d).
* (c) *If i is a common number of the bands of a and b on X, and Y is visible, then D_X(Y) is at most 9 away from i.* Suppose that D_X(Y) ≤ i − 10. Then D_X(a) and D_X(b) are at least 10 larger, and D_Y(a) = D_Y(b) as in (8.4) (c). Suppose that D_X(Y) ≥ i + 10. Then it is at least B + 7 for the numbers B of a and of b. So o → o_Y contains the laps of X from B to B + 6, and a → x⁺ contains them, too. By crossing over a → o_Y contains them. So o_Y → a and o_Y → o agree through a mark of X, and a leaves Y together with o. The same holds for b. So again D_Y(a) = D_Y(b), against (a). ∎ (`Frame/Error10.lean`, `Band3.matching`.)
* (d) *No point t lies at least 10 beyond both D(a) and D(b) on two different visible lines X and Y.* Suppose it does, in the direction of the end x of X and of the end y of Y. By (8.3) (c) a → t and b → t contain the same mark M of X, in the direction of x, and the same mark M′ of Y, in the direction of y. (The laps between max(D(a), D(b)) + 3 and D(t) − 1 are common to both, and in the other direction it is the same.) Read from t, both t → a and t → b contain M and M′. One of the two marks ends later on t → a. Let it be M′. Then it also begins later, otherwise Y would contain M. By crossing over at M the paths x → a and x → b run along X up to the end of M, and from there on they are t → a and t → b. These two agree up to the end of M′. X does not contain M′, so x → a and x → b have left X before, at the same letter. So X is hidden by (a). If M ends later, Y is hidden. ∎ (`Frame/Error10.lean`, `conflict3`.)

**(8.7)** *What a turn does to other observers.* Let a turn about V lead from c to c′, and let Y ≠ V be a visible line.

* (a) *If V is hidden, then p_Y(c) = p_Y(c′) = p_Y(V).* Let i be a common number of the bands of a and b on V. The prices of a and b lie between i and i + 9. So p_V(c) is at least i + h + 1 or at most i + 9 − (h + 1), and D_V(c) is at least i + h − 8 or at most i − h + 8. By (8.6) (c) D_V(Y) is at most 9 away from i. So D_V(c) and D_V(Y) are at least h − 17 ≥ 29 apart, and p_Y(c) = p_Y(V) by (8.4). For c′ it is the same. (`Frame/Views.lean`, `Pinned.still`.)
* (b) *If D_V(a) and D_V(b) are at most 18 apart, then p_Y(c) and p_Y(c′) are at most 18 apart.* By (8.4) (c) D_V(Y) lies at most 9 outside of the interval between D_V(a) and D_V(b). D_V(c) is at least h − 8 ≥ 38 away from D_V(b). So it is at least 38 − 18 − 9 = 11 away from D_V(Y). So p_Y(c) is at most 9 away from p_Y(V). The same holds for c′. (`Step/NoLeft.lean`, `Turn.drift_of`.)
* (c) *Let V be visible, let Y be the line of the visible turn before it, and let c have on Y the price of the end of that turn. If p_Y(c′) ≠ p_Y(c), then D_V(Y) and D_V(c) are at most 28 apart.* Suppose that they are at least 29 apart. Then p_Y(c) = p_Y(V). Since p_Y(c′) is different, D_V(Y) and D_V(c′) are at most 28 apart. D_V(c′) and D_V(a) are at least h − 8 ≥ 38 apart. So D_V(Y) and D_V(a) are at least 10 apart, and p_Y(a) is at most 9 away from p_Y(V) = p_Y(c). But these prices are at least h + 1 apart. Contradiction. ∎ In the same way let Z be the line of the visible turn behind it, and let c′ have on Z the price of the start of that turn. If p_Z(c) ≠ p_Z(c′), then D_V(Z) and D_V(c′) are at most 28 apart. (`Frame/ThreeTurns.lean`, `Turn.latch`.)

**Proof of the second part of (8.5).** That hidden turns change no price on a visible line is (8.7) (a).

*A row with hidden turns only.* On each of its lines D(a) and D(b) are at most 9 apart. We call a line *flat* if they are equal. If a turn leads from c to c′, D(c) is at least h − 8 ≥ 38 away from D(b), and D(c′) from D(a).
1. *A turn about a flat line V changes no price on a line Y that is not flat, and p_Y(c) = p_Y(c′) = p_Y(V).* For D_V(Y) is at most 9 away from D_V(a) = D_V(b), by (8.4) (c). So it is at least 29 away from D_V(c) and D_V(c′).
2. *Of two neighboring turns exactly one is about a flat line.* Let the turns be about V, ending at c, and about Y, starting at c. V ≠ Y by (T).
   * *Both are not flat.* D_V(Y) is at most 9 outside of the interval between D_V(a) and D_V(b). So it is at least 38 − 18 = 20 away from D_V(c). So D_Y(c) is at most 9 away from D_Y(V), and this is at most 9 outside of the interval on Y. So D_Y(c) is at most 27 away from D_Y(b). But it is at least 38 away. Contradiction.
   * *Both are flat.* D_V(Y) is at least 10 away from D_V(c). Otherwise it is at least 29 away from D_V(a) = D_V(b), and p_Y(a) = p_Y(V) = p_Y(b), against (T). So D_Y(c) is at most 9 away from D_Y(V). But reading the row backwards we get that D_Y(V) is at least 10 away from D_Y(c). Contradiction.
3. *Three neighboring turns are never about lines V, M, Y of which only M is flat.* Let c be the end of the first turn and t the start of the third one. By 1 p_V(c) = p_V(t) and p_Y(c) = p_Y(t). So V ≠ Y by (T). As in 2 D_V(Y) is at least 20 away from D_V(c), and D_Y(V) from D_Y(t). So p_Y(c) is at most 9 away from p_Y(V), and p_V(t) at most 9 from p_V(Y). p_Y(c) = p_Y(t) is at least h + 1 away from p_Y(b). So p_Y(V) is at least h − 8 ≥ 38 away from it, and p_V(Y) = p_V(b). So p_V(c) is at most 9 away from p_V(b). But it is at least h + 1 away from p_V(a), and p_V(a) and p_V(b) are at most 18 apart. Contradiction.
4. So the row has at most three turns, and at most one of them is about a line that is not flat. If there is one, let V be its line, otherwise let V be the line of the only turn. The prices of u and z on V are those of the two ends of this turn, by 1. So p_V(u) is at least h + 1 away from p_V(b), and p_V(z) from p_V(a), on opposite sides. So the departures are at least 38 away, and at least 38 − 9 ≥ 10 outside of the interval.

*At most three visible turns.* Suppose that there are four in a row, about X₁, Y, M, X₄. Let t be the end of the turn about Y, and s the start of the one about M. Only hidden turns lie between them, so s and t have the same prices on Y and on M. By (A1) in [long-runs.md](long-runs.md) t lies at least 10 beyond a and b on Y, and read from the other end, s lies at least 10 beyond a and b on M. (The proof of (A1) holds for any two visible turns that follow each other. It uses only (8.3), (8.4), (8.6) (a), (8.7) (a) and (T).) So by (8.6) (d) s does not do so on Y, and t does not on M.
1. *On Y: p_Y(a) and p_Y(b) are at least 38 apart, p_Y(t) and p_Y(b) at least 10, and D_Y(t) is at least 10 away from every number i with i ≤ p_Y(b) ≤ i + 9.* Let c be the start of the turn about Y. Put P = p_Y(t) = p_Y(s). Let first the prices increase from c to t. So p_Y(c) = P − n and p_Y(a) ≤ P − (h + 1).
   * D_Y(s) ≥ P − 9. Since s does not lie 10 beyond a and b, the larger one of D_Y(a) and D_Y(b) is at least P − 18. D_Y(a) is too small for that. So p_Y(b) ≥ D_Y(b) ≥ P − 18, and p_Y(a) ≥ p_Y(b) − h ≥ P − 18 − h.
   * D_Y(X₁) is at most 9 below the smaller one of D_Y(a) and D_Y(b), so at least P − 36 − h. And D_Y(c) ≤ P − n. So these two are at least n − 36 − h = h − 35 ≥ 11 apart. So on X₁ the price of c is at most 9 away from the one of Y. The price of a on X₁ is at least h + 1 away from the one of c, so at least 38 away from the one of Y. So p_Y(X₁) = p_Y(a).
   * So D_Y(X₁) ≤ p_Y(a) ≤ P − (h + 1), and this is at least h − 17 ≥ 29 below D_Y(b). So b and Y have the same price on X₁. c has another price on X₁ than b. So D_Y(X₁) and D_Y(c) are at most 28 apart.
   * So p_Y(a) = p_Y(X₁) ≤ D_Y(X₁) + 9 ≤ D_Y(c) + 37 ≤ P − n + 37, and p_Y(b) − p_Y(a) ≥ n − 55 ≥ 38. And D_Y(t) = D_Y(c) + n ≥ p_Y(a) + n − 37 ≥ p_Y(b) + n − 37 − h ≥ p_Y(b) + 10. This gives the other two claims.

   Let now the prices decrease from c to t. So p_Y(c) = P + n and p_Y(a) ≥ P + h + 1. Since s does not lie 10 beyond a and b, and D_Y(s) ≤ P, we get D_Y(b) ≤ P + 9, so p_Y(b) ≤ P + 18 and p_Y(a) ≤ P + 18 + h. So D_Y(X₁) ≤ P + 27 + h. And D_Y(c) ≥ P + n − 9. So these two are again at least h − 35 ≥ 11 apart, and p_Y(X₁) = p_Y(a) as before. So D_Y(X₁) ≥ p_Y(a) − 9 ≥ P + h − 8, and this is at least h − 17 ≥ 29 above D_Y(b). As before D_Y(X₁) and D_Y(c) are at most 28 apart. So p_Y(a) ≥ D_Y(X₁) ≥ D_Y(c) − 28 ≥ P + n − 37, and p_Y(a) − p_Y(b) ≥ n − 55 ≥ 38. And D_Y(t) = D_Y(c) − n ≤ p_Y(a) + 28 − n ≤ p_Y(b) + h + 28 − n ≤ p_Y(b) − 19. So D_Y(t) is at least 10 below each i from p_Y(b) − 9 to p_Y(b), and p_Y(t) ≤ D_Y(t) + 9 ≤ p_Y(b) − 10.
2. *On M,* read from the other end, p_M(a) and p_M(b) are at least 38 apart, and p_M(s) = p_M(t) is at least 10 away from p_M(a). By (T) it is at least h + 1 away from p_M(b).
3. *p_Y(M) = p_Y(b) and p_M(Y) = p_M(a).* Suppose that D_Y(M) and D_Y(t) are at least 10 apart. Then p_M(t) is at most 9 away from p_M(Y). So p_M(b) is at least h − 8 ≥ 38 away from p_M(Y), and p_Y(M) = p_Y(b). So p_Y(a) is at least 38 away from p_Y(M), and p_M(Y) = p_M(a). Suppose that they are at most 9 apart. D_Y(a) is at least h − 8 away from D_Y(t), so at least h − 17 ≥ 29 away from D_Y(M). So p_M(Y) = p_M(a). So p_M(b) is at least 38 away from p_M(Y), and p_Y(M) = p_Y(b).
4. So i = D_Y(M) satisfies i ≤ p_Y(b) ≤ i + 9. By 1 D_Y(t) is at least 10 away from it. So p_M(t) is at most 9 away from p_M(Y) = p_M(a). That contradicts 2. ∎ (`Frame/ThreeTurns.lean`, `Turn.hidden`, `joint`, `four_pulses`.)

### The next stage

**(8.8)** *The next stage is a stage.* Take the paths between short points as the preferred paths of the next group. So a word is preferred there exactly if it was preferred before and leads from a point to one that is short for it. Suppose that these paths satisfy (6) for all later laps. Then they have all the properties that section 1 asks of preferred words: the one of g⁻¹ is the inverse word, and if P U⁶ D and Q U⁶ E are preferred, U a later lap, then so is P Uᵏ E for every k ≥ 6. The last property is statement 4 of the list above. The others are clear. "Short" is a symmetric relation, and it does not change if both points are moved by a left multiplication. So the word does not depend on the point that we take above the starting point, and the word of g⁻¹ is the inverse one. (`Frame/AdvanceN.lean`, `path_iff`, `advance`, `advance_framed`, and `Frame/PatchN.lean`, `splice_close`.)

**(8.9)** *Powers.* At each stage let g be an element with gⁿ ≠ 1. Then g is conjugate to a power Uᵐ, m ≥ 1, of a remaining lap U, *and U⁶ occurs in some preferred word of this stage.* That this goes over to the next stage is statement 5 of the list above.

*In the free group* let g ≠ 1. g is conjugate to an element whose reduced word H stays reduced if it is repeated. Write H = Vᵐ with m as large as possible. So V is not a proper power, and the same holds for its rotations and for their inverses. *V is not a rotation of V⁻¹.* Otherwise V = A B and V⁻¹ = B A. But V⁻¹ = B⁻¹ A⁻¹, so B = B⁻¹ and A = A⁻¹. A reduced word that is not empty is different from its inverse: look at its middle letter, or at its two middle letters. So the class of V is one of our classes, and one of its two laps U is a rotation of V. So g is conjugate to Uᵐ, and U⁶ is a reduced word. (`Frame/Burnside/Free/Grading.lean`, `period_tree`.)

*The next stage.* The proof in Lean chooses the point above g well: there is one, t, such that |p_X(t⁻¹X) − p_X(tX)| < n/2 for each current line X with t⁻¹X ≠ X. This choice uses the symmetric test (8.11). (`Frame/Ridge111.lean`, `Frame/CyclicLiftN.lean`, `small_lift`, `Frame/PassN.lean`, `passes`, `Frame/PeriodN.lean`, `periodic_step`, and `Frame/Burnside/Paths/Framework.lean`, `Old.Carries`.)

**(8.10)** *What is lost.* Let w be a preferred word at one stage that is not preferred at the next one. Then there is a current lap U such that w contains U^{h−12}. Here h − 12 ≥ 34.

*Proof.* w leads from a point a to a point b that is not short for it. So there is a line X on which the prices of a and b are at least h + 1 apart. So the departures are at least h − 8 apart, and a → b contains h − 12 laps of X by (8.3) (c). ∎ (Lean: `Frame/LossN.lean`, `loss`. There U is some remaining lap, and the exponents are the k with 2k + 30 ≤ n + 1. This is enough as well.)

### The symmetric test

**(8.11)** *Let X ≠ Y be current lines, and z a point or an end of a third line. Then |p_X(Y) − p_X(z)| and |p_Y(X) − p_Y(z)| are not both 10 or more.*

*Proof.* Let o_X and o_Y be the deciding ends, and x⁺ and y⁺ the other ends of X and Y. Two facts are used.

* (i) *If D_Y(z) ≥ D_Y(o_X) + 10, then z leaves X, seen from o_X, at the same letter as y⁺. If D_Y(z) ≤ D_Y(o_X) − 10, at the same letter as o_Y.* This is (8.4) (a) with X and Y exchanged. The same holds for x⁺ in place of o_X, with its own departure on Y.
* (ii) *Suppose that the price of a target t on a line V is larger than its departure. Let M be the first line of the chain of t.* Then t follows M for at least 15 laps, t and M⁺ leave V at the same place, and p_V(t) = D_V(M⁻). This is the definition of the price. (`Frame/LocalPrice.lean`, `donor`.)

**If p_Y(X) ≥ p_Y(z) + 10, then p_X(Y) and p_X(z) are at most 9 apart.**
* *The price p_Y(X) is the departure of o_X or of x⁺ on Y.* This departure is at least D_Y(z) + 10. So by (i), seen from this end of X, the points z and o_Y leave X at the same letter. Now use (8.3) (b).
* *Otherwise* it is raised by the first line M of the chain of o_X on Y. M is not X, since then the price would be the departure of an end of X. D_Y(X) ≥ p_Y(X) − 9 > p_Y(z) ≥ D_Y(z). So the common part of o_Y → z and o_Y → o_X lies on Y, and it shows at most five laps of M. So by the tool, for the path o_Y → o_X with the third point z, z → o_X contains the laps 10 to 15 of M. So seen from o_X the paths to z and to o_Y have a mark of M in common. X does not contain it. So they leave X before this mark ends, at the same letter. Now use (8.3) (b).

(`Frame/Symmetric.lean`, `line_above`.) The same holds with X and Y exchanged. **So suppose that z has the larger price on both lines:** p_X(z) ≥ p_X(Y) + 10 and p_Y(z) ≥ p_Y(X) + 10.

1. *The price of z on X is raised.* Otherwise D_X(z) ≥ D_X(Y) + 10, and by (i) z leaves Y where x⁺ does. Then p_Y(z) and p_Y(X) would be at most 9 apart. Let M be the line in (ii). So D_X(M⁻) = p_X(z) ≥ p_X(Y) + 10. *M does not lie on the line Y,* since both ends of Y have a departure of at most p_X(Y). So M⁻ has a departure on Y, and by (i) M⁻ leaves Y where x⁺ does. So D_Y(M⁻) ≤ p_Y(X).
2. *o_Y → z contains the laps 10 to 15 of M, too.* D_X(z) ≥ p_X(z) − 9 > p_X(Y) ≥ D_X(Y). So the common part of o_X → z and o_X → o_Y lies on X and shows at most five laps of M. Now use the tool for the first 15 laps of M on o_X → z, with the third point o_Y. Here the laps of M are counted from o_X. They are the same laps at the same places, and everything behind them is common, too.
3. In the same way the price of z on Y is raised by a line M′ that does not lie on the line X. So p_Y(z) = D_Y(M′⁻), M′⁻ leaves X where y⁺ does, and o_X → z contains the laps 10 to 15 of M′, counted from o_Y. M and M′ are different as directed lines, since D_Y(M⁻) ≤ p_Y(X) < p_Y(z) = D_Y(M′⁻).
4. *On o_X → z lap 15 of M′ ends before lap 15 of M does.* Suppose not. By crossing over at the laps 10 to 15 of M′ the paths o_X → z and o_X → M′⁺ agree up to the end of lap 15 of M′. So o_X → M′⁺ contains the first 15 laps of M, and it leaves X where z does. M′⁻ leaves X where y⁺ does. By (8.3) (b) this is another place, since the prices of z and Y on X are more than 9 apart. So the common part of the paths from o_X to M′⁺ and to M′⁻ lies on X and shows at most five laps of M. By the tool, for o_X → M′⁺ with the third point M′⁻, the path M′⁻ → M′⁺ contains the laps 10 to 15 of M. So M and M′ are one directed line. Contradiction. (`Frame/CrossCuts.lean`, `cut_before`.)
5. *On o_Y → z lap 15 of M ends before lap 15 of M′ does.* This is the same with X and Y exchanged.
6. But both paths lead to z, and both contain the laps 10 to 15 of M. (If z is an end, take one point far enough out toward z for both paths.) By crossing over they are the same from the end of these laps on, so the same number of letters follows on both. The same holds for M′. So the order of the two places is the same on both paths. Contradiction. ∎ (`Frame/Symmetric.lean`, `force_at_other`, `not_both_above`, `lap_symmetric`.)

### The gates

**(8.12)** *The sequence of the gates.* Let t₀ t₁ t₂ … be the Thue–Morse sequence, so t₀ = 0, t_{2i} = t_i and t_{2i+1} = 1 − t_i.

* (a) *There is no r ≥ 1 and no j with t_i = t_{i+r} for all i from j to j + r.* In particular no part of the sequence is repeated three times, one directly behind the other. (`Frame/Burnside/Basis/ThueMorse.lean`, `tm_no_overlap`, `tm_no_cube`.)
* (b) *The sequence g₀ g₁ g₂ … contains no square.* (`Gates/TernaryD.lean`, `square_free`.)
* (c) *For s ≥ 2 the equations g_i = g_{i+s} for 1 ≤ i ≤ s − 1 do not all hold.* (`Gates/WordD.lean`, `erased`.)

*Proof.* (a) Take an example with the smallest r.
* *r is even, r = 2q.* If j is even, take the even ones of the numbers j, …, j + r. There are q + 1 of them, and t_{2i} = t_i gives an example with q. If j is odd, take the odd ones. There are q + 1 of them, too, and 1 − t_i = 1 − t_{i+q} gives an example with q. Contradiction.
* *r is odd.* We have t_{2i} ≠ t_{2i+1} for every i. So for an even i between j and j + r − 1 we have t_i ≠ t_{i+1}. For an odd i there i + r is even, so t_{i+r} ≠ t_{i+r+1}, and this says t_i ≠ t_{i+1}. So neighbors differ from place j to place j + r, and so up to place j + 2r. For r = 1 this contradicts t_j = t_{j+1}. For r ≥ 3 there are two odd numbers 2m + 1 and 2m + 3 from j to j + 2r − 1. t_{2m+1} ≠ t_{2m+2} says t_m = t_{m+1}, and t_{2m+3} ≠ t_{2m+4} says t_{m+1} = t_{m+2}. So three neighbors are equal. But one of the two pairs is of the form 2i, 2i + 1. Contradiction.

(b) g_i tells us t_{i+1} − t_i. Suppose that g_i = g_{i+s} for i from j to j + s − 1. Then t_{i+s} − t_i is the same number δ for all i from j to j + s. So 2δ = (t_{j+2s} − t_{j+s}) + (t_{j+s} − t_j) = t_{j+2s} − t_j. This is −1, 0 or 1. So δ = 0, and t_i = t_{i+s} for i from j to j + s, against (a).

(c) As in (b) t_{i+s} − t_i = δ for all i from 1 to s. The sequence begins 0 1 1 0 1 0 0 1. t₁ = 1, so δ is 0 or −1. If δ = −1, then t₁, …, t_s are 1 and t_{s+1}, …, t_{2s} are 0. Since t₃ = 0, we have s = 2, but t₄ = 1. So δ = 0, and t_i = t_{i+s} for i from 1 to s. Take the smallest s ≥ 2 with this property.
* *s is odd.* t₁ = t₂ gives t_{s+1} = t_{s+2}. But s + 1 is even. Contradiction.
* *s = 2.* t₁ = 1 and t₃ = 0. Contradiction.
* *s = 2q with q ≥ 2.* The even numbers i = 2i′ give t_{i′} = t_{i′+q} for i′ from 1 to q. So q is a smaller example. Contradiction. ∎

**(8.13)** *The chains and the prices.* We prove (8.2). Let o be the deciding end of X. All lines R, N, M are directed lines other than X. R[k] is the end of lap k of R on o → R⁺. β_R is the place where the paths from o to the two ends of R separate. "R and N agree through a place" means that the paths to R⁺ and N⁺ do.

* (w) *Waiting.* *Let R ≠ N agree through R[i + 9], i ≥ 6. Then β_N is not in front of R[i].* Otherwise o → N⁻ shows q ≤ i − 1 of these laps. By the tool, for o → N⁺ with the third point N⁻, the line N contains the laps from q + 5 (or from 6, if q = 0) to i + 9. These are at least six. Contradiction. (`Gates/RuleD.lean`, `Lag`.)
* (r) *Two lines R ≠ N never agree through both R[6] and N[6].* The one that is reached first would contain six laps of the other one.
* (n) *Let N be the next line behind R in the chain of z, and let e be the place where z leaves the path to R⁺. Then R[15] is not behind e, and e lies in front of N[6].* z follows R for 15 laps, and N beyond e. So R and N agree up to e, and through R[15]. Now use (r). (`Gates/RuleD.lean`, `Leave.seven`.)

*The first line is unique.* Let R and R′ both be first lines for z, and let R[15] not lie behind R′[15] on o → z. So R and R′ agree through R[15], and by (w) β_{R′} is not in front of R[6]. But the ends of R′ separate on X, and X contains at most five laps of R. So they separate in front of R[6]. Contradiction.

*The next line is unique.* Let N and N′ both be next lines behind R for z, and let N[15] not lie behind N′[15]. So N and N′ agree through N[15], and by (w) β_{N′} is not in front of N[6]. By condition 2 β_{N′} is not behind e, and by (n) e lies in front of N[6]. Contradiction. (`Gates/RuleD.lean`, `Starts.unique`, `Leave.unique`.)

*The chain stops.* By (n) the places R[15] for the lines R of a chain move on with each step. So for a point z the chain is finite. Let z be an end of a line L. For a line R ≠ L of the chain R[9] lies in front of the place where o → z reaches L. Otherwise the laps 10 to 15 would lie on L. If S is the line behind R in the chain, then by (n) R[9], R[15], S[6], S[9] lie in this order. So the places R[9] move on with each step, and there are only finitely many of these lines. And L itself is the last line of the chain, if it occurs, since z follows it for more than 25 laps. (`Gates/RuleD.lean`, `End.exists`.)

*25 laps fix the price.* Let z follow N for 25 laps. We compare z with N⁺. Let R ≠ N be a line of the chain of N⁺. Then N⁺ follows R for 15 laps, so by (r) it leaves the path to R⁺ in front of N[6]. z and N⁺ agree through N[25]. So z leaves X, and all these lines, where N⁺ does. By (2.1) they are the first lines of the chain of z, too, with the same gates.
* *N is in the chain of N⁺.* Then it is the last line there, and its gate is reached. N is the next line (or the first one) for z, too, since all conditions are the same. z follows it for 25 laps. So the chain of z stops there, and the gate is reached. So the prices are equal.
* *N is not in the chain of N⁺.* Suppose that the prices differ. By (2.1) the chain of z goes on, to a line M, and the 15th lap of M ends behind the place where z and N⁺ separate, so behind N[25]. So M ≠ N, and M and N agree through N[15]. By (w) β_M is not in front of N[6]. But by (2.1) β_M is not behind the place where z leaves the last common line, or X. This lies in front of N[6]. Contradiction. (`Gates/LawsD.lean`, `value_freeze`.)

*The two ends of N have the same price.* Suppose first that they separate on X. Then N is the first line of the chain of N⁺, and the last one, and its gate is reached. So the price of N⁺ is the larger one of the departures of N⁺ and N⁻. For N⁻ take the same line in the other direction. This gives the same number.

Suppose now that they separate behind X. So they have the same departure. Take the longest common beginning of the two chains such that both ends leave all its lines at the same places. Let R′ be its last line, if there is one. Neither direction of N is a next line behind R′: both ends reach the gate at R′ or both do not, so condition 4 fails. And N is not a first line. If neither chain goes on, the prices are equal. Otherwise let R be the next line of at least one of the two chains. N⁺ and N⁻ leave the path to R⁺ at different places, since otherwise R would be the next line in both chains, and the common beginning would be longer. So β_N is the first one of these two places. Let N⁺ and N⁻ follow R for m and m′ laps, where we choose the direction of N such that m ≤ m′. So m′ ≥ 15. Let g be the gate at R.

* *(i) For the end N⁺ the only possible next line behind R is N, and for N⁻ it is N in the opposite direction.* Let N^ε be one of the two ends, and write N also for the line directed toward N^ε. Suppose that another directed line M is the next one behind R for N^ε, and let e be the place where N^ε leaves the path to R⁺. N^ε follows M for 15 laps, so M and N agree through M[15]. By (w) β_N is not in front of M[6], and by (n) this lies behind e. But β_N is not behind e. Contradiction.
* *(ii) m ≥ 6, and m′ ≤ m + 9. So if m < 15, then m′ < 25.* N contains at most five laps of R. Since m′ ≥ 15, m = 0 is impossible: by the tool N would contain the laps 6 to m′. If m ≥ 1 and m′ ≥ m + 6, N contains the laps m + 5 to m′. So m′ ≤ m + 9, and m ≥ 6.
* *(iii) If m < 15, the chain of N⁺ stops with R′, or it is empty if there is no R′.* Suppose that it goes on to M. M is not R, and it is not N, see above. If M[15] is not behind β_N, N⁻ follows M for 15 laps, too, and M would be the next line for N⁻. But this is R. So M[15] lies behind β_N. M and N⁺ agree through M[15], so by (w) β_N is not in front of M[6]. By (ii) it is not in front of R[6]. So M and R agree through M[6] and R[6], against (r).

Now count the gates that are reached behind the common beginning.
* *m < 15.* For N⁺ there is none, by (iii). By (ii) m′ < 25. If m′ ≥ g, then N⁻ reaches the gate at R, and N, directed toward N⁻, is its next line by condition 4. There it reaches the gate again, and the chain stops. These are two gates. If m′ < g, the gate at R is not reached, N is not the next line, and by (i) the chain stops. There is none.
* *m ≥ 15, and both reach the gate at R or both do not.* Then R is in both chains, N is not the next line for either, and both chains stop.
* *m ≥ 15, and m < g ≤ m′.* Then R is in both chains. N⁻ reaches the gate at R. N is not its next line, since N⁺ follows R for 15 laps. So its chain stops. N⁺ does not reach the gate at R, but N is its next line, and there it reaches the gate. So for both there is one.

So for both ends the numbers of reached gates are both even or both odd. If they are even, both prices are departures, and equal. If they are odd, both chains have the same first line. This is clear if there is a common beginning. Otherwise R is the first line and g = 25. Then m < 15 gives m′ < g and no reached gate at all, and for m ≥ 15 the line R is the first one in both chains. So the prices are equal. ∎ (`Gates/LawsD.lean`, `value_ends`.)

### The ends of a line

**(8.14)** *Which points run out to an end.* Let U be the lap of a directed line L, and let A U⁶ B be a preferred word, read from a point s, that contains six laps of L. Let v₀ be the lap boundary on L where the part A ends, and v_j = v₀ Uʲ. By crossing over, A Uʲ B is preferred for every j ≥ 6, and it leads from s to the point v_j B. These words have different lengths, so the points are different. **The points v_j B, j = 6, 7, …, run out to L⁺, and in the same way the points v_{−j} A⁻¹ to L⁻.**

*For every point a the path from a to v_j B has the form Q U^{j−i} B for all large j, with a word Q and a number i that do not depend on j.* So the paths a → v_j B agree on longer and longer beginnings, and we get the path a → L⁺, which from some place on runs along L.

*Proof.* Let l be larger than the length of s → a. For j ≥ l + 12 use (6) on the path s → v_j B at the six copies of U with the numbers l to l + 5, with the third point a. s → a is too short to show copy l. So a → v_j B ends with copy l + 5 and everything behind it. So all these paths contain the six copies with the numbers l + 5 to l + 10, at the same place. By crossing over they agree up to the end of these copies. Call this beginning Q, and put i = l + 10. ∎

If we start with another word A₁ U⁶ B₁ in place of A U⁶ B, we get the same paths to the ends. For a path a → v_j B and the corresponding path for B₁ contain the same laps of L far out, and agree up to there.

*Two ends.* The path from v_{−i} A⁻¹ to v_j B is A U^{i+j} B. So the path L⁻ → L⁺ is the line. Now let L⁺ and M⁺ be ends of two different lines, and a a point. *For all points x far enough out toward L⁺ and y far enough out toward M⁺ the paths x → y have a middle part in common, which begins on L and ends on M.* So there is a path L⁺ → M⁺.

*Proof.* The paths a → L⁺ and a → M⁺ have only a finite part in common, since otherwise L and M would have marks in common. Choose eleven laps of M, one directly behind the other, on a → M⁺ behind this part. a → y contains them, and a → x does not show the first one. So by (6) at the first six of them x → y contains the last six of them, and everything that follows on a → y. So there is a mark of M that lies on all these paths x → y, and from it on they run along M, up to the last piece near y. In the same way there is a mark of L that lies on all of them, and in front of it they run along L. The mark of L begins first. Otherwise it would lie behind the beginning of the mark of M, so on a → y. But x → a contains it, too, in the same direction, against (O). Now compare x → y with x′ → y′. x → y and x → y′ have the same start, so they agree up to the end of the mark of M. x → y′ and x′ → y′ have the same end, so they agree from the beginning of the mark of L on. So all of them agree from the beginning of the first mark to the end of the second one. ∎ (`Frame/Burnside/Paths/Lines.lean`, `cross_pow`, `back`, `IsRay`.)

### The size of n

The mark has six laps, and the gates are 25, 15, 20. They satisfy the conditions that (8.13) and the choice of t in (8.9) need: 6 + 9 ≤ 15, 15 + 9 ≤ 25 and 25 ≥ 3 · 6 + 7. We write F for the highest gate. Then the following three conditions on F and n are enough for the facts (8.1) to (8.14) and for the five statements. We do not claim that they are necessary. (`Frame/ReadingModel.lean`, `Room`.)

* *2F + 43 ≤ n.* In the numbers of this text it says F + 4 + 9 + 9 ≤ h + 1. Two points that are not short for each other have prices at least h + 1 apart. Two readings on the way may have an error of 9 each. What is left must still be enough to see F laps, by (8.3) (c).
* *5(F + 12) < 2n.* This is the condition for the choice of t in (8.9). (`Frame/Bend.lean`, `Bend.straight`.)
* *F ≤ 32,* that is F + 4 ≤ 4 · 9. Lean uses this for the rows of turns in (8.5).

For F = 25 the first two conditions are 93 ≤ n and 185 < 2n. Each of them says exactly n ≥ 93. (`Gates/ModelD.lean`, `room_six`.) The sections before use the size of n in these places:

| place | what is used | at h = 46 |
| --- | --- | --- |
| (3.2) | (h + 1) − 9 ≥ 38, so equal prices by (8.4) | 38 |
| (4.2), (5.3), (6.5) | X, or the turned line, has at least h − 12 laps on a → c | 34 |
| (5.3) | c leaves the light line at least n − (h + 9) − 18 ≥ 10 laps behind b | 20 |
| (5.4) | 2 · 28 + 2 · 9 + 18 < n | 92 < 93 |
| (6.4) | 3 · 28 + 2 · 4 < n | 92 < 93 |
| (6.6), *arms* | (h + 1) − 9 − 28 ≥ 10 | 10 |
| (6.7) | 9 + 18 < h + 1, and c″ keeps at least 15 laps | 27 < 47, and 16 |

### Some exact definitions

These definitions make sections 1 and 2 precise, and they are the ones of the Lean files. The points that run out to an end are described in (8.14).

* *Current laps.* In the Lean files `Cur` means only that the lap has the rank that is being killed. That U⁶ occurs in a preferred word is added in `Good`, when a line is built. A current lap in this text has both properties. (`Frame/Burnside/Induction/Step.lean`, `ranks`, and `Frame/Burnside/Reading/Lines.lean`, `Good`.)
* *Departure.* Number the vertices of X by integers, in the direction away from o, such that the multiples of r(X) are lap boundaries. Let e be the number of the vertex where o → z leaves X or ends. It may be negative. Then D_X(z) is e / r(X), rounded up. For the line Y take the path to its deciding end. (`Frame/SceneReadings.lean`, `raw`, `sight`.)
* *Deciding end.* By (6) both U and U⁻¹ have the property `Deep` that the Lean files use for looking along a line. `StrongPos` makes one fixed choice between the two. The back end of the chosen direction is the deciding end. (`Frame/Burnside/Reading/Lines.lean`, `StrongPos`.)
* *Following a line.* R[k] is the end of lap k of R on the path from o to R⁺, where lap 1 begins at the first lap boundary on the run. "z follows R for k laps" means: o → z and the paths from o to all points far enough out toward R⁺ agree up to R[k]. (`Frame/Burnside/Clock/Agreement.lean`.)
* *Turn.* Let q be a lap boundary on X and U its lap. The turn multiplies each point from the left with q Uⁿ q⁻¹, or with the inverse of this. (`Frame/Burnside/Reading/Rotation.lean`, `Raw.turn`.)

## 9. Why the theorem follows

**The start.** In G₀ the preferred words are the reduced words. They have all properties of section 1, and the rules (6), (3), (O) and (C) hold for all laps, as explained there. The property of the powers is proved for G₀ in (8.9). (`Frame/FirstFrame.lean`, `first_framed`, `Frame/TowerD.lean`, `first_three`, `Frame/AllLaps.lean`, `initial`, `Frame/Covered.lean`, `initial_covered`.)

**The step.** We prove by induction that each stage has all of this: the preferred words with crossing over, the four rules, and the property (8.9) of the powers. Let this be so at a stage that has a current lap. Let W be a later lap.
* *(6) for W.* A word that is preferred at the next stage is preferred now, too. So if W⁶ occurs in no preferred word now, nothing has to be shown. Otherwise the periodic word … W W W … has no run with 15 laps (section 5), or a longest run with 15 to 24 laps (6.1 to 6.5, and 6.10), or a run with 25 laps or more (section 7). Runs may go across the boundary between two copies of W. In each case (6) holds for W at the next stage. W was any later lap. So now (6) is proved for all later laps at the next stage. So by (8.8) the next group has preferred words with all the properties of section 1, and then by (8.9) the property of the powers.
* *(3) for W,* if W⁶ occurs in a preferred word of the next stage. This is (6.8) or section 7.
* *(O) and (C) for W* are (3.2).

(`Step/Pieces.lean`, `laps_of`, `three_of`, `steps_of`, and `Frame/TowerD.lean`, `next`.) So we get a sequence of groups G₀, G₁, G₂, …, and all of this holds for each of them. If there is a current lap at stage i, all remaining laps are longer than i. If there is none, no sixth power of a remaining lap occurs, as explained in section 1. So by the property of the powers gⁿ = 1 holds for every element g already. The group and the preferred words do not change any more, and for the later stages nothing has to be proved: the four rules speak of fewer laps, and the property of the powers of no element at all.

**Every n-th power dies.** Each G_{i+1} is a quotient of G_i. We show that for each word w there is a stage at which wⁿ = 1.

1. *For each fixed word, the preferred word of its element stops changing.* This is an induction on the number of letters. The empty word and the words with one letter never change by (8.10), since they contain no eighth power. For a longer word take its first letter and the rest. Let p and q be their preferred words, and suppose that they do not change any more from some stage on. Let i be any stage behind this one that is also larger than the lengths of p and q, and suppose that the preferred word of the product changes from stage i to stage i + 1. By (8.10) it contains U⁸ for a remaining lap U, and |U| > i. By (6) at the six laps in the middle p contains the first lap U, or q contains the last one. So p or q is longer than i. Contradiction. (`Frame/Limit121.lean`, `stable`.)
2. *If wⁿ ≠ 1 at stage i, then the preferred word of w⁸ is longer than i.* Let g be the element of w. By (8.9) g = a Uᵐ a⁻¹ with a remaining lap U such that U⁶ occurs in a preferred word. So there is a current lap, and |U| > i. There are fixed words P and T and a number c such that the element a U^{c+k} a⁻¹ has the preferred word P Uᵏ T, for every k ≥ 6. (Let A U⁶ B be a preferred word. Then A Uᴺ B is preferred for every N ≥ 6. Write its element as the product of A Uᴺ a⁻¹ and a B, and apply (6) at the copies 6 to 11 of U. If N is large, the preferred word of a B, which does not depend on N, is too short to contain copy 11 and everything behind it. So the preferred word of the first factor has the form A U⁶ T, where T stands for the element U^{N−6} a⁻¹. In the same way, read from the other end, there is a preferred word P U⁶ B, where P stands for a U^{N−6}. Here N is chosen so large that both arguments work. Now crossing over gives P Uᵏ T, with c = 2(N − 6).) Take j so large that jm ≥ c + 6, and put k = jm − c. Then the preferred word of gʲ is P Uᵏ T, and the one of gʲ⁺⁸ is P U^{k+8m} T. Write T = Uˢ T′, where T′ does not begin with U. Now apply (6) to gʲ⁺⁸ = gʲ · g⁸, at the six copies of U with the numbers k + s + 2 to k + s + 7 in P U^{k+8m+s} T′. T′ does not begin with U. So the preferred word P U^{k+s} T′ of gʲ does not show copy number k + s + 1, and so not copy number k + s + 2 either. So the preferred word of g⁸ contains copy number k + s + 7 and everything behind it. So it is longer than |U|, and longer than i. (`Frame/Burnside/Induction/Stride.lean`, `middle`, and `Frame/Burnside/Induction/Limit.lean`, `long_power`.)
3. By 1 the preferred word of w⁸ stops changing. So its length is bounded, and by 2 we have wⁿ = 1 at all late stages. (`Frame/Limit121.lean`, `power`.)

Say that two words are related if they are equal in some G_i. Then they are equal in all later groups as well. So this is an equivalence relation that is compatible with products. It contains the cancellation of inverse letters, and wⁿ = 1 for every word w. B(2, n) is given by the smallest relation of this kind. So two words that are equal in B(2, n) are equal in some G_i. (`Frame/Limit121.lean`, `congruence`, `reflect`.)

**Infinitely many elements.** Take the beginnings of the Thue–Morse sequence, written with the letters x and y. By (8.12) (a) these words contain no cube UUU. So by (8.10) each of them is its own preferred word at every stage. Two of them with different lengths are therefore different in every G_i, and so in B(2, n). So B(2, n) is infinite. ∎ (`Frame/Limit121.lean`, `separate`, `Frame/Burnside/Basis/ThueMorse.lean`, `tm_no_cube`, and `Assembly/Join93.lean`, `burnside93`.)

For m ≥ 2 generators use that B(m, n) maps onto B(2, n) (`InfiniteBurnside/Join.lean`, `inf_of`).

### Where the Lean proof goes another way

The Lean proof follows this text. In some places it takes a shorter path, or one that is easier to check. The first two lines of the table are only about the way in which gates and prices are written down.

| here | in Lean |
| --- | --- |
| The gates 25, 15, 20 | `Gates/TernaryD.lean` has the numbers 31, 25, 19 for t_i < t_{i+1}, equality, t_i > t_{i+1}. `amended` in `Gates/WordD.lean` interchanges 25 and 19, and `three` in `Gates/CountD.lean` turns 31, 19, 25 into 25, 15, 20. |
| The price, an integer number of laps | `Gates.value` works with a code for the departure that keeps its letters. `Policy.lap` in `Frame/PhaseGrid.lean` turns it into the price here. Short points are defined with 20100 times the price and the bound 10050 · n. |
| (4.2), 1, in the medium runs | Here the tool, so rule (3), gives the part from lap 10 of B₁ on. Lean uses only the part from lap 11 on, and for this rule (6) is enough. If o lies on the side of b, the place where b leaves X uses (O) as here. |
| (5.3), 2 | The path to the front end of T is cut at its back end. If it reached all of M₃, a lap of M₂ and M₃ would lie on T. |
| (6.3) | From each side it is used only that the path to c shows the first lap of B\*, counted from that side, and not the eleventh. The cases α ≥ 6 and α ≤ 5 are treated together. |
| (6.1), 2 | Another proof of the same comparison of gates. The case that B₁ is numbered from another place is a lemma of its own. |
| (6.4) | The line Y need not lie in the strip there, see the last line of this table. If the departures of a and b on it are at most 18 apart, one point serves both X and Z. Otherwise Y has 15 laps on a → b, and the places where the paths reach Y are compared with the help of (O). |
| (6.5) | The two cases for T are treated together. Not all of the last 15 laps of T on a → c lie on a → b. So T itself takes the place of the line N, and it is compared with the line N′ from the right, as in (6.3). |
| (6.10), 5 | (a) and (b) are one statement about all points t, also those far out on a line. |
| (6.10), 8 | It is not distinguished whether b → c shows a lap of B\*. The two places where the sixth lap of J lies are compared directly. |
| Left and right lines, (6.9) | Put g = 15 for the short runs and g = 25 for the medium ones. A line is left if g whole laps of it, one behind the other, lie on a → b and the first of them begins with the strip or before. Right is the mirror image. For every other visible line the departures of a and b are at most g + 3 apart, that is 18 or 28, and only this is used in (5.3), (5.4), (6.4) and (6.5). The order left, inside, right is not stated. The row is followed turn by turn, which gives the same list of cases. |
