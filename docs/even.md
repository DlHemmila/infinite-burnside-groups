# The even half: multiples of 8 from 240

This page is a guide to the Lean proof in `InfiniteBurnside/Even`. It explains the steps and names the main files in which each of them is proved. Many estimates are only stated here. Their proofs are in the files. The last part shows how this half gives, together with the odd half, every even exponent from 366 on.

File names without a folder, such as `Runs.lean`, refer to `InfiniteBurnside/Even`.

## What is proved

The **free Burnside group** B(m, n) has m generators, and its only relations are wⁿ = 1 for every product w of generators and their inverses. Burnside asked in 1902 whether such a group must be finite. The number n is the **exponent**.

> **Theorem.** If n is a multiple of 8 and n ≥ 240, then B(2, n) is infinite.

```lean
theorem EB.infinite_free_burnside {n : ℕ} (hn : 239 < n) (d : 8 ∣ n) :
    Infinite (FreeGroup Bool ⧸ Subgroup.normalClosure {x : FreeGroup Bool | ∃ w, x = w ^ n})
```

It is in `Result.lean`. `Bool` has two elements, so `FreeGroup Bool` is the free group on two generators. More generators are treated at the end of this page.

## The idea

Adding all relations wⁿ = 1 at once is hopeless to follow, so we add them in stages. We start with the free group, where no relations hold, and in each stage we kill the n-th powers of the *simplest* periodic motions that are still left, those that contain no long repetition of a shorter one. At every stage each pair of group elements is joined by one chosen path. The chosen paths obey two comparison rules, exchange and fork. We also carry along two rules about the elements that preserve a line, and the existence of axes. The main work is to show that the quotient has chosen paths with the same rules, with the same constants. Then the process never breaks down. In the limit every n-th power is trivial, while infinitely many elements that were different at the start are still different.

## The numbers

All lengths along a periodic path are measured in **laps**, where a lap is one period. A **run** is a stretch of a path along a line. A **turn** is n laps.

| laps | role |
| ---: | --- |
| 6 | an element that fixes six laps of a line fixes the whole line |
| 7 | two paths that share seven laps can be exchanged |
| 15 | length of a *block*, the piece along which a path can be controlled when it forks |
| 27, 39 | the two ordinary *gates* of the clock |
| 46 | the third gate, and the length of a run on the common final path that always fixes the reading |
| 59¾ | above this distance, one line hides what lies behind it |
| n/2 | half a turn |

Write T for the hiding distance. Half a turn must be longer than twice this distance, so 2T < n/2. This gives 239 < n, the hypothesis in the Lean files. Step 8 gives the other numerical condition on the size of n.

## The proof, step by step

### 1. Paths, lines, and the rules

*`Seg.lean`, `PathSys.lean`*

A stage is a group G acting on a graph. For any two elements a, b of G there is a chosen finite path P(a, b). The choice is respected by the action of G, and P(b, a) is P(a, b) read backwards. The path P(a, b) is empty exactly if a = b, and only finitely many elements of G fix a given vertex of the graph. This is a **path system**.

A **line** is a path that is infinite in both directions, is shifted along itself by some element of G, and has all its finite pieces on chosen paths. Its shortest shift is its lap. A **block** is a piece of at least 15 laps. (In the Lean files the predicate `Blk` stands for a piece of at least seven laps, as it is used for the exchange.) The four rules are collected in `Rules`.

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

So positions are corrected to **readings**. Here z is a group element or an end of a current line other than X. Look at the common final part of the two paths from the ends of X to z. A **signal** of z is a run there of at least 27 laps along a current line U different from X. It starts where it cannot be extended backwards. We say that z *sees* U there. The end towards which z follows U is its *front end*. The other is its *back end*.

*The exact rule* (`Sigs.lean`). Take the signals in order of their starts. Each has a **gate**, a number of laps. We say that z *passes* the signal if it follows the line at least that far.

* A signal on U is **overhanging** if an earlier signal with a longer lap still runs through the first eight laps of U. Its gate is 46.
* Otherwise count the earlier signals with the same lap length as U that are not overhanging. Count only those after the last signal with a longer lap. Call the count c. The gate is 27 if term c of the **Thue–Morse sequence** 0110 1001 1001 0110 … is 0, and 39 if it is 1. The numbering starts with c = 0. Term c is the parity of the number of ones in the binary form of c.
* To find the **value** of a line V on X, look for signals that both ends of V see at the same place and in the same direction. Keep those that at least one end passes. If there are any, V takes the value of the last of them. Otherwise take the mean of the positions of the two ends of V.
* The reading of z is the value of the last signal it passes. If it passes none, its reading is its position.

This rule works backwards. The two ends of V cannot both see V itself in the same direction. Each step goes to a strictly earlier start (`no_back`, `Fr.pb` in `Both.lean`). We call the list of signals used in finding the reading the **trace**.

Both ends of every current line other than X have the same reading on X (`both` in `Both.lean`). And if the common final part follows such a line for 46 laps, z has the reading of that line (`long'` in `Long.lean`). Indeed, this passes any gate. Take any later signal. The path to its back end can lose at most 19 of those laps. That leaves enough to see the first signal, and the front end passes it. So the later signals all inherit its value.

Why the gates follow the Thue–Morse sequence becomes clear in the next step. Step 7 uses the fact that a longer lap resets the count. When c = 0 the first bit is 0, so a signal without an overhang gets the lower gate.

### 6. Seven laps fix a reading

*`Win.lean`, `Strong.lean`, `Gate.lean`, `Window.lean`*

> **Window lemma.** Let X be a current line, and let two paths from the same end of X lead to targets other than the two ends of X. If the paths run together until they have followed a later line for 55/8 laps, then their targets have the same reading on X.

Call the shared stretch of the later line the **window**. If the later line contains a long enough run of a current line, that run fixes the reading by itself. At the other extreme, the later line contains no whole signal. One then has to deal with the signals that started before the paths entered it. In between, the same signals return with every lap of the later line. Different readings would make the gates repeat in a way in which the Thue–Morse sequence never repeats.

*The exact form.* Let Y be the later line with lap length R, and let w be the place where the common piece of Y begins. A **marker** is a piece of Y that consists of a given number of laps of a current line Z and cannot be extended backwards. Let r be the lap length of Z. Markers return with every lap of Y, so some marker of the chosen kind starts at a place σ with w < σ ≤ w + R. We can choose as follows (`KK` in `Window.lean`).

| what Y contains | marker | the reading is fixed after |
| --- | --- | --- |
| 46 laps of some current line | 46 laps of it | (σ − w) + R + 46r |
| no such run, but 27 laps of some current line | 27 laps, with r as large as possible | (σ − w) + 5R + 15r |
| no 27 laps of a current line | 15 laps | (σ − w) + 4R + 15r |

If N laps of Z lie on Y, then (N − 7)r < R by step 3. So r is less than R/39, R/20 and R/8 in the three cases. Each length in the table is strictly less than 55/8 laps of Y (`KK.bound`).

In the middle case call a run of at least 27 laps with the largest lap length r a **big piece**. Take the whole run, from its first edge to its last. Let p be the number of starts of big pieces in one lap of Y (`Str`, `Big` and `Kn` in `Strong.lean`).

Suppose the readings differ. Look at the big pieces starting from σ + R through σ + 3R. None is overhanging. Each must have fewer than 39 laps, and its gate must obey the following test (`gate_iff` in `Window.lean`).

> The gate is 39 exactly when the path to the back end of **some** later signal follows the line of the big piece for 39 laps from its start.

Here is why the test works. If the piece itself lasts that long, both targets pass it. Consider a later signal whose back end leaves the piece early. Its start must lie within one lap of Y after the start of the piece (`Zone.reach`). So its lap length is at most r. The loss is then at most 12 laps (`lag` in `Signal.lean`). This leaves the 27 laps needed to see the piece. So both readings would be fixed.

For a shorter piece with the lower gate, both targets pass it. A trace could skip it only by way of a later signal whose back end sees too little of it. Suppose one later signal has a back end that extends the big piece to 39 laps, while another cuts it short before 27 laps. The shortening signal lies between the big piece and the extending signal. Its lap is shorter than both of theirs, and the big piece still covers its first eight laps (`several`). So its gate is 46. It cannot pass this gate, since a run of 46 laps here would already fix both readings by step 5 (`Zone.lock` in `Window.lean`). A second application of the same three-signal argument shows that no later signal can bring it into the trace (`harmless`, both in `Gate.lean`). With the higher gate, if no back end extends the run that far, both traces go back to the same last earlier pass, or to the same position. This proves the test.

The test gives the same answer one lap of Y later. It suffices to test signals starting within the next lap (`Zone.test`). Shift the piece and the later signal together. This also shifts the end of X from which we look. Exchange on seven common laps compares the paths from the two starting points to the same shifted back end. Shifting back gives the converse (`bk_per`, `back39_per` in `Gate.lean`, `gate_per` in `Window.lean`).

From the start of one big piece to the next the count c goes up by one. So p + 1 consecutive terms of the Thue–Morse sequence would agree with the terms p places later. By a classical theorem of Thue, proved in `ThueMorse.lean`, this never happens.

Since 55/8 < 7, the window is shorter than the 7 laps in the exchange rule. This is why the exchange rule can reproduce itself.

### 7. Distances and full turns

*`Move.lean`, `Trans.lean`, `Origin.lean`, `Leaving.lean`, `Witness.lean`, `Proj.lean`, `Read.lean`, `Rot.lean`*

Choose a suitable origin on each line. Round each reading to the nearest half lap. In an exact tie keep the quarter lap between (`rq` in `Read.lean`). This respects the symmetries. Each reading moves by strictly less than a quarter lap.

From now on the objects are the elements of G and the current lines. A reading on X is used only for objects different from X. We also call it the **projection** on X. Write d_X(a, b) for the distance of the readings of a and b on X. The structure `Rot` takes its units and bounds from `RotParams`. Here it counts in quarter laps, so half a turn counts as 2n. Besides the bound on n it says how readings and full turns behave under the action of G. It contains three estimates. In the first two, U and X are different current lines and z is different from both. In the third, U is different from a and b.

* **Strong projection.** If d_U(X, z) is more than T laps, then z and U have the same reading on X. So U hides what lies behind it.
* **Weak projection.** If d_U(X, z) is more than 30¼ laps, then z and U have readings on X that differ by at most 19¼ laps.
* **Finiteness.** For given a and b only finitely many lines U have d_U(a, b) above the hiding distance.

*Directional projection.* Suppose d_U(X, z) exceeds the hiding distance T. Orient U so that the reading of z is ahead of that of X. If z is a line, take either end. The rounded readings are at least 60 laps apart. So before rounding the difference is strictly greater than 59½ laps (`rq_far`, `pp_ps` in `Read.lean`).

Let r be the lap length of U in edges. The path from the negative end of U to z leaves U at a place L, counted in edges. The paths from the two ends of X towards the positive end of U enter U at two places. Let s be the later place and a the end of X that enters there.

The interval from s to L is the part of U that both paths from the ends of X to z are forced to follow. We estimate its length twice. The ordinary estimates give 36 laps. If the exit lemma below applies at either end, the better estimate forces at least 46 laps.

Before rounding, the reading of z can be ahead of L/r by at most 11½ + 1/(2r) laps. The reading of X can be behind s/r by at most the same amount (`vv_near` in `Origin.lean`). Hence L − s > 36½r − 1. Since the number of edges is an integer, this gives at least 36 laps. By exchange the paths from both ends of X to z follow U together from s to L. A run of this length alone need not fix the reading.

The same calculation explains the weak estimate. A rounded distance above 30¼ laps gives more than 30 laps before rounding. So L − s > 7r − 1, enough for seven full laps. By exchange, z and the positive end of U have the same position on X (`far_W` in `Read.lean`). Each unrounded reading differs from that position by at most 9½ laps (`rd_near` in `Long.lean`). After rounding the difference is strictly less than 19½ laps, hence at most 19¼ (`pp_pw` in `Read.lean`).

> **Exit lemma** (`exit_L`, `exit_R` in `Leaving.lean`). On the path from the negative end of U to z, suppose a run of at least 27 laps of another current line V contains the last eight laps of U before L. Then the unrounded reading of z is at most L/r + 2 + 1/(2r). For the reverse bound, take the path that enters U at s. If such a run covers the first eight laps of U after s, the unrounded reading of X is at least s/r − 2 − 1/(2r).

This is as good as the bound for the position itself. To see why, recall that a reading is the position or the mean of two positions. In the latter case they are the positions of the ends of a signal, and the front end has the position of z (`rd_ini` in `Both.lean`). If the mean were too far ahead, the path to the back end would stay on U beyond L. The two paths to the ends of the signal would split at L. If the signal is on V itself, exchange on the eight shared laps puts the back end too far back for this to happen.

For a signal on a different line, step 3 gives the key comparison. V shares eight laps of U before L, so its lap is longer than that of U. Fewer than eight of its own laps lie before L. More than 19 therefore lie after L. If the signal starts by L, fewer than seven of its laps precede the split (`after_a` in `After.lean`). The two lines would share a whole block after L. If the signal starts after L, its first 27 laps cannot end before the run of V ends, since otherwise V would contain a whole signal of a different current line. Thus the path to its front end contains the whole run of V. The fork estimate at the split then requires at least eight laps of V before L (`after_s`). Both cases are impossible.

*The new idea is directional.* The key is that a short run forces large errors at both ends of the measurement. These errors give information about the paths that we can use to fix the reading. Suppose the run has fewer than 46 laps. It has at most 46r − 1 edges. The extra half edge at each end uses up the one edge we saved. With the exit lemma at one end and the ordinary bound at the other, the difference would be at most 46 + 2 + 11½ = 59½ laps. This contradicts the strict inequality before rounding.

Thus the reading of z must lie above the upper bound for its position, and the reading of a below the lower bound for its position. Each error gives a **witness**, a signal whose two end positions have that reading as their mean. The paths to its two ends split exactly where the path leaves U (`wit`, `wit_dif` in `Witness.lean`). At the entrance we read U backwards.

*The entrance resets the gate.* An overhang at s would cover the first eight laps of U. Exchange would put it on the path from a to the positive end of U, where the reverse exit lemma rules it out. So the gate is at most 39. If the run lasts that long, z passes it.

Suppose it is shorter. The unrounded reading of a on U must then be more than 9 + 1/(2r) laps behind s/r. Otherwise, using at most 39r − 1 edges and the ordinary bound at L, the difference would be at most 39 + 9 + 11½ = 59½ laps.

Read the path from the positive end of U back to a. The witness V on this path has a longer lap than U (`enter` in `Witness.lean`). Indeed, the mean is more than seven laps beyond the bound for the front end. The two end positions therefore differ by more than fourteen laps. The position bounds of step 4 allow two laps and half an edge at each end (`bt_bd` in `Common.lean`). After subtracting these two allowances, the path between the ends of V must follow U for more than 14r − 4r − 1 = 10r − 1 edges, hence for at least eight laps of U. This path is V itself. By step 3 its lap must be longer than r.

Now take any earlier signal with lap length r on the common path from X to z. Its first 27 laps end less than 15 laps of U beyond s, by step 3, and therefore before L. Exchange lets us read these 27 laps backwards on the path from the positive end of U to a. On this reversed path the 27 laps of V end before those of the earlier signal. Otherwise the path to the front end of V would contain all of the other 27 laps. The fork estimate `after_s` would put at least eight of them before the split at s. Two different lines of lap length r cannot share that much.

Read forwards again. The comparison just proved says that the 27-lap piece of V starts strictly after the start of the earlier signal. It starts before s, since it cannot lie wholly on U. It ends by L, since it cannot contain the whole run of U. Exchange therefore puts it on the common path to z. Extend the piece backwards there to find the start of its signal. This start is still after the earlier start, since otherwise V would contain a block of the earlier line. Thus between every earlier signal of lap length r and U there is a signal with a longer lap. The count is zero, the gate is 27, and z passes it.

*The shield at the exit.* One argument works for all runs with 36 to 45 complete laps. Take the witness W at L. Its run starts after s, since otherwise W would share a whole block with U. Its first 27 laps end beyond L. Exchange puts them on the common path from X to z. Even after extending the run backwards, its signal starts after U. It cannot be X itself, since the common part of the paths from opposite ends of X contains no seven laps of X (`not_self` in `Witness.lean`).

We know that the paths from the negative end of U to the two ends of W split at L. But the clock whose reading we want to determine is the clock on X. We must therefore prove that the split is still at L when seen from X. The path to its front end leaves U at L with z. The path to its back end follows at least the first eight laps of U from s (`lag` in `Signal.lean`). Exchange on seven of them with the path from the negative end of U to that back end shows that it stays on U beyond L. So the split is exactly at L.

Both ends of W therefore see U, and the front end passes it. This also holds for any signal after W. The splits occur in the order of the signals (`Branch.ordered` in `Gate.lean`).

Now take any signal J between U and W. Since U runs up to the split of W, the three-signal lemma `several` applies. The lap of J is shorter than those of U and W. The first eight laps of J lie on U, so its gate is 46. The back end of W sees fewer than 15 laps of J. If z followed J for 46 laps, this back end would see at least 27 (`back_sees` in `Long.lean`). Thus z cannot pass J.

Nor can W or any later signal take its value from J. That would require its back end to follow J for all 46 laps (`pb_gate` in `Gate.lean`). We have ruled this out for W. For a signal after W, its back path would have to split from the path to z before finishing those laps. Then J would still be running at that split. Apply `several` again, this time to J, W and the later signal. It would make the lap of W shorter than that of J, a contradiction.

Thus W shields the value of U. W takes that value. Each later signal takes it either from U or from a signal already treated, starting with W (`inh_rd` in `Both.lean`). The last signal passed by z is U, W or one after W. This proves strong projection (`far_half`, `far_S` in `Proj.lean`). For runs of at least 46 laps step 5 already gives the result.

The ordinary estimates also give a run between any two objects above the hiding distance (`long_run` in `Read.lean`). The fork proof uses a stronger form that also specifies how the paths enter and leave the run (`runs` in `Lift.lean`).

*Full turns.* Choose an element that shifts X by one lap. Its n-th power is the **full turn** about X in this direction. By the powers rule it does not depend on the choice. Let D be the subgroup generated by the full turns about all current lines. The next stage is the quotient G/D.

### 8. What the full turns do

*`Rot.lean`, `Peaks.lean`, `Kernel.lean`, `Chain.lean`, `Free.lean`*

Let a and b be elements of G or current lines. The pair (a, b) is **tight** if no distance d_X(a, b) is more than half a turn. Here X runs through the current lines other than a and b. Such a line with exactly half a turn is a **tie** of the pair.

By full turns about suitable lines every pair can be made tight. To see why this ends, give the pair an **energy**. Sum max(0, d_X(a, b) − 90 laps) over the same lines X. Only finitely many terms are nonzero. Count the sum in quarter laps to get a whole number.

The cutoff is the sum of the two distance thresholds in step 7, T + 30¼. A suitable full turn about a line with more than half a turn lowers the energy. The estimate uses T + 2 · 90 < n (`orb_lt` in `Kernel.lean`). At n = 240 there is only half a lap to spare in 2T < n/2 and only a quarter lap in the energy inequality.

Two ways to lower the energy can always be joined without passing a higher level. This gives two conclusions (`Kernel.lean`).

* Two tight pairs with the same image in the quotient differ, after moving one of them by an element of D, only by turns at ties, where both directions are equally long.
* The only elements of D that preserve a current line X are the full turns about X itself and their powers, and no element of D other than 1 fixes a point.

It also follows that D contains no element of finite order except 1 (`Free.lean`).

### 9. The new paths

*`Joint.lean`, `Graph.lean`, `NewSys.lean`, `Lift.lean`, `Newline.lean`, `Newline2.lean`*

A **lift** of an element of G/D is a representative in G. To join two elements, choose lifts that form a tight pair. In short, the path of this pair is cut at its ties. Each tie becomes one new edge, and between two ties we keep what all the old paths there have in common.

In detail, let u and v be the two objects, elements of G or current lines.

* If u = v, the new path is empty.
* If the pair has a tie X, its new path is the path of (u, X), then a **crossing edge** for X, then the path of (X, v). The two parts are cut in the same way, until no ties are left. The crossing edge records the line X and the readings on its two sides modulo full turns. So it does not tell in which direction the half-turn was made.
* If u ≠ v and the pair has no tie, take the old paths from u to v, and if u or v is a line, those for both of its ends. If they have a common piece that contains seven laps of a line, the longest such piece is used. If u is a line, one more edge is added where the piece leaves it, and if v is a line, one where the piece enters it (`Mx` in `Joint.lean`, `jt` in `Graph.lean`).
* If u ≠ v, the pair has no tie, and there is no such common piece, the new path is a single **corner edge**.

Finally everything is taken modulo D. By step 8 the result does not depend on the lift. A path can change even if there is no tie. A nonempty path between two elements of G that contains no seven laps of any line becomes one corner edge.

A line of the new stage either contains a crossing edge in every lap, or comes from a later line of the old stage with a lap of the same length. So all current lines are gone.

### 10. The exchange rule survives

*`Reads.lean`, `Splice.lean`, `Exch.lean`*

Let two new paths share 7 laps of a line. If the shared piece contains a tie, the paths can be recombined there, because the two sides of a tie do not influence each other. If not, the piece comes from 7 laps of a later line, and we recombine the old paths there.

Take a current line on which the new pair has a distance of half a turn or more. Then, seen from one of the two sides, there is a run of at least 96 laps along this line (`runs_half` in `Lift.lean`). Indeed, before rounding the distance is more than 119½ laps. For a lap of r edges the estimate of step 7 gives more than 96½r − 1 edges.

The run ends at least two laps of the later line before the end of the shared piece (`early_or` in `Reads.lean`). The two targets in question have the same reading on the current line (`early_same`). There are two cases. If the run begins before the shared piece or at its start, this is the window lemma. If it begins inside the piece, a copy of the run starts one lap of the later line further on. The proof uses 61 laps of this copy after the paths leave the original line. These give both targets the same reading (`same_long`). So the new pair is tight again and has the expected ties.

### 11. The fork rule survives

*`Fork1.lean` to `Fork6.lean`, `Balance.lean`, `Flank.lean`, `Tighten.lean`*

If the block contains a crossing edge, it comes back with every lap. We can choose three of them in the gap of at least 4 laps. The middle one decides on which side the third point z lies (`Fork6.lean`). Otherwise choose a piece of exactly 15 laps in the block, suitably placed around the gap. This piece comes from 15 laps of a later line Y.

Count places in edges on the path from a to b. Let w be the beginning of the piece and R the lap length of Y. Take the marker of step 6. Let σ be its beginning and r the lap length of its line. For the first comparison we use only the first 15 laps of the marker.

Take a target q, either a point or an end of a current line. Say that q **reaches** c from the left if the path from a to q follows the path from a to b up to c. From the right we start at b and read backwards. Let σ + 15r ≤ c ≤ w + 7R. If q fails to reach c from the left, it reaches every place F ≥ c + 9R/8 from the right (`Lf.step` in `Fork3.lean`). The available length on the right is governed by 15 − 7 − 9/8 = 55/8 laps of Y. This is enough because the marked window of step 6 has integer length strictly less than 55R/8 edges.

On the left fix a **guard** E at the later of two places, the start of the gap and the end of the first 15 laps of the marker. The **reading place** D is the first place at or beyond E where the full window of step 6 has been read. Fix E′ and D′ in the same way, counting from b. There is room for 9/8 laps between the reading places. The guards are at least four laps apart, enough for the 31/8 laps needed for a line (`sides`). So every target reaches a reading place from its side. The larger space between the guards lets us treat both ends of a current line from a common side (`Lf.both`).

*Choosing a side.* Write ℓ for the length of the path from a to b. Write t for the last place q reaches from the left and t′ for the furthest place it reaches from the right, **both in coordinates from a**. Thus a smaller t′ means that the path from b follows the piece further. Put M = E + 2R. We say q is **seen well** from the left if it reaches D and either reaches M or fails to reach max(ℓ − M, D′) counting from b (`Dp`). The same test works for all three kinds of marker. Every target is seen well from at least one side (`deep_lr`).

*Why this suffices* (`Lf.rigid` in `Fork4.lean`). Suppose q reaches D. If q is an end of a current line, use that line when taking distances, and assume it is different from X. Suppose d_X(a, q) is at least half a turn on a current line X. Suppose X is not a tie before the piece and at least one of its ends fails to reach E from the left. If d_X(a, b) exceeds the hiding distance, step 7 gives a run of X on the path from a to b. A run starting at or before the piece is dealt with by the window lemma. A run continuing to the far end is ruled out by looking from b. The difficulty is a run inside the piece. It need only have 36 laps, so it can occur even in the middle case of the table in step 6.

The plan is to show that a target which leaves the run too early must be seen well from the other side. For this the path from b has to come back past two places, M and the reading place on the right. In coordinates from a these places are M and ℓ − D′. So the proof needs two inequalities. If q leaves by the end of this run, then

* t and t′ are both less than M,
* t′ ≤ ℓ − D′.

The first says that the path from a leaves before M, while the path from b comes back past M. The second gives the **reverse window**, the stretch needed to read from b. Together they say that q is not seen well from the left. Indeed, t < M and the path from b has reached both ℓ − M and D′ in its own coordinates.

For the first inequality, let v be the end of the run and u the lap length of X. The preceding copy of its last 15 laps gives v < E + R + 15u. Also 29u < R by step 3. Let h be the start of the run. One lap later a copy starts at h + R. Fork there or one edge after v, whichever comes later. This gives t′ ≤ max(h + R, v + 1) + 8u. Since v − h ≥ 36u, both t and t′ are less than M. When Y has a run long enough to fix a reading by itself, the window on the right is short enough that this already gives the second inequality.

*The reverse window in the middle case* (`Cx.lf2`, `Lf.revwin`). Use the same big piece and its translates on both sides. Let e be the last end of a copy strictly before the end of the 15 laps. This is where the first marker from the right starts. So the window from the right must reach back to e − 5R − 15r.

Take a copy inside the piece whose end is at least 12r beyond E. The run of X cannot continue past that end. Otherwise a fork against the end of X that left before E makes X share at least eight laps of the copy. Since u ≤ r by the choice of the big piece, the bound for two different lines in step 3 is 7u + r ≤ 8r. Sharing eight laps of the copy therefore makes the lines equal. This contradicts the choice of the end of the copy.

One fork at the next copy now suffices. If that copy starts at g, the preceding one ends before g + 7r by step 3. So q leaves before g + 7r, and the fork gives t′ ≤ g + 11r.

To choose the copy, start with the first one beginning at or after E. Its end is at least five laps of Y before e. If it is exactly five laps before e, the preceding copy ends at or beyond w + 8R. This is far enough beyond E to bound v by that end. Fork at the first copy starting at or after E. Otherwise bound v by the end of this first copy and fork at the next one.

In either case the copy used for the fork ends at or before e − 5R. It has at least 27 laps of its line, so g + 11r ≤ e − 5R − 15r. This gives the reverse window. The first inequality already takes the path from b back to its guard. So the path reaches D′.

Thus if q is seen well from the left, it follows the path past the end of the run. The run towards q now gives the full length forced by half a turn. If this longer run starts at or before the piece, the window lemma applies again. Otherwise one more fork makes the two paths follow enough of its translate to fix the reading as in step 10. This would make X a tie before the piece or put both ends at the guard, a contradiction. So d_X(a, b) is at most the hiding distance.

The files `Balance.lean`, `Flank.lean` and `Tighten.lean` use this to choose a lift of z that keeps everything on one side. It can be made tight on that side without losing the required part of the path (`Lf.keep`, `Cx.fork` in `Fork5.lean`).

### 12. Finite subgroups

*`Burn.lean`, `Circ.lean`, `Near.lean`, `Small.lean`, `SmallOrbits.lean`, `Sect.lean`, `Conj.lean`, `Line.lean`, `LapRot.lean`, `Section.lean`, `Inh1.lean` to `Inh3.lean`, `Closure.lean`, `Final.lean`*

For large odd n all finite subgroups are cyclic. For even n they need not be. Half-turns about different lines can commute, and new finite subgroups can appear when the quotient is taken. Lysenok described what stays under control. We carry along a version of his *Burnside structure* (`Brn` in `Burn.lean`). Here are its main parts.

* Every element of finite order has a *rank*. In the quotient it keeps the rank of a lift of finite order, if there is one. Otherwise it gets a new rank, higher than all earlier ones. Conjugate elements have the same rank.
* Some finite subgroups are called *complete*. A complete subgroup C has a homomorphism to the dihedral group of order 2n, the symmetry group of a regular n-gon. So C acts by rotations and reflections on a circle with n marks, and the rotation by one mark occurs. The elements of highest rank in C are exactly those that act as nontrivial rotations.
* Every nontrivial finite subgroup F is contained in a complete subgroup C whose rank is attained by an element of F.
* *Extension and conjugacy.* If conjugation by some x maps such an F into C, then an element of C has the same effect on F. If x normalizes F and x² lies in F, this element can be chosen with the same square as x. If C and C′ are complete of the same rank, and conjugation by x maps F into C′, then some element has the same effect on F and maps C onto C′.
* Every element of finite order has order dividing n, and finite subgroups embed in products of dihedral groups.

After dividing by D, the line X becomes a circle of n laps. A finite subgroup A of G/D falls under one of two cases (`Sect.lean`, `Inh1.lean`).

* It lifts to a finite subgroup of G, and any two lifts are conjugate (`Conj.lean`).
* Or it contains a nontrivial rotation of one of the new circles, and then it preserves this circle and no other.

Here is one use of 2T < n/2 (`Lc_tie` in `Sect.lean`). Suppose X is a tie of (a, b). For any other current line Z different from a and b, the distances from a to Z and from Z to b, measured on X, add up to at least half a turn. One exceeds T. By strong projection, X has the reading of a or of b on Z. Thus if the distance on Z exceeds T for (a, b), it does so for exactly one of (a, X) and (X, b).

*Small orbits* (`Near.lean`, `Small.lean`, `SmallOrbits.lean`). These arguments need a good point to start from. So we carry along one more property. For every finite subgroup F there is an element y such that for all f in F the path from y to fy contains no block. In the free group F is trivial, and there is nothing to show. In the quotient there are two cases again, in a weaker form that does not use the Burnside structure (`finite_or_circle` in `Section.lean`). If A lifts, the point for the lift can be kept, since paths without blocks stay without blocks. If A preserves the circle of X, take a point y as close to X as possible, that is, one for which the paths to the two ends of X separate as early as possible. For each element of A choose a representative that preserves X, and multiply it by a suitable power of the full turn about X, so that it moves y by at most half a turn in the reading on X. This changes nothing in the quotient. Then the path from y to its image contains no block in the quotient (`nb_new`, `circle_small`). Without blocks all distances between y and its images are at most 19¼ laps (`NB.close` in `Small.lean`). This is what the comparison of two lifts uses.

*Comparing lifts* (`Conj.lean`). Readings on a circle are taken up to full turns. Measure by the shorter distance around it. For two points y and y′ from the two small orbits, look at circles on which they are more than twice the weak threshold apart. This means at least 60¾ laps. Write U → V if on V the readings of U and y are within 19¼ laps, and on U those of V and y′ are within 19¼ laps. Any two distinct such circles can be ordered this way (`sd_dich`).

To pass from U → V and V → W to U → W, Lean uses a stronger bound on just one of the three circles (`sd_trans`). On it the distance between y and y′ is at least 69 laps. Suppose there were a cycle U → V → W → U. Start the cycle so that V has the stronger bound. Then U and W are at least 69 − 2 · 19¼ = 30½ laps apart on V. By weak projection for circles (`cd_w` in `Circ.lean`), V and W are within 19¼ laps on U. The two arrows at U now put y and y′ within 3 · 19¼ = 57¾ laps there, a contradiction. The stronger bound comes from the starting circle, where the distance is at least n/2 − 19¼ laps (`circle_fix`).

From the two cases, the small orbits and the extension and conjugacy properties of G, the whole structure passes to G/D (`Inh2.lean`, `Inh3.lean`). The induction over the stages is in `Closure.lean` and `Final.lean`.

### 13. Six conjugates

*`Stair.lean`, `Eight.lean`, `Six.lean`, `Normalizer.lean`, `Fusion.lean`, `Realize.lean`, `Torsion.lean`, `Stabilizer.lean`*

> **Theorem** (Lysenok for 16 | n, here for 8 | n). Let G have a Burnside structure of exponent n. If w, x⁻¹wx, …, x⁻⁵wx⁵ lie in a finite subgroup, then x⁻³wx³ = (x⁻¹wx) · w⁻¹ · (x⁻²wx²).

By this recursion all conjugates x⁻ʲwxʲ lie in the same finite subgroup. This gives the rule of six laps. If w fixes six laps of a line with shift x, the six conjugates all fix one common lap, and the elements that fix a given lap form a finite group.

*The induction* (`all_reg` and `chain_reduce` in `Six.lean`). Write wⱼ for x⁻ʲwxʲ. The theorem is proved in a stronger form, for six conjugates w₀, …, w₅ with a *normal part*. This is a finite subgroup M that contains the four inner ones w₁, …, w₄ and the squares of w₀ and w₅, and is normalized by w₀ and w₅. In the theorem itself M is the given finite subgroup. The induction runs over two numbers. The first is the sum of the highest ranks in ⟨M, w₀⟩ and in ⟨M, w₅⟩, the second is the number of elements of M.

Suppose the formula fails for w₀, …, w₅. By the second number we may assume that no smaller subgroup can take the place of M. Then in every complete subgroup that contains M and has the same rank as M, the elements w₁ and w₄ act as different reflections, while w₂ and w₃ act trivially. Lysenok's *staircase* (`Stair.lean`) is a way to remove the top level of rotations from a finite group without moving a given subgroup. We use it on the side with the higher rank, let us say that of w₀. It gives six new conjugates with the same M, for which the formula fails as well. The highest rank on the side of w₀ has become smaller, and on the other side it has not grown. So the first number has dropped.

*From 16 to 8* (`Eight.lean`). Here one needs a quarter-turn of the circle, a rotation by n/4 marks, that keeps certain elements inside certain subgroups. Let C be a complete subgroup and q the quarter-turn in C, that is, q = c^(n/4) for an element c of C that acts as the rotation by one mark. Fix a reflection of the circle, and let S be the group of all elements of C that act trivially or as this reflection.

> **Lemma** (`eighth`). Let 8 | n. Let E be a subgroup that contains the squares of all elements of S. Let k be an element of E ∩ C that acts trivially on the circle. Suppose there is a *partner*, an element v of C that acts as the fixed reflection and satisfies (k⁻¹v⁻¹kv)^(n/4) = 1. Then q⁻¹kq also lies in E.

If 16 divides n, then q is a fourth power, the partner is not needed, and a short calculation with one square is enough. If n/8 is odd, q is only the square of s = c^(n/8). Then k⁻¹(q⁻¹kq) is an odd power of a product of the inverse of one commutator and a second commutator, each of an element that acts trivially and an element of S. Such a commutator is a product of squares of elements of S, because x⁻¹y⁻¹xy = x⁻² (xy⁻¹)² y². So it lies in E, and its inverse too. The condition on the partner is used for the formula with the odd power. In `chain_reduce` the lemma is applied to w₃ or w₄, and the partner comes from the minimality of M or from the extension property in step 12.

The condition that k acts trivially is needed. This can be seen in the dihedral group alone, where the corresponding statement for arbitrary k is false. Let C be the dihedral group of order 2n itself, v the fixed reflection, E = S = {1, v} and k = v, with v as its own partner. All other conditions hold. But conjugation by the quarter-turn takes v to another reflection, v times the half-turn, which is not in E.

*How the powers rule survives* (`Normalizer.lean`, `Fusion.lean`, `Realize.lean`, `Torsion.lean`, `Stabilizer.lean`). The theorem gives the rule of six laps in G/D, but not yet the powers rule. Let t be the j-th power of the element that shifts a line of G/D by one lap, and let K be the group of all elements that fix this line edge by edge. It is finite, and t normalizes it. Every other element with the same shift has the form kt with k in K, so we need (kt)ⁿ = tⁿ.

* There is an element c of finite order with ckc⁻¹ = tkt⁻¹ for all k in K. If t has finite order, take c = t. If not, then K lifts to G, because an element of infinite order cannot normalize a finite subgroup that does not lift. By the conjugacy of lifts, which uses the small orbits, some element of G acts on the lift as t acts on K. The same property in G, which is carried along, gives an element of finite order there, and c is its image.
* In G/D every element of finite order has trivial n-th power. Otherwise it would have an axis by step 14, which uses the rules and the existence of axes in G, but not the new powers rule. A positive power of it that is 1 would then make the edges along this axis repeat. So a chosen path would contain two equal long pieces, and exchanging them would make it shorter, which is impossible (`Torsion.lean`). Since c normalizes K, all elements kc have finite order too. So cⁿ = (kc)ⁿ = 1.
* Written out, (kt)ⁿt⁻ⁿ is a product of conjugates of k by powers of t. With c in place of t we get the same product. So (kt)ⁿt⁻ⁿ = (kc)ⁿc⁻ⁿ = 1.

In the first passage G is the free group, where only 1 has finite order. This case is simpler and is treated separately in `First.lean`.

**Step 13 is the only one that uses divisibility by 8.** The other steps need at most that n is a multiple of 4.

### 14. Axes

*`Compare.lean`, `OrbitCost.lean`, `Reduced.lean`, `Survival.lean`, `Axis.lean`, `HalfAxis.lean`, `Project.lean`, `Pivot.lean`, `Windows.lean`, `Recur.lean`, `Anchor.lean`, `AxesAfter.lean`*

Let an element of G/D have a nontrivial n-th power. Among its lifts to G choose one, g, such that seen from any current line X that g moves, the lines g⁻¹X and gX are at most half a turn apart. Such a lift exists (`reduced_in_coset` in `Reduced.lean`). To see this, look at all pairs of a lift and a current line for which the distance is too long. If there is no such pair, every lift will do. To each pair belongs a whole number, made from the energy of (X, gX) and this distance. Take a pair for which it is smallest. A suitable power of the full turn about X improves the lift at X. If the improved lift still had too long a distance at some line, which may be a different one, the comparison in `Compare.lean` would give a pair with a smaller number. If the distance is exactly half a turn for some X, the translates of X under powers of g are ties, and the ties with the paths between them form a new line that g shifts. Otherwise g shifts an old later line. If this line follows no current line for 94 laps, its image is a line of the new stage. If it does, the translates of that current line serve as fixed marks, from which the new line is built.

### 15. The limit

*`Induction.lean`, `Step.lean`, `Passage.lean`, `Standard.lean`, `Ranks.lean`, `Axis.lean`, `Limit.lean`, `Complete.lean`, `Result.lean`*

Steps 7 to 14 turn a stage into a next stage with the same rules. Starting from the free group we get an infinite sequence of stages.

*Every element settles.* Fix a word w. If it is a product of two words whose paths contain no block, then its path contains no run of 45 laps on any line, by the fork rule. Call a path with no such run **quiet**. All its distances are strictly below half a turn, since half a turn would force the longer run of step 10 (`quiet_dist` in `Passage.lean`). So there are no ties. Such a path can change in the next stage, but it does not get longer. So from some stage on all the paths of w have at most a fixed length. If the new path contains a block of a line with lap length r, then the old path contained a block of a line with lap length less than r/8. Going back stage by stage, a block that is still there after many stages would have needed a lap length below 1 at the beginning. So after some stages the path of w contains no block. By induction on the length of the word this holds for every w.

*All n-th powers die.* If wⁿ were nontrivial in every stage, w would always have an axis, and the path of w³¹ would always contain a block of it. This contradicts what we have just seen.

*Infinitely many elements survive.* Take the two generators in the order of the Thue–Morse sequence. This infinite word contains no cube, that is, no piece uuu. So the path between two of its initial pieces contains no block in the free group. A nonempty path without blocks stays nonempty and without blocks in every later stage, although its edges may change and it may become shorter. So the initial pieces stay different in every stage, hence in the limit. The limit is a quotient of B(2, n), since all n-th powers are trivial in it. So they are also different in B(2, n), and B(2, n) is infinite.

## From the two halves to all exponents

*`InfiniteBurnside/Join.lean`, `InfiniteBurnside/Main.lean`, `InfiniteBurnside/Statement.lean`, `InfiniteBurnside/Check.lean`*

If d divides n, then B(2, n) maps onto B(2, d), because in B(2, d) the n-th powers are trivial too. And B(m, n) maps onto B(2, n) for m ≥ 2. So if B(2, d) is infinite, B(m, n) is infinite for every multiple n of d and every m ≥ 2 (`inf_of`).

Suppose B(2, k) is infinite for all odd k ≥ q, where q is odd. Then B(m, n) is infinite for all m ≥ 2 and all n with n ≥ 233 and n ≥ 4q − 7. The Lean theorem `burnside_of_odd` starts from the slightly stronger statement `OddFrom q`, that certain words stay different. It first derives that these B(2, k) are infinite.

* **If n is odd**, use n itself.
* **If n is twice an odd number**, use n/2.
* **If n is a multiple of 8**, use the theorem above, since n ≥ 240.
* **If n is four times an odd number**, use n/4. From n ≥ 4q − 7 we get n/4 > q − 2. As n/4 and q are odd, n/4 ≥ q.

The odd half gives q = 93. The last case misses 4 · 91 = 364. Together the four cases cover every n ≥ 4 · 93 − 7 = 365 (`all365` in `InfiniteBurnside/Main.lean`).

**What is not covered by these theorems.** From 233 on, exactly seventeen exponents remain. They are 236, 244, …, 364, the numbers below 365 in this range that leave remainder 4 on division by 8. Their largest odd divisors are 59, 61, …, 91, all below the odd bound. The theorems here say nothing about them. All other n in the range are covered (`all_mod`).

The public statements for m ≥ 2 are in `InfiniteBurnside/Statement.lean`. Their proofs are in `InfiniteBurnside/Check.lean`.

| theorem in `InfiniteBurnside` | exponents covered |
| --- | --- |
| `eight_from_240` | all multiples of 8 from 240 on |
| `from_233` | all n from 233 on except possibly the seventeen above |
| `all_from_365` | all n from 365 on |
| `even_from_366` | all even n from 366 on |

## What comes from the literature

Every result used here is proved in this project or in Lean's library Mathlib. Nothing is assumed. The following works give the ideas or the background.

* **I. G. Lysenok**, *Burnside structures of finite subgroups*, Izvestiya: Mathematics 71 (2007), 939–965. The Burnside structure in step 12, the staircase, and the theorem on six conjugates for multiples of 16 (Theorem 1 there). Closest to the form used here are Definition 3.3 and Proposition 3.4. What we add in step 13 is the argument for multiples of 8 in `Eight.lean`, and a formulation of the staircase as one recursion.
* **A. Thue** (1906, 1912). The Thue–Morse sequence contains no piece that repeats for two periods and one more term. See J.-P. Allouche and J. Shallit, *The ubiquitous Prouhet–Thue–Morse sequence* (1999).
* **P. S. Novikov and S. I. Adian** (1968), and Adian's book *The Burnside problem and identities in groups* (1979). The first proof that B(m, n) is infinite for large odd n, and the plan of adding the relations in order of the length of the period.
* **R. Coulon**, *Infinite periodic groups of even exponents*, arXiv:1810.08372. A geometric proof for even exponents, in which the added relations also act as rotations.
* **S. V. Ivanov** (1994) and **I. G. Lysenok** (1996). They proved independently that B(m, n) is infinite for all sufficiently large exponents, including powers of two. Ivanov's construction for even exponents treats n ≥ 2⁴⁸ divisible by 2⁹, and the other large exponents follow from the odd case. Even exponents with a large odd divisor were already covered by the odd case.
