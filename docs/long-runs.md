# Long runs

This text belongs to the [proof for the odd exponents from 93 on](odd.md). It treats one case of the step: a lap W whose periodic word … W W W … has a run with **25 laps or more**. We show that the rules (6) and (3) hold for W at the next stage, too.

**The idea.** A long run in the periodic word repeats at the distance |W|. So there are several copies S₀, S₁, S₂, … of it, on different lines, one behind the other. (A run may go across the boundary between two copies of W.) A point c that deceives two observers X and Z has to leave a → b at a certain place. At each copy the observers can tell where this place is. Part A reduces a failure to one point c, or to the two ends c and c′ of one turn. Part B says what the copies show. Part C proves rule (6). Part D shows that for rule (3) only two situations are left, in which the lines that are turned are themselves copies of the run. They are called U and T, and part E excludes them by counting laps.

The file names next to the steps are relative to the folder `InfiniteBurnside/Odd`. Numbers in the names of files and lemmas have no meaning for the reader. The two results are `Long/LongField97.lean`, `long_field93`, for rule (6), and `Assembly/FinishInside97.lean`, `inside93`, for rule (3). The second one treats only lines from inside. That no other lines occur is (6.7) of the main text, and `Step/InsideLoss.lean` puts the two together.

## 0. Setting and tools

### The situation

Let n = 2h + 1 ≥ 93 be odd, so h ≥ 46. We write **N = h + 1 ≥ 47**. The gates are 25, 15, 20 as in section 2 of the main text. We use its words, its four rules (6), (3), (O), (C), and the facts in its section 8. From section 6 we use only (6.6) and (6.7) and the remark on the length of a run in (6.5). None of them depends on how long the runs of W are.

Let W be a later lap, v = |W|, such that W⁶ occurs in a preferred word of the group G. We suppose that (6) or (3) fails for W at the next stage, and look at the failure in G. So there are short pairs (a, b), (a, u), (b, z), and u and z have the same image in the next group. a → b contains W at least six times in a row, or at least five times for rule (3). Number the copies of W such that

* **for (6)** the copies 1, 2, 3, 4 lie between the place where a → u leaves a → b and the place where z → b joins it. Here a → u leaves at the end of copy 0 or before, and z → b joins at the beginning of copy 5 or behind;
* **for (3)** the copies 1, 2, 3 are touched by neither path. There is at least one more copy on each side, and the neighbors of the three get the numbers 0 and 4. a → u shows the *first* copy of all, and z → b the *last* one. These need not be the copies 0 and 4.

We put d = 4 for (6) and d = 3 for (3). The part of a → b that consists of copies of W is the *strip*.

*Runs and pieces.* A run may begin and end with a part of a lap, as in the main text. A **piece** of k laps means k whole laps of one line on a path, one directly behind the other. The line may go on in front of a piece and behind it.

### Prices and departures

Here T and H are different current lines. t is a point, or an end of a line that is different from all lines on which its departure is measured. D_T(H) is the departure of the deciding end o_H of H on T, and p_T(H) the price that both ends of H have on T.

**(0.1)** D_T(t) ≤ p_T(t) ≤ D_T(t) + 9. If two points leave T at the same letter, seen from one of its two ends, their prices on T are at most 9 apart. This is (8.3). If B is the departure of t seen from the other end of T, measured in the same coordinate, then B − 3 ≤ D_T(t). This is (8.6).

**(0.2)** If D_T(a) and D_T(b) are at least j + 4 apart, j ≥ 6, then a → b contains j laps of T. In the other direction, *k ≥ 6 laps of T on a → b, one directly behind the other, put the departures of a and b at least k − 1 apart,* in the order in which a → b runs along T. This is (8.3) (c) and (d).

**(0.3)** *Two observers.* If D_T(H) and D_T(t) are at least 10 apart, then p_H(t) and p_H(T) are at most 9 apart. If they are at least 29 apart, then p_H(t) = p_H(T). In prices on T, 38 is enough for equality. This is (8.4). More exactly, let the *departures* D_T(H) and D_T(t) be at least j + 4 apart, j ≥ 6. Then o_H → t contains a piece of j laps of T, by (8.3). So, seen from o_H, t follows T for at least j laps, in the direction from D_T(H) to D_T(t).

**(0.4)** *Following and crossing.* If t follows a line for 25 laps, it has the price of this line, by (8.2). Suppose that a → c and o → b contain the same six laps of a line V, where o is an end of X ≠ V. By crossing over o → c and o → b agree up to the end of these laps. X does not contain them. So b and c leave X at the same letter, seen from o. If o is the deciding end, then D_X(c) = D_X(b). If it is the deciding end and there are 25 common laps, then p_X(c) = p_X(b). In any case the prices are at most 9 apart.

**(0.5)** *A raised point.* We say that t is *raised* on T if p_T(t) is larger than D_T(t). Then the chain of t is not empty. Its first line R is called the **root**. The price of t is the larger one of the departures of R⁺ and R⁻. *This is also the price of R.* For a point far out toward R⁺ has the same first line R, and follows it for more than 25 laps. So its chain stops there, and its price is the same number. *t follows R for at least 16 laps.* Either it follows R for 25 laps. Or its chain goes on to a line M, the **successor**. Then M⁻ follows R for at least 25 laps, t follows M for at least 15, and the paths to the two ends of M agree at least up to the end of lap 16 of R.

*Proof.* The first gate is 25. Suppose that t follows R for fewer than 25 laps. If the chain ended with R, the price would be the departure. So there is a next line M, and by the fourth condition in section 2 of the main text M⁻ follows R for at least 25 laps. M⁺ leaves the path to R⁺ where t does. t follows R for at least 15 laps, since R is in its chain. Suppose that it follows R for exactly 15. Then the path to M⁺ shows 15 of the 25 laps of R on the path to M⁻. So by the tool M contains the laps 20 to 25 of R. These are six, and M ≠ R. That contradicts (8.1). So t and M⁺ follow R for at least 16 laps, and M⁻ for 25. ∎ (Lean: `Step/Follow.lean`, `behind_kept`, `kept_of`.)

**(0.6)** *Going to the end of a line.* Let D_T(t) lie at least 10 beyond both D_T(a) and D_T(b), in the direction of the end e of T. Then a → t and a → e leave a → b at the same place, and t → b and e → b join a → b at the same place. This is the second item of (6.6). It is used all the time: *t may be replaced by e when we ask how much of a → b the paths a → t and t → b show.* No point lies 10 beyond a and b on two different visible lines. This is the last item there.

**(0.7)** *The row of turns.* By (8.5) either u = z, or there is a pivot, a line on which u and z lie at least 10 beyond a and b, on opposite sides, or u and z are connected by a row with one, two or three visible turns. Hidden turns change no price on a visible line. So we may forget them.

(Lean: `Step/ReduceReal.lean`, `Beyond.end_of`, for (0.6), `Step/KeptCopy.lean`, `wide_laps`, `ThreeLaps/CopyFacts.lean`, `spread`, and `Long/Boundary95.lean`, `departure95`, for (0.2), and for the rest the files named in section 8 of the main text. In most places Lean uses k − 6 in place of k − 1 in (0.2), see `ThreeLaps/CopyFacts.lean`, `order`.)

## A. One point, or the two ends of a turn

**(A1)** *Let two visible turns follow each other, the first one about T, the second one about H, from s to t. Then p_H(t) and p_H(b) are at least 10 apart, and D_H(t) lies at least 10 beyond both D_H(a) and D_H(b).*

*Proof.* s has on T the price of the end of a turn. So p_T(s) and p_T(a) are at least N apart, and p_T(s) ≠ p_T(b). T and H are different, since on T the price of s is at least N away from p_T(a), and on H at most h away from p_H(a). On H the order of the prices is s, a, b, t, and p_H(t) is at least N away from p_H(a). We call the direction from a to b the upward one. So D_H(t) is at least N − 9 ≥ 38 above D_H(a), and at most 8 below D_H(b). So if the second claim fails, D_H(t) is at most 9 above D_H(b). If the first one fails, D_H(t) and D_H(b) are at most 9 + 9 = 18 apart. So in both cases they are at most 18 apart, and if the second claim fails, at most 9.

T is visible, so D_T(a) ≠ D_T(b). So by (8.4) the departure D_H(T) lies at most 9 outside of the interval between D_H(a) and D_H(b), which has at most the length h + 9. And D_H(s) and D_H(t) are n apart. So D_H(s) and D_H(T) are at least n − 18 − (h + 9) − 9 = N − 36 ≥ 11 apart. By (0.3) p_T(s) is at most 9 away from p_T(H). So p_T(a) is at least N − 9 ≥ 38 away from it, and by (0.3) **p_H(T) = p_H(a).**

* *The first claim fails.* Then p_H(s) and p_H(b) are both at least N − 9 ≥ 38 away from p_H(a) = p_H(T). So p_T(s) = p_T(H) = p_T(b). Contradiction.
* *The second claim fails.* p_H(t) and p_H(T) are at least N apart, so D_H(t) and D_H(T) at least N − 9, and D_H(b) and D_H(T) at least N − 18 ≥ 29. And D_H(s) is at least n − 9 − (h + 9) = N − 18 ≥ 29 away from D_H(T), since D_H(b) and D_H(T) are at most h + 9 apart. So again p_T(s) = p_T(H) = p_T(b). Contradiction. ∎ (Lean: `Step/Reduce.lean`, `Turn.arm`.)

**The fences.** Let there be at least two visible turns, the first one about **X**, the last one about **Z**. By (A1), also read from the other end of the row,

p_X(u) and p_X(a) are at least 10 apart, and p_Z(z) and p_Z(b) are at least 10 apart.

If there is only one visible turn, u, a, b, z lie in this order on its line, and p(u) and p(z) are n apart. So one of the two distances is at least 10, and after reversing everything, if necessary, we have the left fence.

**(A2)** *The points c and c′.* With two visible turns let c be a point between them, and c′ = c. With three visible turns, about X, **Y** and Z, let c be the start and c′ the end of the one about Y. So c has on X the price of the end of its turn, and c′ has on Z the price of the start of its turn. If the turn about Y does not change the price on X or the one on Z, then c or c′ has both prices, and we take this point for both. This is the **one-point case**, c′ = c. The other one is the **two-point case**. In both cases

p_X(c) ≠ p_X(b), p_X(c) and p_X(a) are at least N apart, p_Z(c′) ≠ p_Z(a), p_Z(c′) and p_Z(b) are at least N apart.

In the two-point case we have:
* c and c′ lie at least 10 beyond a and b on Y, on opposite sides, by (A1). So we may replace them by the two ends of Y in the sense of (0.6). For prices and departures we keep c and c′ themselves.
* D_X(c) and D_X(b) are at most 9 apart, and D_Z(c′) and D_Z(a) as well. For on X the price of c lies beyond the one of b, seen from a, and at least N away from the one of a. So, seen from D_X(a), D_X(c) is at most 8 in front of D_X(b). And if it were 10 or more behind D_X(b), c would lie 10 beyond a and b on both X and Y, against (0.6). For c′ it is the same with Z and Y.
* D_Y(c) and D_Y(X) are at most 28 apart, and D_Y(c′) and D_Y(Z) as well. This is (8.7).

We call the departure of X on Y *exact* if D_Y(X) = D_Y(a), and the one of Z if D_Y(Z) = D_Y(b). In general both lie at most 9 outside of the interval between D_Y(a) and D_Y(b). D_Y(c) and D_Y(c′) are n apart. So with j exact departures D_Y(a) and D_Y(b) are at least n − 2 · 28 − (2 − j) · 9 apart, and by (0.2)

**κ(Y) ≥ 15 if j = 0, κ(Y) ≥ 24 if j = 1, κ(Y) ≥ 33 if j = 2.**  (A3)

(Lean: `Step/Reduce.lean`, `Points`, `ChainOf.few`, and `Step/ReduceReal.lean`, `middle_run`, `middle_run_two`.)

**(A4)** *Let D_X(c) = D_X(b). Then κ(X) ≥ 34.* For D_X(c) and D_X(a) are at least N − 9 ≥ 38 apart. The same holds for Z and c′ if D_Z(c′) = D_Z(a). (Lean: `Step/ReduceReal.lean`, `Spent.run`.)

## B. The copies of a run

**(B1)** *Copies.* Take a run of a line with the period r in the periodic word of W, with k ≥ 25 whole laps. Let **S** be the piece of all its k whole laps. So S has the length kr, and kr ≤ v by the remark in (6.5). We number the copies of S such that S_i belongs to copy i of W. This is done as follows. Let copy i of W lie between the places 0 and v, and take the copy of S that begins at a place s with 0 ≤ s < v. If it ends before v + r, we take it. Otherwise s > v − r. For if s ≤ v − r, the last r letters of W would be equal to its first r letters, and W has no border. Then we take the copy in front of it. It begins at s − v > −r and ends at s − v + kr ≤ s < v. So in both cases

*S_i begins less than one lap in front of copy i of W, and ends less than one lap behind it.*

So the first lap of S_i ends behind the beginning of copy i, and the last one begins in front of its end. This numbering works for every piece of at least two laps in the periodic word.

* S₁, …, S_d lie completely in the strip, with one more lap of room on each side. Of S₀ and S_{d+1} at least k − 1 laps lie in the strip.
* The same letter S_i also stands for the line. Different copies lie on different lines, as explained in section 1 of the main text. They have the same period, so none of them contains a whole lap of another one. All of them have their deciding end on the same side, since they have the same lap.
* *For i from 1 to d every piece of at least six laps of the line S_i on a → b is a part of the piece S_i. So κ(S_i) = k.* For all marks of this line on a → b have the same direction and lie on one stretch of it, see section 1 of the main text. And one more whole lap directly in front of S_i or behind it would lie in the strip, so in the periodic word. But there the run has only k.

(Lean: `Long/LongCircle.lean`, `fitsTurn`, `Long/LongB1.lean`, and `Long/LongB2.lean`, `Mounted.most`.)

*Moving by one copy.* Let g be the point where a copy of W begins. The left multiplication with g W g⁻¹ moves the periodic part forward by one copy of W. It maps paths to paths, lines to lines, lap boundaries to lap boundaries, and deciding ends to deciding ends. So it also keeps everything that the chains and the gates are made of. So departures and prices do not change if both lines are moved, together with the places from which we count. For example, D_X(S₀) = D_Y(X) if X = S₁ and Y = S₂. (Lean: `ThreeLaps/CopyShift.lean`, `Moved.sight`, `Moved.price`.)

**(B2)** *Splitting a piece.* Let a → t show exactly p laps of a piece of k laps on a → b, and t → b exactly q. Then

p = 0 gives q ≥ k − 5, q = 0 gives p ≥ k − 5, and otherwise p + q ≥ k − 4.

The first two statements are (6), and clear if k ≤ 5. For the third one, at most one lap is touched from each side without being shown, and between them there are at most two untouched ones, by (3).

*Order.* Let U and V be pieces on a → b with at least six laps, on different lines. Neither of them contains the other one. So one of them begins first, and it also ends first. We say that it lies *in front of* the other one. The two may overlap. In the same way a piece lies *between* two others if it lies behind the first one and in front of the second one. Let U lie in front of V.
* *V⁺ shows all of U from a.* This is crossing over.
* *If U has at least 11 laps, V⁻ shows all of U from a except for at most nine laps, and except for at most five if r(V) ≤ r(U).* For V⁻ → b runs along V up to the end of the piece V, and U ends before. So the laps of U that V⁻ → b shows lie on V. There are at most five of them, and none if r(V) ≤ r(U). Now use the first part.
* *If a third piece with at least 15 laps lies between U and V, on a third line, then each end of V shows all of U from a.* For it shows at least 15 − 9 = 6 laps of the third piece. They begin behind the beginning of U. So they do not end before U does, otherwise they would lie on U.

All this holds from the other side as well. (Lean: `Long/LongB2.lean`, `split3`, `sees_all`, `sees_after`, `sees_after5`, `intervenes`, and `Long/LongSplit.lean`.)

*Notation.* p_i(t) is the number of laps of S_i that a → t shows, and q_i(t) the number that t → b shows. If a → t shows a lap of S_i, it shows all laps of S_{i−1} that lie on a → b.

**(B3)** *There are at least two visible turns, and c and c′ satisfy this table:*

| | p₂(c) is at most | in addition |
| --- | ---: | --- |
| X ≠ S₁ | 24 | if p₁(c) ≥ 20, then κ(X) ≥ 34 |
| X = S₁ | 29 | if p₂(c) ≥ 11, then k ≥ 34 |

*In the same way for Z and c′ from the right, with S_d, S_{d−1} in place of S₁, S₂, and with q in place of p.*

*No visible turn.* If u = z, both a → u and u → b show no lap of S₁, against (B2). Suppose that there is a pivot V. Direct it such that u lies beyond a and b toward V⁻, and z toward V⁺. By (0.6) we may replace u by V⁻ and z by V⁺. a → V⁻ does not show the first lap of S₁. So V⁻ → b contains the last lap of S₁ and everything behind it. V⁺ → b does not show the last lap of S_d. So by (6) on the path V⁻ → b the path V⁻ → V⁺ contains a lap of S_d and everything in front of it, back to the last lap of S₁. So V contains all of S₂, and V = S₂. But V also contains a lap of S₁. Contradiction.

*First screen. If X ≠ S₁, each end of X shows at most ten laps of S₁ from a. So toward b it shows at least k − 14 laps of S₁, and all of S₂.* For u → b shows at least k − 5 laps of S₁ by (B2), since a → u shows none. If an end e of X showed 11 from a, there would be 11 − 5 = 6 laps in common. So u and a would leave X at the same letter, seen from e, and their prices on X would be at most 9 apart, against the fence. So if X has a piece of six laps on a → b, it does not lie behind S₁. Otherwise X⁺, the end in the direction of b, would show all of S₁ from a. In particular X ≠ S₂. *If X = S₁, each end of X shows at least k − 5 laps of S₂ toward b,* by (B2).

*Second screen.* Now compare o_X with c. The prices of b and c on X are different. So by (0.4) the paths o_X → b and a → c do not have 25 laps in common on a line different from X. In both rows X ≠ S₂. This gives the first column of the table. If p₁(c) ≥ 20 in the first row, at least 20 − 14 = 6 laps of S₁ are common. If p₂(c) ≥ 11 in the second row, at least 11 − 5 = 6 laps of S₂ are common. So D_X(c) = D_X(b), and κ(X) ≥ 34 by (A4). In the second row X has k laps.

*Only one visible turn.* We have the left fence, and z has on X the price of the end of the turn. So the table holds with c = z. z → b does not show the last lap of S_d. So by (6) a → z shows all of S₂, and p₂(z) = k ≥ 25. In the first row this is too much. In the second row it follows that k ≥ 34, and this is more than 29. Contradiction. ∎

(Lean: `Step/Strip.lean` for the empty row. `Long/LongB3.lean`, `screen`, `retains`, `clear`, `back`, for the first screen, and `outside`, `cap25`, `cap30`, `heavy`, `own`, for the second one. `Long/LongScreens.lean`, `single`, for one visible turn.)

**(B4)** *If k = 34, then p₂(c) ≤ 28 and q_{d−1}(c′) ≤ 28.*

*Proof.* By (B3) the only other possibility for p₂(c) is that X = S₁ and p₂(c) = 29. In this proof we write Y for S₂. X⁻ → b contains all of Y. So if X⁻ were the deciding end, 29 laps would be common, and p_X(c) = p_X(b). Contradiction. So the deciding end of X is X⁺, and all copies decide on the side of b. On each copy S_i we number the lap boundaries from the end of the piece S_i on the side of b, toward a. So the k whole laps lie between 0 and 34, and the run may go on for a part of a lap on both sides. By (0.2) D_X(a) is larger than D_X(b) by more than 9. So p_X(c) < p_X(b) < p_X(a).

1. c → a contains the 29 laps of Y between the boundaries 5 and 34, in particular the lap from 5 to 6, in the direction toward a. So by (O) Y⁺ → c does not contain this lap. So D_Y(c) ≤ 6.
2. X⁺ → b contains at least 34 − 5 = 29 laps of Y. So p_X(b) = p_X(Y), and p_X(c) ≠ p_X(Y). By (0.3) D_Y(X) ≤ 6 + 28 = 34.
3. *Move X and Y one copy back,* to S₀ and X, as in (B1). So D_X(S₀) = D_Y(X) ≤ 34, and p_X(S₀) ≤ 43. X⁺ → a contains at least 33 laps of S₀. So p_X(a) = p_X(S₀) ≤ 43.
4. X⁻ → b leaves X at 0 or beyond, but in front of −1, since a → b has no further whole lap of X next to 0. So seen from X⁻ the departure of b is 0, after rounding up, and **D_X(b) ≥ −3** by (0.1). At least 29 − 5 laps of Y are common to a → c and X⁺ → b, so D_X(c) = D_X(b). So p_X(a) ≥ p_X(c) + N ≥ −3 + 47 = 44. Contradiction.

From the right it is the same. ∎ (Lean: `Long/Boundary95.lean`, `Window95.cap34`.)

## C. Rule (6)

Here d = 4. In the two-point case we use the following *order test*. *If q₃(c′) < k and Y ≠ S₂, every piece of Y on a → b with at least six laps lies behind S₂.* Otherwise each end of Y would show at least k − 9 ≥ 16 laps of S₂ toward b, and so all of S₃. Then q₃(c′) = k by (0.6). In the same way, *if p₂(c) < k and Y ≠ S₃, every such piece lies in front of S₃.* (Lean: `Long/LongMiddle.lean`, `beyond`.)

**(C1)** *Suppose that the periodic word of W has a run with at least 30 laps.* Take one of largest period among these runs, and let S be the piece of its whole laps. Then **p₂(c) ≤ k − 6 and q₃(c′) ≤ k − 6,** by (B3) and (B4):

| k | X ≠ S₁ | X = S₁ |
| --- | --- | --- |
| 30 to 33 | 24 | 10, since k < 34 |
| 34 | 24 | 28 |
| 35 and more | 24 | 29 |

*One point.* By (6) at the last six laps of S₂, c → b shows the last one and everything behind it. So q₃(c) = k. Contradiction.

*Two points.* Y has at least 15 laps on a → b by (A3).
* If Y = S₂, each end of Y shows at least k − 5 laps of S₃ toward b. Contradiction. In the same way Y ≠ S₃. So by the order test every piece of Y with at least six laps lies between S₂ and S₃.
* If r(Y) ≤ r, each end of Y would show at least k − 5 laps of S₂ from a. Contradiction. So r(Y) > r.
* *Both departures are exact.* Each end of Y shows at least the first k − 9 laps of S₂ from a. By the first screen o_X shows at least the last k − 5 laps of S₂ toward b. So at least k − 14 ≥ 16 laps are common to a → o_Y and o_X → b. Read from o_Y, this gives D_Y(X) = D_Y(a), since Y ≠ S₂. In the same way D_Y(Z) = D_Y(b), with S₃.
* So κ(Y) ≥ 33 by (A3). These laps lie between S₂ and S₃, so in the strip. So the periodic word has a run with at least 30 laps and a period larger than r. That contradicts the choice of S. ∎

(Lean: `Long/LongC1.lean`, `choose97`, `large`, and `Long/LongMiddle.lean`, `longer`, `exact_sight`.)

**(C2)** *Suppose that all runs in the periodic word of W have at most 29 laps.* Take any of them with 25 ≤ k ≤ 29 laps, and let S be the piece of its whole laps.

*Claim. If p₂(c) ≥ 11, then X = S₀, and the deciding end of X is X⁺.*
* X = S₁ is impossible by (B3), since k < 34. a → c shows all of S₁. So κ(X) ≥ 34 by (B3), and by the first screen these 34 laps lie in front of S₁. So they end before S₁ does. They do not lie completely in the strip, since the periodic word has no run with 34 laps. So they begin in front of it.
* X⁻ → b contains everything on a → b from this piece of X on, so all of S₁. a → c contains S₁ as well. These are at least 25 laps. So X⁻ is not the deciding end, otherwise p_X(c) = p_X(b).
* Suppose that X ≠ S₀. At least k − 1 laps of S₀ lie in the strip. Use (6) at the last six of them, with the third point X⁺. If a → X⁺ shows the first of these six, then at least k − 6 ≥ 19 laps of S₀ lie on X, since a → X⁺ runs on X already in front of the strip. Contradiction. Otherwise X⁺ → b contains everything behind them, so all of S₁. Then again p_X(c) = p_X(b). Contradiction. ∎

From the right, *if q₃(c′) ≥ 11, then Z = S₅, and its deciding end is Z⁻.* Both cannot happen, since all copies decide on the same side. So after reversing everything, if necessary, we have p₂(c) ≤ 10. And q₃(c′) < k. For by (B3) it is at most 24 if Z ≠ S₄, and at most 10 if Z = S₄, since k < 34.

*One point.* By (B2) c → b shows at least k − 14 ≥ 11 laps of S₂, so all of S₃. Contradiction.

*Two points.* Y has at least 15 laps. If Y ≠ S₂, these laps lie behind S₂ by the order test, and each end of Y shows at least k − 9 ≥ 16 laps of S₂ from a. Contradiction. So Y = S₂. Each end of Y shows at least k − 5 ≥ 20 laps of S₃ toward b. So q₃(c′) ≥ 20, and by the claim from the right Z = S₅ with the deciding end Z⁻. So all copies decide on the side of a. Both departures are exact:
* *Left.* Each end of Y shows at least k − 5 laps of S₁ from a. If X ≠ S₁, o_X shows at least k − 14 of them toward b, so at least k − 19 ≥ 6 are common. If X = S₁, its deciding end is X⁻ and shows all of S₁ toward b. So D_Y(X) = D_Y(a).
* *Right.* Each end of Z shows all of S₃ from a, since S₄ lies between them. So at least k − 5 laps are common, and D_Y(Z) = D_Y(b).

So κ(Y) ≥ 33 by (A3). But Y = S₂ has at most 29 laps. Contradiction. **So (6) holds for W at the next stage.** ∎

(Lean: `Long/LongEdge.lean`, `Long/LongMiddle.lean`, `identify`, `Long/LongC2.lean`, `small`, and `Long/LongWork97.lean`, `long_work93`.)

## D. Rule (3): what is left are U and T

Here d = 3. *The choice of S.* If the periodic word has a run with at least **34** laps, take one of largest period among these. Otherwise take any run with at least 25 laps. Let S be the piece of its k whole laps. So if k < 34, there is no run with 34 laps at all. After reversing everything, if necessary, **all copies decide on the side of b.** (Lean: `ThreeLaps/D97Row.lean`, `SelectD97.choose`, `flip`.)

**(D1)** *Let X ≠ S₁. Then*

| k | p₁(c) is at most |
| --- | --- |
| 25 to 33 | 19 |
| 34 | 29 |
| 35 and more | k − 6 |

*Proof.* Let p₁(c) ≥ 20. Then κ(X) ≥ 34 by (B3), and these laps lie in front of S₁, so they end before S₁ does. By (6.7) X is not a left line, so its run does not begin in front of the strip. So the 34 laps lie in the strip. So k ≥ 34, and r(X) ≤ r by the choice of S. So o_X shows at least k − 5 laps of S₁ toward b, by (B2). If p₁(c) ≥ 30, at least 25 laps are common, and p_X(c) = p_X(b). Contradiction. So p₁(c) ≤ 29, and for k ≥ 35 this is at most k − 6. ∎ In the same way for Z ≠ S₃ and q₃(c′). (Lean: `ThreeLaps/D97First.lean`, `earlier`, `owns_of_middle`, `owns_of_cap`.)

*Consequence.* p₂(c) and q₂(c′) are at most 10 if k ≤ 33, at most 28 if k = 34, and at most 29 if k ≥ 35. In particular they are at most k − 6 if k ≥ 34. For if X ≠ S₁, a → c does not show all of S₁, so p₂(c) = 0. If X = S₁, this is (B3) and (B4).

**(D2)** *One point.* If k ≤ 33, (B2) for S₂ gives k ≤ 10 + 10 + 4 = 24, or k ≤ 10 + 5. Contradiction. So k ≥ 34. By (6) at the last six laps of S₂, c → b shows all of S₃. By (6) at the first six, a → c shows all of S₁. So by (D1) X = S₁ and Z = S₃. This is the situation **U:** *c′ = c, X = S₁, Z = S₃, k ≥ 34.* We write Y for S₂. (Lean: `ThreeLaps/D97First.lean`, `one`.)

**(D3)** *Two points.* Y has at least 15 laps by (A3). Neither p₂(c) nor q₂(c′) is equal to k.
* *The laps of Y lie in front of S₁.* Then S₁ lies between Y and S₂, and each end of Y shows all of S₂ toward b. So q₂(c′) = k. Contradiction. In the same way Y does not lie behind S₃.
* *Y = S₁.* Then q₂(c′) ≥ k − 5. This is more than 10 for k ≤ 33, it is 29 for k = 34, and at least 30 for k ≥ 35. Contradiction. In the same way Y ≠ S₃.
* *Y lies between S₁ and S₂.* Then q₂(c′) ≥ k − 9 ≥ 16. So k ≥ 34, and q₂(c′) ≥ 25. By (B3) Z = S₃. Its deciding end Z⁺ shows all of S₂ from a. So at least 25 laps are common, and p_Z(c′) = p_Z(a). Contradiction.
* *Y lies between S₂ and S₃.* Then p₂(c) ≥ k − 9, and in the same way k ≥ 34 and X = S₁. Now X decides on the side of b, so we need another argument. Move 15 laps of Y one copy back. They begin between the beginnings of S₁ and S₂, and they end between the ends of S₁ and S₂. So they lie in the strip. They do not lie on the lines S₁ or S₂, since all marks of these lines on a → b belong to S₁ and S₂. So they lie between S₁ and S₂ in the sense of (B2), and X⁺ → b shows all of S₂. At least k − 9 ≥ 25 laps are common with a → c, and p_X(c) = p_X(b). Contradiction.

**So Y = S₂.** Then p₁(c) ≥ k − 5 and q₃(c′) ≥ k − 5. If k ≤ 33, this is at least 20, and if k ≥ 35, it is more than k − 6. So by (D1) X = S₁ and Z = S₃ if k ≠ 34.

**(D4)** *The same holds for k = 34.* Suppose that X ≠ S₁. Then p₁(c) = 29 by (D1). As in the proof of (D1) κ(X) ≥ 34, X lies in front of S₁ and in the strip, and r(X) ≤ r.
1. *X lies in front of S₀.* At least 33 laps of S₀ lie in the strip, and this piece lies between X and S₁ in the sense of (B2). So o_X shows all of S₁ toward b, 29 laps are common, and p_X(c) = p_X(b). Contradiction.
2. *X lies between S₀ and S₁.* Move 34 laps of X one copy forward. As in (D3) they lie in the strip, between S₁ and S₂ = Y. So each end of Y shows all of S₁ from a, and p₁(c) = 34. Contradiction.
3. *X = S₀, and copy 0 is the first copy in the strip.* So a → u shows copy 0 of W. At least 33 laps of S₀ lie in this copy, since S₀ is not longer than W and lies less than one lap outside of it. So a → u contains 33 laps of X. They lead toward the deciding end X⁺. So D_X(u) < D_X(a) by (0.2). But on X the prices lie in the order u, a, b, c, and p_X(a) > p_X(b). So by the fence p_X(u) ≥ p_X(a) + 10, and D_X(u) ≥ p_X(u) − 9 > D_X(a). Contradiction.
4. *X = S₀, and there is another copy of W in front of copy 0.* Let S₋₁ be the copy of S that belongs to it. At least 33 of its laps lie in the strip. Now the proof of (B4) applies to S₋₁, S₀, S₁ in place of S₀, S₁, S₂. For X = S₀ decides on the side of b, and a → c shows exactly 29 laps of S₁. Contradiction.

In the same way suppose that Z ≠ S₃. Then q₃(c′) = 29. 1 and 2 are the same from the right. If Z = S₄, its deciding end Z⁺ shows all of S₃ from a. So 29 laps are common, and p_Z(c′) = p_Z(a). Contradiction. ∎

So in the two-point case we have the situation **T:** *X = S₁, Y = S₂, Z = S₃, all three are turned, and k ≥ 25.*

(Lean: `ThreeLaps/D97Middle.lean`, `middle`, `outer`, `two`, and `ThreeLaps/D97Shift.lean`, `shift_between`.)

## E. The situations U and T

In both X = S₁, Y = S₂, Z = S₃, and all copies decide on the side of b. As in (B4) we number the lap boundaries on each copy from the end of the piece S_i on the side of b, toward a. We write **Y(j)** for the boundary with the number j on the line Y, and in the same way for X and Z. So the k whole laps lie between Y(0) and Y(k). These numbers have nothing to do with the counting of laps from an observer, which may begin earlier on the same line. By (0.2) we have p(a) > p(b) on each of the three lines. So

p_X(c) < p_X(b) < p_X(a),  p_Z(c′) > p_Z(a) > p_Z(b).  (E0)

If we move the strip by one copy of W, as in (B1), then X goes to Y and Y to Z, with these numbers. So for example D_Y(X) = D_Z(Y) and p_Y(X) = p_Z(Y).

### E1. A root on another line

Let o be the deciding end of an observer. For a directed line R, other than the observer, let R[0] be the first lap boundary on the last part of the path o → R⁺, the part that runs along R. Let R[i] be the end of lap i, counted from there. Let σ_R be the place where this path reaches R, and β_R the place where the paths from o to the two ends of R separate. So σ_R is at most one lap in front of R[0]. "R and B agree through a place" means that o → R⁺ and o → B⁺ do. We compare places on such a common path. Let R and B be two such lines, not one line in two directions.

* **Separation.** *If R and B agree through R[i + 6], i ≥ 0, then σ_B lies behind R[i].* Otherwise B would contain a mark of R.
* **Inner test.** *Let i ≥ 1. If β_B is not behind R[i], and R and B agree through R[i + 5], then σ_B lies in front of R[i + 4].* Use (6) on the path o → B⁺ at the laps i to i + 5 of R, with the third point B⁻. The path o → B⁻ does not show lap i and one more letter. So the path from B⁻ to B⁺, which is B, contains lap i + 5 and the letter in front of it. ∎

For every R the place β_R lies in front of R[6]. Otherwise o → R⁻ would contain a mark of R in the direction of R⁺. But in the end it runs along R in the direction of R⁻, and no path contains marks of one line in both directions, see section 1 of the main text.

**Claim.** *Let V be a directed line with the same period as the observer. Let t follow V for 11 laps, and let t be raised by a root R that does not lie on the line V. Then*
* *R[16] lies in front of V[11], and σ_V behind R[10];*
* *R and V do not agree through V[6];*
* *β_V lies behind R[11].*

*Proof.* t follows R for 16 laps by (0.5).
1. *R and V do not agree through V[11].* Suppose that they do. R is the first line of a chain, so its two ends separate on the observer. The observer contains no lap of V. So β_R lies in front of V[1]. The inner test gives that σ_R lies in front of V[5], and separation that it lies behind V[5]. Contradiction. t follows R through R[16] and V through V[11]. So R and V agree through the first one of these two places. This is not V[11], so it is R[16]. So R[16] lies in front of V[11], and by separation σ_V lies behind R[10]. In particular R is reached before V. If R and V agreed through V[6], the six laps of V from V[0] to V[6] would lie on R. Contradiction. This proves the first two items.
2. *Suppose that β_V is not behind R[11].* We show that this is impossible. By the inner test with i = 11, σ_V lies in front of R[15]. So lap 16 of R lies on V, and r(R) < r(V) by (8.1). Then R and V do not even agree through V[1], since R would contain a whole lap of V. Now we use (0.5).
3. *t follows R for 25 laps.* Then R[25] lies in front of V[11] by 1. So R and V agree through R[25], and σ_V lies behind R[19]. That contradicts 2.
4. *There is a successor M.* t agrees with R up to β_M, and β_M is not in front of R[16]. t follows V through V[11]. So R and V agree through the first one of the two places β_M and V[11]. By 2 they do not agree through V[1]. So β_M lies in front of V[1], and R and V agree up to β_M. And β_V is not behind R[11], so it lies in front of R[16], and β_M ≠ β_V. So M does not lie on the line V. If V[11] is not behind M[15], M and V agree through V[11], and the inner test at V[1] and separation contradict each other as in 1. Otherwise M and V agree through M[15]. So σ_V lies behind M[9], this lies behind β_M, and so σ_V lies behind R[16]. That contradicts 2. ∎

(Lean: `Gates/LineD.lean`, `sharp`, `Step/Follow.lean`, `root_near`, `reading`, and `Step/FollowReal.lean`, `Follows.price`.)

### E2. There is no third line

**The outer arms.** *In T* D_X(c) and D_X(b) are at most 9 apart by (A2), so the prices at most 18. The same holds for c′ and a on Z.

*In U* the prices of c and b on X are at most 9 apart, and the prices of c and a on Z, too. Let p = p₂(c) and q = q₂(c). By (D1) p ≤ 29, and p ≤ 28 if k = 34. And q ≤ 24, since a → Z⁺ contains all of Y, and with 25 common laps p_Z(c) = p_Z(a). If p = 0, then q ≥ k − 5 ≥ 29. If q = 0, then p ≥ k − 5, and this is 29 for k = 34 and at least 30 otherwise. Both are impossible. So

p ≥ k − 4 − q ≥ 34 − 4 − 24 = 6, and q ≥ 1.

* a → c and X⁻ → b have six laps of Y in common. So b and c leave X at the same letter, seen from X⁻, and their prices are at most 9 apart.
* b → c and b → a have all of Z and a lap of Y in common. By crossing over on Z the paths from Z⁺ to c and to a have this lap of Y in common, and it does not lie on Z. So D_Z(c) = D_Z(a), and the prices are at most 9 apart.

**The outer cuts.** *a → u leaves a → b where a → X⁻ does, and z → b joins a → b where Z⁺ → b does.* On X the prices of u and c are n apart, those of a and b at most h. So p_X(u) and p_X(a) are at least N − 9 ≥ 38 apart in U, and at least N − 18 ≥ 29 in T. So the departures are at least 20 apart, and u lies at least 20 beyond a and b. Now use (0.6). For z and Z it is the same.

**Exclusion.** *Every piece of eleven laps of a current line in the periodic word of W lies on a copy of S.* So *between the beginning of one copy of S and the end of the next one there is no piece of eleven laps of a third line.*

*Proof.* Let T₁, T₂, T₃ be the copies of such a piece, numbered as in (B1), with their own period r′. So the first lap of T_i ends behind the beginning of copy i of W, and the last one begins in front of its end. Suppose that they do not lie on copies of S. Then the line of T_i is none of the lines S₁, S₂, S₃: if it were S_j, then T_i would be a part of the piece S_j, by (B1). So by (B2) T_i lies in front of S_i or behind it, and this is the same for i = 1, 2, 3.
* *In front of it.* Then T₁ lies in front of X = S₁. By (B2) a → X⁻ shows at least the first 11 − 9 = 2 laps of T₁. So a → u does, too. But already the first one ends behind the beginning of copy 1 of W. Contradiction, since a → u does not touch copy 1.
* *Behind it.* Then T₃ lies behind Z = S₃. Z⁺ → b shows at least the last two laps of T₃, and so does z → b. But the last one begins in front of the end of copy 3. Contradiction.

For the second sentence, a piece between the beginning of S_i and the end of S_{i+1} cannot lie on another copy S_j. If j > i + 1, it would begin behind the beginning of S_{i+1}, so it would lie inside S_{i+1}. If j < i, it would lie inside S_i. Both are impossible for a different line. ∎

**(E2)** *Let A and B be two copies of S that follow each other, A in front of B. Let all k laps of B lie in the strip, and at least 25 laps of A. Look from B⁺. If t follows one of the two directions of A for 11 laps, then p_B(t) = D_B(t) or p_B(t) = p_B(A). In particular p_B(t) ≤ p_B(A).*

*Proof.* Let t be raised by a root R. If R lies on the line A, then p_B(t) = p_B(A). Suppose that it does not. R is not the line B either, since B is the observer. The path B⁺ → a follows the direction A⁻ at least through the laps of A that lie in the strip, so for at least 25 laps. Write V for the direction of A that t follows.
* If V = A⁻, then R[16] lies in front of A⁻[11] by E1.
* If V = A⁺, then by E1 R[11] lies in front of β_V, and this lies in front of A⁻[6]. Up to β_V the paths to both ends of A agree.

So in both cases B⁺ → a contains the first eleven laps of R, and they end in front of A⁻[11]. *These eleven laps lie in the strip, between the beginning of A and the end of B:*
* B⁺ → a runs along B up to the end of the piece B on the side of a, and from the other end of this piece on it is b → a. The eleven laps do not begin before this path reaches the piece B. Otherwise six of them would lie on B, or R would contain all k laps of B.
* On the way from B to a the boundary A⁻[11] is not behind the end of lap 11 of those laps of A that lie in the strip, since the counting begins with the first of them or earlier. So the eleven laps end before the path has passed the laps of A in the strip.

That contradicts the exclusion. So only the line A can raise t. For the last sentence note that t leaves B together with one end of A, since B contains no lap of A. So D_B(t) ≤ p_B(A). ∎

We use (E2) for the pairs X, Y and Y, Z, and in U also for S₀ and X. Of S₀ at least k − 1 ≥ 33 laps lie in the strip.

(Lean: `Step/EndArms.lean`, `ThreeLaps/StripRun.lean`, `runs_inside`, `between`, and `ThreeLaps/NoThird.lean`, `no_third`, `clock`, `not_above`.)

### E3. U is impossible

Here c′ = c and k ≥ 34.

1. *D_Y(c) ≤ 11 and q ≤ 10.* Z⁺ → a follows Y⁻ for k laps. So p_Z(a) = p_Z(Y). If c followed a direction of Y for 11 laps, seen from Z⁺, then p_Z(c) ≤ p_Z(Y) = p_Z(a) by (E2), against (E0). Now suppose that Y⁺ → c runs along Y up to Y(11). Z⁺ → a contains the laps from Y(0) to Y(11), too. By crossing over Z⁺ → c would follow Y⁻ for 11 laps. So Y⁺ → c leaves Y in front of Y(11), and D_Y(c) ≤ 11. If b → c showed 11 laps of Y, then by crossing over Y⁺ → c would contain them. So q ≤ 10.
2. By (B2) p ≥ k − 14 ≥ 20, and **k ≤ 29 + 10 + 4 = 43.**
3. X⁺ → b contains at least k − 5 ≥ 29 laps of Y. So p_X(b) = p_X(Y) ≠ p_X(c), and by (0.3) **D_Y(X) ≤ D_Y(c) + 28 ≤ 39.** At least p − 5 ≥ 15 laps are common with a → c, so D_X(c) = D_X(b).
4. As in (B4), step 4, D_X(b) ≥ −3. So p_X(a) ≥ p_X(c) + N ≥ N − 3 ≥ 44.
5. *a is not raised on X.* X⁺ → a follows the direction S₀⁻ for at least 33 laps. So if a is raised, p_X(a) = p_X(S₀) by (E2), and this is the larger one of the departures of S₀⁻ and S₀⁺ on X. The first one is D_X(a). So p_X(a) = D_X(S₀⁺). S₀⁺ is the deciding end of S₀. So this is D_X(S₀), and moved by one copy it is D_Y(X) ≤ 39. Contradiction to 4.
6. So p_X(a) = D_X(a). a → b has no further whole lap of X next to X(k). So X⁺ → a leaves X in front of X(k + 1), and D_X(a) ≤ k + 1. Together

   N − 3 ≤ p_X(c) + N ≤ p_X(a) = D_X(a) ≤ k + 1 ≤ 44.

   For n > 93 we have N − 3 > 44, a contradiction. **For n = 93 both ends are 44, so equality holds in this row.** So k = 43 and p_X(c) = −3, and D_X(c) = D_X(b) = −3. And from 43 ≤ p + q + 4, p ≤ 29 and q ≤ 10 we get p = 29 and q = 10. So

   k = 43, p = 29, q = 10, p_X(a) = D_X(a) = 44, D_X(c) = D_X(b) = −3.

(Lean: `ThreeLaps/OnePoint.lean`, `Strip97.one_point`, and `ThreeLaps/CopyShift.lean`.)

**The last case, n = 93 and k = 43.** Here we use rule (C).

1. *Places on Z.* X⁺ → a follows S₀⁻. So D_X(S₀⁻) = D_X(a) = 44, and p_X(S₀) = p_X(a) = 44. Move S₀ and X two copies forward, to Y and Z. So D_Z(Y⁻) = p_Z(Y) = 44. Z⁺ → Y⁻ and Z⁺ → a leave Z at the same letter, since both contain marks of Y. The departure is 44, after rounding up, and a → b has no further whole lap of Z next to Z(43). So **Z⁺ → Y⁻ leaves Z behind Z(43) and in front of Z(44).** And D_Z(Y⁺) = D_Y(X) ≤ 39.
2. *c is raised on Z by a root R, and D_Z(R⁻) ≥ 45.* b → c and b → a have laps of Y in common. So D_Z(c) = D_Z(a) = 44, as in E2. But p_Z(c) > p_Z(a) = p_Z(Y) = 44. So c is raised. R⁺ leaves Z together with c. So the price of c is D_Z(R⁻). R does not lie on the line Y, since both ends of Y have a departure of at most 44.
3. *Y⁺ → R⁺ runs along Y up to Y(10) at least.* Since q = 10, b → c and b → a agree up to Y(10). By crossing over on Z the same holds for Z⁺ → c and Z⁺ → a. c follows R for 16 laps. If they ended at Y(10) or in front of it, they would lie in the strip, between the beginning of Y and the end of Z, as in the proof of (E2), against the exclusion. So Z⁺ → R⁺ contains the laps from Y(0) to Y(10), too. Now cross over from Y⁺.
4. *Y⁺ → R⁻ contains the lap J from Y(0) to Y(1).* Suppose not. Number the laps behind Y(0) from 1 to 10, so J is lap 1. By (6) on Y⁺ → R⁺ at the laps 1 to 6, with the third point R⁻, the line R contains lap 6 and everything behind it, up to lap 10. It does not touch lap 4. Otherwise it would contain the laps 5 to 10, and R would be Y. So the laps 2, 3, 4 are touched neither by Y⁺ → R⁻ nor by R. But Y⁺ → R⁻ contains laps of Y far in front of J, and R contains lap 10. That contradicts (3).
5. *Crossing over at J.* Let C be the path Z⁺ → R⁻. It runs along Z beyond Z(44), by 2. Use (6) on C at the six laps from Z(38) to Z(44), with the third point Y⁺. Z⁺ → Y⁺ leaves Z at Z(39) or in front of it. So it does not show the first of these laps and one more letter. So **Y⁺ → R⁻ ends with the part of C from Z(43) on.** On Y⁺ → R⁻ the lap from Z(43) to Z(44) does not lie on Y. This path runs along Y up to the end of J, by 4. So this lap ends behind J, and since the periods are equal, Z(43) lies behind the beginning of J.
6. Z⁺ → Y⁻ contains J, too. It agrees with C up to Z(43), and it leaves Z, and so C, in front of Z(44). This happens before J ends, since J does not lie on Z.
7. Now cross over at the single lap J: let D be the path Z⁺ → Y⁻ up to the end of J, followed by the part of Y⁺ → R⁻ behind J. Both paths contain J. (For the ends of the lines we take points far enough out.) D begins with C up to Z(43), by 6. And D ends with C from Z(43) on, by 5, since Z(43) lies behind the beginning of J. In the word D these two parts may overlap. That does not matter, rule (C) asks for nothing else. **So D = C by (C).** But D agrees with Z⁺ → Y⁻ up to the end of J, and by 6 this path leaves C before. Contradiction. ∎

(Lean: `ThreeLaps/Ten95.lean`, `ten95`, and `ThreeLaps/Cross95.lean`, `cross95`.)

### E4. T is impossible

Here we only know that k ≥ 25. c and c′ are the two ends of the turn about Y. We write d(t) = D_Y(t). On Y the prices of c, a, b, c′ lie in this order, and p_Y(a) > p_Y(b). So p_Y(c) > p_Y(c′). A turn changes the price and the departure by n, with the same sign. So d(c) − d(c′) = n.

1. *d(Z) = d(b), p_Y(X) = p_Y(a), p_Z(Y) = p_Z(a).* Y⁺ → b contains at least k − 5 laps of Z, and a → Z⁺ contains all of them. So by crossing over b and Z⁺ leave Y at the same place. Y⁺ → a contains the k ≥ 25 laps of X, and Z⁺ → a those of Y.
2. *Let y = d(Z) − d(c′). Then y ≤ 14.* If y ≥ 15 = 11 + 4, then by (0.3) c′ follows Y⁺ for 11 laps, seen from Z⁺. So p_Z(c′) ≤ p_Z(Y) = p_Z(a) by (E2), against (E0).
3. *k ≥ 38.* By (A2) d(c) ≤ d(X) + 28. And d(X) ≤ p_Y(X) = p_Y(a) ≤ d(a) + 9. By (0.2) d(a) − d(b) ≤ k + 4. So

   n = (d(c) − d(X)) + (d(X) − d(b)) + y ≤ 28 + 9 + (k + 4) + 14.

   So k − 5 ≥ 33 ≥ 25. So X⁺ → b follows Y⁺ for 25 laps, and Y⁺ → b follows Z⁺ for 25 laps. This gives **p_X(b) = p_X(Y), D_X(b) = D_X(Y), and p_Y(b) = p_Y(Z).**
4. *Seen from X⁺, c follows Y⁻ for at least 20 laps.* For d(X) ≤ p_Y(a) ≤ p_Y(b) + h ≤ d(b) + 9 + h. So d(c) − d(X) ≥ n − (9 + h) − 14 = h − 22 ≥ 24. Now use (0.3).
5. **b is not raised on X.** Suppose that it is, and let R be the root. We look from X⁺ and write V for the direction Y⁺.
   * *R does not lie on the line Y.* The departures of Y⁺ and Y⁻ on X are D_X(b) and D_X(c), by 3 and 4. The first one is smaller than p_X(b), since b is raised. The second one is at most p_X(c) < p_X(b). But the price of b is a departure of R⁺ or R⁻.
   * *How far V[25] is.* X⁺ → b and a → b have the last k − 5 laps of the piece Y and everything behind them in common. X⁺ → b follows V at least from the beginning of these laps on. So V[0] is there or earlier, and V[25] is not behind the end of the piece Y, since 25 ≤ k − 5. Here we compare places on X⁺ → b by their distance from b. V[0] itself need not lie on a → b.
   * *What is moved to a → b.* X⁺ → a and X⁺ → b have only a part of X in common, since D_X(a) > D_X(b). It contains at most five laps of R. b follows R for 16 laps. So by the tool a → b contains lap 10 of R and everything that follows on X⁺ → b, up to b. If there is a successor M, it agrees with R through R[16]. So σ_M lies behind R[10] by separation, and the 15 laps for which b follows M lie on a → b, too. *Suppose that a piece of such laps of R or M ends in front of V[25]. Then it lies in the strip, between the beginning of X and the end of Y.* By the last item it ends before the piece Y does. And it does not begin in front of the piece X. Otherwise everything behind its beginning, up to b, would be common to a → b and X⁺ → b. So X⁺ → b would contain all of X, in the direction of X⁺. But a → X⁺ contains these laps in the same direction, against (O). So by the exclusion the piece has at most ten laps, if its line is not X or Y. It is not X, since X is the observer.
   * *b follows R for 25 laps.* By E1 R and V do not agree through V[6]. b follows both, so R[25] lies in front of V[6]. So the laps 10 to 25 of R lie in front of V[25]. These are 16. Contradiction.
   * *There is a successor M that does not lie on the line Y.* b agrees with R up to β_M, and with V far beyond V[6]. So β_M lies in front of V[6], by E1. Then M[15] lies in front of V[16]. Otherwise M and V agree through V[16]. Then σ_M lies in front of V[10] by the inner test at V[6], and behind V[10] by separation. Contradiction. So 15 laps of M lie in front of V[25]. Contradiction.
   * *There is a successor M on the line Y.* M is not the direction Y⁻, since otherwise b would follow both directions of Y beyond the place where they separate. So M = V, and its back end Y⁻ follows R for at least 25 laps. As in step 1 of E1 the directions R and Y⁻ do not agree through Y⁻[11]. So R[25] lies in front of Y⁻[11]. By 4 c follows Y⁻ for more than 11 laps. So c follows R for 25 laps, and p_X(c) = p_X(R) = p_X(b). That contradicts (E0).
6. *The end.* By 5 and 3 p_X(Y) = p_X(b) = D_X(b) = D_X(Y). Move X and Y one copy forward. So p_Y(Z) = D_Y(Z), and p_Y(b) = p_Y(Z) = d(Z) = d(b). Now b causes no error any more, and with d(X) ≤ p_Y(a)

   2h + 1 = (d(c) − d(X)) + (d(X) − d(b)) + y ≤ 28 + (p_Y(a) − p_Y(b)) + 14 ≤ 28 + h + 14.

   So h ≤ 41. Contradiction. ∎

(Lean: `ThreeLaps/TwoPoints.lean`, `Strip97.two_points`, `ThreeLaps/NoThird.lean`, `arm14`, `ThreeLaps/TowardB.lean`, `toward_b`, `raw_b`, and `ThreeLaps/CopyShift.lean`, `three_sights`.)

**So (3) holds for W at the next stage.** (Lean: `Assembly/FinishInside97.lean`, `closeFaced93`, `closeEnds93`, `closeInside93`, `inside93`.)

## The numbers at h = 46

The table shows the numbers that decide the argument, at the smallest exponent n = 93.

| place | number | what it is for |
| --- | --- | --- |
| (0.5) | the laps 20 to 25 are six | a raised point follows its root for 16 laps, not only 15 |
| (A1) | N − 9 = 38, N − 18 = 29 | equal prices in (0.3) |
| (A3) | 93 − 56 − 18 − 4 = 15 | the third piece in (B2) has 15 laps |
| (A4) | N − 9 − 4 = 34 | the length at which S is chosen in D |
| (B2), (B3) | 15 − 9 = 6, 11 − 5 = 6, 20 − 14 = 6 | a mark is common |
| (B4) | 43 < 44 | p₂(c) = 29 is impossible |
| (C1) | 24 = 30 − 6, 28 = 34 − 6, 29 = 35 − 6 | six laps are missed |
| (C2) | 25 laps of S₁, and 25 − 19 = 6 | equal prices, and a mark |
| (D1), (D2), (D3) | 30 − 5 = 25, 10 + 10 + 4 = 24 < 25, 34 − 9 = 25 | equal prices, and k ≥ 34 |
| E2 | 34 − 4 − 24 = 6 | the first arm in U |
| E3 | N − 3 = 44 = k + 1 | the last case, which needs rule (C) |
| E4 | h ≤ 41 | no case is left |
