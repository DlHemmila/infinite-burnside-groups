# Proof guide

This page explains the ideas. For odd exponents, [docs/odd.md](docs/odd.md) and [docs/long-runs.md](docs/long-runs.md) prove the main step in words and name the Lean files for the facts that they only quote. The guide [docs/even.md](docs/even.md) explains the proof for even exponents and names the Lean files with the complete arguments.

## Killing powers step by step

In $B(m,n)$ infinitely many relations $w^n=1$ hold at once. We impose them in stages. In the odd proof the stages follow the rank of the words, and the smallest possible length grows with the rank. In the even proof every fixed word has, from some stage on, a chosen path without long powers. This gives a sequence of groups, beginning with the free group. In each of them every element has a *preferred word*. For odd exponents, the step to the next group keeps every preferred word that contains no long power. For even exponents the chosen paths may change and become shorter, but a nonempty path without long powers stays nonempty and without long powers.

If this works at every step, the group is infinite. The prefixes of the Thue–Morse sequence 0110 1001 … contain no cube. So they never become equal, and they represent infinitely many different elements of $B(2,n)$. More generators are no problem, since $B(m,n)$ maps onto $B(2,n)$.

So the whole difficulty is to keep control over preferred words from one step to the next. Two rules do this.

## Laps, lines and two rules

A *lap* is a word $V$ that is chosen once for itself, its rotations and their inverses. $V$ and $V^{-1}$ are the two directions of one lap. At a given stage we kill the $n$-th powers of the current laps. In the picture of the group as a graph, the powers of $V$ run along a *line*. Killing $V^n$ closes the line to a circle of $n$ laps. On one circle, a way around more than half of it has a shorter way on the other side. To choose well on all circles at the same time, the proof compares positions on the lines, see below.

Now compare the preferred words from a point $a$ to $b$, from $a$ to $c$ and from $c$ to $b$. In the free group they form a tripod: everything on the way from $a$ to $b$ is also on one of the other two ways. In the later groups this is no longer exact. The proof for odd exponents shows that it stays true up to a bounded loss, measured in laps:

* **Six laps.** If $a\to b$ contains $V^6$, then $a\to c$ agrees with $a\to b$ up to the end of the first of these laps and one letter more, or $c\to b$ agrees with it from one letter before the last lap on.
* **Three laps.** Suppose $V^6$ occurs in some preferred word. Let $a\to b$ contain a power of $V$, and suppose that $a\to c$ shows its first lap and $c\to b$ its last one. Then of any three whole laps in a row at least one is touched: the way from $a$ follows $a\to b$ at least to the first letter of the first of them, or the way to $b$, read backwards, follows it at least to the last letter of the third.

The point is that the **same** numbers 6 and 3 come out at every step. A loss that grew from step to step would be fatal.

## Who decides which way a path goes

Many circles are filled at the same time, and a path may have a choice at each of them. The choices have to fit together. For this every line *reads* every point: it assigns to it an integer, its *price*, roughly the lap at which a path to this point leaves the line. A turn around the circle is decided by prices.

Both ends of a second line must get the same price, although paths to them may leave the first line at different places. A rule with three thresholds, the *gates* 25, 15 and 20, achieves this. Which gate a line gets depends on its period and on the lines before it. Along lines with the same largest period the gates follow a square-free word, so no block of them is repeated directly. The price lies between the exit, rounded up to a whole lap, and that number plus 9. It moves along with the group and is the same for both ends of every other current line ([`Odd/Gates`](InfiniteBurnside/Odd/Gates)).

Two more facts are carried along. **No whole lap lies in the overlap:** two preferred words from $a$ to $b$ and from $o$ to $a$ never contain the same lap at the same place and in the same direction ([`Odd/Frame/Crossless.lean`](InfiniteBurnside/Odd/Frame/Crossless.lean)). **Covered paths:** suppose two preferred words, from $a$ to $v$ and from $o$ to $b$, share a lap at the same place. Follow the first one through this lap and then the second one to $b$. If the word obtained in this way begins like the preferred word from $a$ to $b$ up to some place and ends like it from there on, then it is this preferred word ([`Odd/Frame/Covered.lean`](InfiniteBurnside/Odd/Frame/Covered.lean)). The first fact is the case $b=a$ of the second one.

## The step for odd exponents

The frame is an induction ([`Odd/Frame/TowerD.lean`](InfiniteBurnside/Odd/Frame/TowerD.lean)): if the two rules and the two facts hold for all laps that are still to come, each stage passes them on to the next one, and then $B(2,n)$ is infinite. The rule of three laps is needed only for laps whose sixth power occurs in a preferred word. A few statements about a single step are enough for this ([`Odd/Step/Pieces.lean`](InfiniteBurnside/Odd/Step/Pieces.lean)).

Suppose the six-lap rule fails for a later lap $W$. Then a path contains a strip $W^6$, and neither of the other two paths reaches the four copies in its middle. This can only happen because of turns on the way from $a$ to the third point and on to $b$. We look for the last line $X$ with a turn that enters the strip from the left, and the first such line $Z$ on the right. If both exist and only hidden turns lie between them, one point $c$ serves both. The proof also treats one visible turn in between, and the cases in which one or both of these lines are missing. Inside the periodic continuation of $W$ there are runs of laps of the lines that are filled now. The proof depends on the longest one.

* **Short runs,** fewer than 15 laps ([`Odd/Short`](InfiniteBurnside/Odd/Short)). In the main case the paths to $c$ give two lines that leave the strip, one seen from the left and one from the right. Comparing how much of the path is left behind each of them shows that they are equal, and then a path would return to its own beginning. The other cases need arguments of their own.
* **Medium runs,** 15 to 24 laps ([`Odd/Medium`](InfiniteBurnside/Odd/Medium)). The runs repeat in every copy of $W$. In the ordinary case a line that is misled would have to go through the same block of gates twice in a row, and the square-free word behind the gates excludes this. If the first run is counted from a different place, one more property of this word and a comparison of two exits are needed. The hardest case has runs of exactly 15 laps. There the picture is moved by one copy of $W$ and compared with itself, and the rule for covered paths gives the contradiction.
* **Long runs,** 25 laps or more ([`Odd/Long`](InfiniteBurnside/Odd/Long)). Here a line sees enough laps to read the point correctly, unless it is itself a copy of the long run. A careful count excludes this, too.

The three-lap rule is proved in the same way ([`Odd/ThreeLaps`](InfiniteBurnside/Odd/ThreeLaps)). Its hardest case has three neighboring copies of a long run that are all turned.

**Where 93 comes from.** Write $n=2h+1$. The argument needs $h\ge 46$ in several places at once, and several estimates have no lap to spare there. A line that is $h+1$ laps away can lose 9 laps to the price and 9 laps to the exit, and it must still show the highest gate and four laps more. This is $h+1\ge 25+4+18=47$, so $n\ge 93$. At $n=91$ many of the estimates fail by one lap.

## Multiples of 8

For even exponents a new difficulty appears. An element can turn a line around, so the symmetry group of a circle can be a dihedral group, and finite subgroups can become more complicated. The proof controls them with a recurrence for six consecutive conjugates of one element that lie in a common finite subgroup. Lysenok proved it for exponents divisible by 16. Following his argument, the version proved here needs the exponent to be divisible by 8. The comparison of paths uses seven laps for an exchange and fifteen laps for the rule about forks. Readings are controlled by three gates. A run of at least 27 laps of a current line on the common final part of the two paths is called a signal, starting where it cannot be extended backwards. If an earlier signal with a longer lap still covers the first eight laps of this signal, its gate is 46. Otherwise the gate is 27 or 39, chosen with the Thue–Morse sequence.

A run of 46 laps of another current line on this common final part always fixes the reading. But the distance estimate guarantees only 36 laps. Why is this enough? If the run has fewer than 46 laps, the errors in the two readings must both be large. Each error gives a witness, another line whose two ends explain the error. At the entrance the witness makes sure that the gate is passed. At the exit it shields the reading from intervening signals ([`Even/Witness.lean`](InfiniteBurnside/Even/Witness.lean), [`Even/Proj.lean`](InfiniteBurnside/Even/Proj.lean)). This gives all multiples of 8 from 240 on ([`Even/Result.lean`](InfiniteBurnside/Even/Result.lean)).

**Where 240 comes from.** The proof measures distances in quarter laps. Above a distance of $59\frac34$ laps, one line hides what lies behind it. Before rounding, the readings are then more than $59\frac12$ laps apart. Half a turn must be longer than twice the hiding distance, so $n/2>119\frac12$. A second estimate, for the energy of a pair of points, needs $n>59\frac34+2\cdot90=239\frac34$. At $n=240$ both inequalities hold. At the preceding multiple of 8, $n=232$, both fail.

## All exponents

If $d$ divides $n$, then $B(m,n)$ maps onto $B(m,d)$. So it is enough that $n$ has a divisor for which the group is infinite ([`Join.lean`](InfiniteBurnside/Join.lean)).

* If $n$ is odd, $n\ge 93$ is enough.
* If $n$ is twice an odd number, $n\ge 186$ is enough.
* If 8 divides $n$, $n\ge 240$ is enough.
* If $n=4d$ with $d$ odd, we need $d\ge 93$, so $n\ge 372$.

The largest number that none of these cases reaches is $4\cdot 91=364$. So every odd $n\ge 93$ and every even $n\ge 366$ is covered. From 234 on, only the seventeen even numbers $236, 244,\dots,364$ are not covered by these theorems.
