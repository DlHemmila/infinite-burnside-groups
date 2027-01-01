# Proof guide

This page explains the ideas. The written proof for odd exponents is in [docs/odd.md](docs/odd.md) and [docs/long-runs.md](docs/long-runs.md). The guide [docs/even.md](docs/even.md) explains the proof for even exponents and names the Lean files with the complete arguments.

## Killing powers step by step

In $B(m,n)$ infinitely many relations $w^n=1$ hold at once. We impose them in stages, rank by rank, and the smallest possible length of a word grows with its rank. This gives a sequence of groups, beginning with the free group. In each of them every element has a *preferred word*. For odd exponents, the step to the next group keeps every preferred word that contains no long power. For even exponents the chosen paths may change and become shorter, but a nonempty path without long powers stays nonempty and without long powers.

If this works at every step, the group is infinite. The prefixes of the Thue–Morse sequence 0110 1001 … contain no cube. So they never become equal, and they represent infinitely many different elements of $B(2,n)$. More generators are no problem, since $B(m,n)$ maps onto $B(2,n)$.

So the whole difficulty is to keep control over preferred words from one step to the next. Two rules do this.

## Laps, lines and two rules

A *lap* is a word $V$ whose powers are killed at some stage, chosen once for itself and its rotations. At a given stage we kill the $n$-th powers of the current laps. In the picture of the group as a graph, the powers of $V$ run along a *line*. Killing $V^n$ closes the line to a circle of $n$ laps. On one circle, a way around more than half of it has a shorter way on the other side. To choose well on all circles at the same time, the proof compares positions on the lines, see below.

Now compare the preferred words from a point $a$ to $b$, from $a$ to $c$ and from $c$ to $b$. In the free group they form a tripod: everything on the way from $a$ to $b$ is also on one of the other two ways. In the later groups this is no longer exact. The proof for odd exponents shows that it stays true up to a bounded loss, measured in laps:

* **Six laps.** If $a\to b$ contains $V^6$, then $a\to c$ agrees with $a\to b$ up to the end of the first of these laps and one letter more, or $c\to b$ agrees with it from one letter before the last lap on.
* **Three laps.** Suppose $V^6$ occurs in some preferred word. Let $a\to b$ contain a power of $V$, and suppose that $a\to c$ shows its first lap and $c\to b$ its last one. Then there are no three whole laps in a row of which neither way contains even one letter.

The point is that the **same** numbers 6 and 3 come out at every step. A loss that grew from step to step would be fatal.

## Who decides which way a path goes

Many circles are filled at the same time, and a path may have a choice at each of them. The choices have to fit together. For this every line *reads* every point: it assigns to it an integer, its *price*, roughly the lap at which a path to this point leaves the line. A turn around the circle is decided by prices.

Both ends of a second line must get the same price, although paths to them may leave the first line at different places. A rule with three thresholds, the *gates* 26, 16 and 21, achieves this. Which gate a line gets depends on its period and on the lines before it. Along lines with the same largest period the gates follow a square-free word, so no block of them is repeated directly. The price lies between the exit, rounded up to a whole lap, and that number plus 9. It moves along with the group and is the same for both ends of every other current line ([`Odd/Gates`](Burnside381/Odd/Gates)).

A third fact makes the proof much shorter. **No whole lap lies in the overlap:** two preferred words from $a$ to $b$ and from $o$ to $a$ never contain the same lap at the same place and in the same direction ([`Odd/Frame/Crossless.lean`](Burnside381/Odd/Frame/Crossless.lean)).

## The step for odd exponents

The frame is an induction ([`Odd/Frame/TowerD.lean`](Burnside381/Odd/Frame/TowerD.lean)): if the two rules and the fact about the overlap hold for all laps that are still to come, each stage passes them on to the next one, and then $B(2,n)$ is infinite. The rule of three laps is needed only for laps whose sixth power occurs in a preferred word. Four statements are enough for this ([`Odd/Step/Pieces.lean`](Burnside381/Odd/Step/Pieces.lean)).

Suppose the six-lap rule fails for a later lap $W$. Then a path contains a strip $W^6$, and neither of the other two paths reaches the four copies in its middle. This can only happen because of turns on the way from $a$ to the third point and on to $b$. We look for the last line $X$ with a turn that enters the strip from the left, and the first such line $Z$ on the right. If both exist and only hidden turns lie between them, one point $c$ serves both. The proof also treats one visible turn in between, and the cases in which one or both of these lines are missing. Inside the periodic continuation of $W$ there are runs of laps of the lines that are filled now. The proof depends on the longest one.

* **Short runs,** fewer than 16 laps ([`Odd/Short`](Burnside381/Odd/Short)). In the main case the paths to $c$ give two lines that leave the strip, one seen from the left and one from the right. Comparing how much of the path is left behind each of them shows that they are equal, and then a path would return to its own beginning. The other cases need arguments of their own.
* **Medium runs,** 16 to 25 laps ([`Odd/Medium`](Burnside381/Odd/Medium)). The runs repeat in every copy of $W$. In the ordinary case a line that is misled would have to go through the same block of gates twice in a row, and the square-free word behind the gates excludes this. If the first run is counted from a different place, one more property of this word and a comparison of two exits are needed.
* **Long runs,** 26 laps or more ([`Odd/Long`](Burnside381/Odd/Long)). Here a line sees enough laps to read the point correctly, unless it is itself a copy of the long run. A careful count excludes this, too.

The three-lap rule is proved in the same way ([`Odd/ThreeLaps`](Burnside381/Odd/ThreeLaps)). Its hardest case has three neighboring copies of a long run that are all turned.

**Where 97 comes from.** Write $n=2h+1$. The argument needs $h\ge 48$ in several places at once. Within the inequalities of this method the gates cannot be lowered: with six laps the lowest possible ones are 16, 21 and 26. With these gates the frame works exactly from $n=97$ on, and in one of the last cases the contradiction is $49\le 48$.

## Multiples of 8

For even exponents a new difficulty appears. An element can turn a line around, so the symmetry group of a circle can be a dihedral group, and finite subgroups can become more complicated. The proof controls them with a recurrence for six consecutive conjugates of one element that lie in a common finite subgroup. Lysenok proved it for exponents divisible by 16. Following his argument, the version proved here needs the exponent to be divisible by 8. The comparison of paths uses seven laps for an exchange and fifteen laps for the rule about forks. Readings are controlled by two gates, 34 and 46, which are chosen with the Thue–Morse sequence. This gives all multiples of 8 from 312 on ([`Even/Result.lean`](Burnside381/Even/Result.lean)).

## All exponents

If $d$ divides $n$, then $B(m,n)$ maps onto $B(m,d)$. So it is enough that $n$ has a divisor for which the group is infinite ([`Join.lean`](Burnside381/Join.lean)).

* If $n$ is odd, $n\ge 97$ is enough.
* If $n$ is twice an odd number, $n\ge 194$ is enough.
* If 8 divides $n$, $n\ge 312$ is enough.
* If $n=4d$ with $d$ odd, we need $d\ge 97$, so $n\ge 388$.

The largest number that none of these cases reaches is $4\cdot 95=380$. So every odd $n\ge 97$ and every even $n\ge 382$ is covered. From 306 on, only the ten even numbers $308, 316,\dots,380$ are not covered by these theorems.
