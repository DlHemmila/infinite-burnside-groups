# Long runs in the six-copy step for odd exponents

This is the long-run case of one induction step in the
[odd-exponent proof](odd.md). We use the preferred paths and the two
overlap rules for the current rank to prove those rules at the next rank.
A long run in a later lap occurs in the same position in every copy of
that lap. The cuts made by two other paths therefore test several
translates of the same current line.

## 0. Statement

Fix an odd exponent $n\ge97$. Put

```math
\begin{gathered}
 n=2h+1,\qquad h\ge48,\qquad N=h+1,\\ \ell=16,\qquad F=\ell+10=26,\qquad L=9,\qquad
 f=F+4=30,\qquad J=f-1=29 .
\end{gathered}
```

The three gates, in order of first use, are $F,\ell,\ell+5$, that is,
$26,16,21$. **Start each clock count at the first whole phased lap on
the path from the deciding end.** This applies also when the first line
read has a different period from the observing line. The thresholds for
selecting runs stay fixed as $h$ varies.

Let $W$ be a later lap, of length $v=|W|$. As in the induction,
we consider laps for which $W^6$ occurs in a current preferred word.
Suppose the periodic word with period $W$ contains at least $F$
consecutive phased laps of a current line. Write $a\to b$ for the
preferred path, or for its word when specifying a factorization.
We prove the following for the new paths and any third point $t$.

* **Rule (6).** If $a\to b=P W^6 D$, then $a\to t$ starts with $P W$
  and the next letter of $W$, or $t\to b$ ends with the preceding letter
  of $W$ followed by $W D$.
* **Rule (3).** Suppose $a\to b=P W^m D$, the prefix shared with
  $a\to t$ contains $P W$, and the suffix shared with $t\to b$
  contains $W D$. No three consecutive copies of $W$ are untouched
  by both agreements. One letter of agreement in the three copies
  counts as a touch.

Parts A and B reduce a failure to a comparison at one point or at the
two ends of a single turn. Part C proves (6). With a run of 31 or more
laps, the two-end comparison forces a run of strictly larger period in
letters. Below 31, the deciding sides of translates rule out two large
agreements, and the remaining comparison forces a run longer than 30.

Parts D and E prove (3). Here 36 is the first length at which two losses
of five leave the full price test of 26 laps. We are left with three
consecutive translates. In case **U** a single point has two prescribed
prices. In case **T** the comparison uses the actual endpoints of the
middle turn, whose raw departures differ by exactly $n$.

*Lean.* All filenames below are relative to `Burnside381/Odd/`.
`Step/Pieces.lean` states `LongWork` and `LongLoss` and places them in
the induction. `Step/InsideLoss.lean` reduces the second to `InsideLoss`.
The two conclusions are assembled in `Long/LongField97.lean` and
`Assembly/FinishInside97.lean`.

## 1. Inputs from the groundwork

We use the terminology of Sections 1 and 2 of the odd-exponent proof
and the facts collected there in Section 8.
From here on paths and lines lie in the group *before* the filling. A
marked occurrence specifies a vertex, a direction and a phase. A **mark**
consists of six consecutive whole laps. Keeping a prefix through a
specified part of a path includes every preceding letter. The analogous
convention holds for a suffix.

**G1. Lifts and turns.** A pair is short if its price gap on every
current line is at most $h$. Lift the base to a short pair $a,b$. Denote
the short lifts of the third point from $a$ and $b$ by $u$ and $z$,
respectively. The words to compare are exactly $a\to b$, $a\to u$ and
$z\to b$. The filling gives a row of full turns from $u$ to $z$.

For a visible turn $s\to t$ on a line $T$, the prices occur in the
strict order $s,a,b,t$ or its reverse. Each adjacent price gap is at
most $h$. The distance between $s$ and $t$ is $n$ both in price and in
raw departure. We call these the two spins of the turn. In particular
the price distances from $s$ to $b$ and from $a$ to $t$ are at least
$N$. The price gap of the base is at most $h$ on every line.

**G2. Old path geometry.** We have reversal and the current rules
(6) and (3). By **exchange** (crossing over), if two paths contain the
same directed mark at the same place, the prefix of the first through
the mark followed by the rest of the second is the preferred path
between the new endpoints. Thus two paths with a common source and such
a mark agree up to its end. The dual statement holds at a common
destination. We also use the no-overlap rule **(O)** for current laps.
A preferred $a\to b$ and a preferred $o\to a$ cannot contain the
same directed lap at the same address. We use it also with a remote
point in place of an end.

Current lines have coherent orientations under translation. Use $T^-$
and $T^+$ for the ends toward $a$ and $b$ respectively whenever $T$ has a
run on the base. Either can be its deciding source $o_T$. Computations
with an end mean a sufficiently remote representative, taken beyond all
the finite tests in question. Between remote opposite representatives
the intervening path is on the line in its middle, with arbitrarily long
line segments on either side of any fixed central interval. A marked
occurrence on a path determines the line and the contiguous run there.
In particular two marks of that line on the path continue on that line
between them, and it cannot occur in both directions. Paths to the
forward end continue along the line from the mark. Paths from the back
end agree with the suffix starting at the mark. These are the ray and
exchange properties of the groundwork.

Different current lines share at most five consecutive whole laps of
either. If $r(T)\le r(H)$, where $r$ denotes the period in letters, $T$
contains **no** whole lap of $H$ unless the lines coincide. This uses the
unbordered lap and phase uniqueness at equal period. $W$ is unbordered,
contains a current mark, and cannot lie in a current line. Indeed
its internal mark would identify that line, and the shorter period of
the line would give $W$ a border. We use these facts also on
subintervals of the periodic word of $W$.

**G3. Departures and prices.** In letter coordinates increasing from
$o_T$, let $e_T(t)$ be the letter departure, and
$D_T(t)=\lceil e_T(t)/r(T)\rceil$ the rounded departure with phase
origin fixed. Let $p_T(t)$ be the integer price. For $H\ne T$ write

```math
  D_T(H)=D_T(o_H),\qquad P_T(H)=p_T(H^-)=p_T(H^+).
```

Call $D_T(H)$ the **sight** of $H$ on $T$. It uses the deciding
source of $H$, even though the two ends of $H$ have the same price on
$T$. We use the following band and projection estimates.

1. $D_T(t)\le p_T(t)\le D_T(t)+L$, also for ends. Equal **letter**
   departures measured from either one end of $T$ give prices within $L$.
   For the opposite end this is the common band estimate. The two
   letter exits to one target, measured from opposite ends, satisfy a
   one-sided width bound. More precisely, in
   the deciding coordinate the path going *up* to $t$ runs to
   $e_T(t)$. The path going *down* to $t$ runs to a coordinate
   $\bar e$ with $\bar e\le (D_T(t)+3)r(T)$.
2. Let $\kappa(T)$ be the number of whole phased laps of $T$ on the
   base. A raw gap of at least $j+4$, for $j\ge6$, puts $j$ whole
   laps of $T$ on the base. Thus whenever the gap is at least ten,
   or the base already has a mark of $T$, we have

   $|D_T(a)-D_T(b)|\le \kappa(T)+4 .$

   Here is the signed estimate we use. Orient the base in the deciding
   direction, reversing it if necessary. If its marked run goes from
   phase $q$ to phase $q+k$, the letter exit to the forward target is
   at least the final cut by the ray property. The exit to the source
   is strictly before cut $q+1$, by (O) on the first lap. Thus the
   raw separation is at least $k-1$. This argument uses (O) for
   the source bound. Width alone is a one-sided estimate.
3. If $|D_T(H)-D_T(t)|\ge10$, then
   $|p_H(t)-P_H(T)|\le9$. At distance at least $f$ equality
   $p_H(t)=P_H(T)$ holds. The first comparison sees six laps, the
   second sees $F$, allowing three for width and one for rounding.
   In particular $|p_T(t)-P_T(H)|\ge f+9$ suffices for equality,
   since the two upward errors differ by at most nine.
4. A line is visible when the two base bands are disjoint. On a visible
   $H$ the base departures differ. Consequently $D_T(H)$ is in the
   interval spanned by the two base departures on $T$ enlarged by nine
   at each end. Otherwise $a$ and $b$ are both at least ten from the sight
   on the same side and have the same departure on $H$. No point is
   beyond both base departures by ten or more on two distinct visible
   lines at once (the band conflict lemma).

We will also use the ray form of the width estimate. From the deciding
source of an observer $H$ the path to $t$ follows the appropriate direction
on $T$ for at least $j$ counted laps if

```math
 |D_T(t)-D_T(H)|\ge j+4,\qquad j\ge6 .
```

Here is the count. Put $w=D_T(H)$. If $D_T(t)\ge w+j+4$,
the route from $o_H$ up $T$ has entered $T$ by phase $w+3$.
The exit to $t$ is strictly past phase $w+j+3$. If instead
$D_T(t)\le w-j-4$, the downward route has entered by phase
$w-1$ in the decreasing direction, since the upward departure
to $o_H$ is strictly above it. The downward exit to $t$ is at or
below phase $w-j-1$. In either case exchange through these $j$ laps
gives the assertion. In particular at $j=6$ the departure from $H$
is fixed because $H$ cannot carry a $T$ mark. At $j=F$ G4 fixes the
price. This explains the use of the deciding sight in G3.3.

**G4. Clocks.** Both ends of a line have the same price as seen from
another line. Following either through $F$ counted laps gives that price. Prices
are raw or raised by the gate rule. We state the precise first-step
alternatives in E1. The gate estimates use

```math
                 6+10=\ell,\qquad \ell+10=F
```

with **no slack in either**. We take existence and consistency of these
readings from the groundwork.

**G5. Reduction of the row.** A hidden turn preserves the prices of
every visible line. After these turns are suppressed there are at most
three visible turns. If there are none, either $u=z$ or there is a
pivot line on which $u$ and $z$ are beyond both base departures by at
least ten, on opposite sides. These are the row and pivot results of
the groundwork. Here a hidden line means one whose two base bands
meet. We use a pivot only through these two outside positions.
For the visible-row hypotheses,
$2L\le f\le4L,\ 5L\le h,\ f+2L=48\le N$. For the hidden pivot
$3L+9\le h,\ N-18-9\ge22$. Part A derives the bounds on the outer
arms and the sights of the middle line.

*Lean.* For the lift and row reduction see `Frame/Chain111.lean`,
`Frame/TriangleN.lean`, `Frame/ThreeTurns.lean`, `Step/BaseLaps.lean`
and `Step/Pivot.lean`. The estimates in G2 and G3 use
`Frame/NoReturn.lean`, `Frame/Crossless.lean`, `Frame/Error10.lean`,
`Frame/Views.lean`, `Step/KeptCopy.lean` and `Step/ThirdLine.lean`.
The clock is developed in `Gates/CountD.lean`, `Gates/RuleD.lean`,
`Gates/LawsD.lean` and `Gates/ModelD.lean`.

**Check of the opposite-end estimate at the low gate.** We include
this detail of G3.1 since it is used in both directions of the first
screen. Put $r=r(T)$ and $B=\lceil\bar e/r\rceil$ in the coordinate
of $T$. We claim $B-3\le p_T(t)\le B+6$. The lower bound follows
from the width estimate.
For a raw reading, a letter exit $e\ge(B+6)r$ would put the
six laps from $B$ to $B+6$ on both paths to $t$ from the $T$ ends.
Reverse the path from the opposite end and splice through the mark
onto the path from the deciding source. This would put the mark on
the path from $t$ to itself. Thus $e \lt (B+6)r$, sufficient after rounding.

If the price is raised, $t$ follows a root $R$ toward its front end for
at least $\ell$ laps. The letter exit from the deciding source
is the same as to the front, since $T$ cannot carry the $R$ mark. The
raising value must therefore come from the back end of $R$. From the
opposite $T$ source the exits to $t$ and the $R$ front are also equal.
Indeed cut both displays from the deciding source at that opposite
source. The path between the $T$ ends cannot keep the first six $R$ laps.
Apply (6) on $R$ laps 6 through 11 of each display. Both resulting
paths from the opposite source retain $R$ laps 11 through 16 at the
same address. These are **exactly six**. Exchange gives identical
prefixes through them and hence the same exit from $T$. Now a deciding
letter exit to the $R$ back at least $(B+6)r$ would put the six $T$
laps from $B$ to $B+6$ between the $R$ ends by exchange, impossible
on $R$. This proves the claim. The interval $[B-3,B+6]$ has width
nine, as required at a fixed opposite-end departure. In this argument
we choose all remote representatives simultaneously.

## A. Reduction to one point or the two ends of a middle turn

### A1. The two tests on each side of an adjacent pair

*Lean.* `Step/Reduce.lean` proves `Turn.arm` and `ChainOf.few`.
`Step/EndArms.lean` retains the outer spins in `ChainOf.ends`.

Consider consecutive visible turns on $T$ and $H$, with any number of
hidden turns between them. Write $s\to t$ for the turn on $H$. Then
$s$ has the finish price on $T$. Thus

```math
 |p_T(s)-p_T(a)|\ge N,\qquad p_T(s)\ne p_T(b).
```

The lines are distinct. On $T$ the finish price is within $h$ of
$p_T(b)$, while a start would be at least $N$ away. We claim

```math
 \begin{gathered}
 |p_H(t)-p_H(b)|\ge10,\\ D_H(t)\text{ lies at least }10\text{ beyond both base departures on }H .
 \end{gathered}
 \tag{A1}
```

Suppose one of the two assertions fails. Then $|D_H(t)-D_H(b)|\le18$.
Failure of the price bound costs one reading error. If the departure
bound fails, the distance is at most nine. Indeed
$t$ is at least $N-9$ beyond $a$ in the direction of price order. Failure
therefore puts it at most nine beyond $b$, and the strict $b,t$ price
order allows at most eight in the other direction.

The sight $D_H(T)$ is within nine of the base interval, whose length
is at most $h+9$. Since $|D_H(s)-D_H(t)|=n$,

```math
 |D_H(s)-D_H(T)|\ge n-18-(h+9)-9=N-36\ge13 .
```

At distance ten, G3.3 gives $|p_T(s)-P_T(H)|\le9$. Hence
$|p_T(a)-P_T(H)|\ge N-9\ge40\ge f+9$, so $P_H(T)=p_H(a)$.

* In the price failure, both $s$ and $b$ are at price distance at least
  $N-9$ from $a$ on $H$. This follows for $s$ by subtracting the $b,t$
  and $a,b$ gaps from the full turn, and for $b$ from the $a,t$ gap.
  Since $N-9\ge f+9$, G3.3 reads both at $P_T(H)$ on $T$. This
  contradicts $p_T(s)\ne p_T(b)$.
* In the raw failure, the distance from $D_H(T)$ to $D_H(t)$
  is at least $N-9$ by $P_H(T)=p_H(a)$. So its distance to
  $D_H(b)$ is at least $N-18$. Its distance to $D_H(s)$
  is also at least $n-9-(h+9)=N-18$, using the nine from $t$ to $b$
  and the price of $a$ for $T$. Both bounds are at least $31\ge f$.
  Again the two prices on $T$ coincide.

This proves (A1). Apply it also to the reversed row. Thus with at least
two visible turns, $X$ the first and $Z$ the last, we have the two fences

```math
       |p_X(u)-p_X(a)|\ge10,\qquad |p_Z(z)-p_Z(b)|\ge10 .
       \tag{A2}
```

Hidden turns preserve precisely the prices used here. With one visible
turn the outer price arms sum to $n-|p_X(a)-p_X(b)|\ge N$.
Reflect the picture to get the left fence if needed.

### A2. Replacing an extreme point by an end

*Lean.* `Step/ReduceReal.lean`, `Beyond.end_of`.

Suppose $D_T(t)$ lies at least ten beyond both base departures. In
testing the common prefix of $a\to t$ with $a\to b$ and the common
suffix of $t\to b$ with $a\to b$, one may replace $t$ by the end
of $T$ in that direction. Both cuts stay in place.

In the increasing case put $B=\max(D_T(a),D_T(b))$. The routes
from $a$ and $b$ toward the increasing end have entered $T$ by phase $B+3$.
The exit to $t$ is strictly beyond $B+9$. Thus the **same** six
laps from $B+3$ to $B+9$ are available on both routes to $t$,
by crossing the rays on $T$. In the decreasing case put
$A=\min(D_T(a),D_T(b))$. The exits from the deciding source to
$a$ and $b$ are strictly beyond $A-1$, and the downward exit to $t$ is
at or below $A-7$. Use the six laps from $A-1$ down to $A-7$.
There is **no spare lap** in these marks. Exchange makes the paths to
$t$ and the corresponding end agree through the mark from either base
endpoint. Neither comparison with the base can run through that mark.
In the increasing case the base target would have to exit too late.
In the decreasing case the reversed comparison would carry an increasing
lap also on the route from $o_T$ to that target, against (O).
This proves the assertion for the entire common prefix or suffix.

### A3. Actual middle endpoints and the two sights

*Lean.* `Step/Reduce.lean` proves the price and sight bounds for
`Points`. `Step/ReduceReal.lean` gives `Points.ends`, `outer_runs`,
`middle_run`, `middle_run_one` and `middle_run_two`.

With two visible turns take a point between them. Its prices on $X$ and
$Z$ are the finish and start prices respectively. With three visible
turns $X,Y,Z$, take the **actual** start $c$ and finish $c'$ of $Y$.
The $X$ price of $c$ and the $Z$ price of $c'$ are the two required ones.
If either outer price stays fixed across $Y$, one endpoint supplies both.
Henceforth a *single point* $c$ means a point with both prescribed prices.
In the *two-point* case both prices change across $Y$.

Apply (A1) in both directions. Each of $c,c'$ lies at least ten
beyond both base departures on $Y$. They lie on opposite sides.
Indeed the price order puts $c$ on the $a$ side of $b$ and $c'$ on
the $b$ side of $a$, with cross gaps at least $N$. Passing to raw
departures can reduce either gap by at most nine. By A2 we may use
opposite ends $y,y'$ of $Y$ for the cuts. We retain $c,c'$ themselves
for the price and spin calculations.

The conflict lemma applied at $c$ to $X,Y$ and
at $c'$ to $Y,Z$ shows that the outer raw arms are small. In detail,

```math
 |D_X(c)-D_X(b)|\le9,\qquad |D_Z(c')-D_Z(a)|\le9 ,
```

by the raw failure argument of A1. On each outer line the raw base
gap is therefore at least $N-9-9\ge31$. By G3.2 both outside runs
have at least $N-9-9-4=h-21\ge27$ laps. The corresponding price gaps
$|p_X(c)-p_X(b)|$ and $|p_Z(c')-p_Z(a)|$ are at most 18.

In this two-point case

```math
 |D_Y(c)-D_Y(X)|\le J,\qquad |D_Y(c')-D_Y(Z)|\le J. \tag{A3}
```

For if the first distance is at least $f$, $p_X(c)=P_X(Y)$. Since
$p_X(c')\ne p_X(c)$, $D_Y(c')$ is within $J$ of $D_Y(X)$.
But $D_Y(c')$ is at least $N-9$ from $D_Y(a)$.
Thus $a$ is at least $N-9-J\ge11$ from that sight, putting $p_X(a)$
within nine of $P_X(Y)$, contrary to the $X$ finish price. The second
inequality follows by reversing the row and base.

The sights are within nine of the base interval. Call the first exact
when $D_Y(X)=D_Y(a)$, the second exact when $D_Y(Z)=D_Y(b)$.
With $j$ exact sights, the distance between the two sights is at most
$|D_Y(a)-D_Y(b)|+(2-j)L$. By the raw spin and (A3),
$|D_Y(a)-D_Y(b)|\ge n-2J-(2-j)L\ge21$. Hence G3.2 gives

```math
 \kappa(Y)\ge n-2J-(2-j)L-4
 \ge \begin{cases}
 17 & j=0,\\ 26 & j=1,\\ 35 & j=2 .
 \end{cases}
    \tag{A4}
```

We use these bounds with the original points. Substitution by a point
of equal price would lose the raw spin.

### A4. A frequently used size test

*Lean.* `Step/Reduce.lean`, `Spent.raw_far` and `Spent.base_far`,
and `Step/ReduceReal.lean`, `Spent.run`.

For any point $c$ with the $X$ finish price we have

```math
 p_X(c)\ne p_X(b),\qquad |D_X(c)-D_X(a)|\ge N-9.
```

In particular if $D_X(c)=D_X(b)$, then

```math
              \kappa(X)\ge N-9-4=h-12=:H\ge36. \tag{A5}
```

The right-hand version uses a point with the $Z$ start price. For a
single visible $X$ use $c=z$ after orienting the fence to the left.
The final suppressed turns keep the $X$ price.

## B. Moving whole marked intervals across the strip

### B1. Copies and edges

*Lean.* `Long/LongCircle.lean` gives the length and offset bounds.
`Long/LongB1.lean` treats placements, distinctness, orientation and
clipping.

For (6) suppose both conclusions fail. The prefix of $a\to u$
in the base ends at or before the end of the first $W$. The suffix
of $z\to b$ begins at or after the beginning of the last $W$. Call
the intervening **four** copies missed. For (3) suppose three consecutive
copies are untouched. We have $m=i+3+j$ with $i,j\ge1$. The left
agreement ends at or before edge $iv$, the right one starts at or
after $(i+3)v$, measured from the strip start. In addition $u$ keeps
the very first $W$ and $z$ the very last. There is no assumption that $u$
keeps all $i$ or $z$ all $j$.

Number the missed copies locally from $1$ to $d$, where $d=4$ for
(6) and $d=3$ for (3). The adjacent copies have indices $0$ and $d+1$.
Thus the six copies in (6) are numbered $0$ through $5$ here. The
corresponding five in (3) may be part of a longer strip. Choose a
maximal occurrence $S=U^k$ of a current phased lap in the periodic
word, $r=|U|$, $k\ge F$. Maximal here means no further *whole*
$U$ on either side at that location. We specify the choice among runs
in C and D. Denote its translates by $S_i$, using the same symbol
for the line of a marked translate.

Measure the start of $S_i$ by its signed offset $s$ from the start of
copy $i$. Choose the representative of $s$ modulo $v$ so that

```math
                kr\le v,\qquad -r \lt s,\qquad s+kr \lt v+r. \tag{B1}
```

First $r \lt v$. For $r \gt v$, $U$ would have the border from period $v$,
and for $r=v$ a current line would contain $W$. If $kr \gt v$,
write $v=qr+t$, $0\le t \lt r$. For $t \gt 0$, comparing positions
$v$ apart over the initial $r-t$ letters gives a border of $U$ of
length $r-t$, since $kr-v\ge r-t$. For $t=0$, the full
circle of $W$ is $r$-periodic and $W$ has a border. This proves the length
bound. Now reduce the starting offset modulo $v$. If the run
ends at or beyond $v+r$, its start exceeds $v-r$, since otherwise
the last $r$ letters of $W$ agree with its first $r$ letters by periodicity
of $U$ across that edge. Move the start back by $v$. This proves (B1).
The cut is unique for the given occurrence since the interval of
possible starts has length $v-(k-2)r\le v$, with strict endpoints.
Thus the first whole lap of each missed placement ends strictly after
its left edge, and the last begins strictly before its right edge.
Every missed placement is present in full. At either outside edge at
most a proper part of one lap is clipped. We can always keep at least
$k-1$ whole laps there.

The marked lengths on the base in the missed positions are exactly $k$.
There is room in the strip to test one additional lap at either end,
by (B1) and the flanks, and maximality forbids it. Two consecutive
placements have distinct lines. A single run through both
would have period $r$ over at least $v+r$ letters. Comparing letters
$r$ apart throughout one full period $v$ would then make the entire
periodic word $r$-periodic, giving $W$ a border. The same argument
applies to more distant placements.
All these translated lines have the same deciding side.

### B2. Splitting one current run

*Lean.* `Long/LongSplit.lean` proves the exchange estimates,
`Long/LongB2.lean` the splitting and order estimates, and
`Long/LongScreens.lean` the count form `Tile.countsB2`.

For a run of $k$ whole laps, let $p$ count the initial laps retained
on $a\to t$, and $q$ the final laps retained on $t\to b$. Take the
largest such counts, zero if absent. The same convention applies to any base
and to remote points. Then

```math
 \begin{array}{ll}
   p=0\ \Longrightarrow\ q\ge k-5,&
   q=0\ \Longrightarrow\ p\ge k-5,\\ p,q\gt 0\ \Longrightarrow\ p+q\ge k-4 .
 \end{array} \tag{B2}
```

The first line follows by applying (6) to the initial or final six
laps when $k\ge6$. For $k\le5$ it is immediate. For the second,
only the two laps adjacent to the cuts can be partially touched.
Five missing whole laps would leave the middle three completely
untouched, against (3). In particular if
$p\le10,\ k\ge26$, then $q\ge k-14$. Indeed $q$ cannot be zero,
and $p=0$ is stronger. All bounds carry the entire outer tail.

Marked runs on distinct lines have their starts and finishes in the
same strict order. Indeed, if one contained the other, it would contain
a mark of the other line. Write $U \lt V$ when $U$ precedes $V$ in this order.
Runs can overlap, so we use the following precise consequences.

* Suppose $U$ precedes $V$, $U$ has at least eleven laps and $V$ at least
  six. The end $V^+$ shows all of $U$ from $a$. For $V^-$ the
  suffix test on $U$ can show at most five whole laps. Indeed the path
  from that end to $b$ runs on $V$ up to the end of the $V$ mark and the
  tested laps of $U$ finish before that cut. The prefix count on $U$
  cannot be zero, since $11-5=6 \gt 5$. This is the exact threshold
  for this argument. If the suffix count is positive (B2) loses at
  most $5+4=9$ from $a$. If zero it loses at most five, in particular
  whenever $r(V)\le r(U)$. The same holds with sides reversed.
* With a third run of at least 15 laps strictly between them, either
  end of $V$ shows all of $U$ from $a$. At least $15-9=6$ laps of the
  intervening run survive, **exactly a mark at the lower bound**.
  Those six cannot end within $U$. This explains why order alone on
  two overlapping runs would not justify taking the whole earlier one.
* A prefix retaining $i$ laps of $U$ from $a$ and a suffix retaining
  $k-j$ toward $b$ have $i-j$ common laps when $i \gt j$. Six of these permit
  exchange. For example, if $a\to c$ gives the prefix and
  $o_X\to b$ the suffix, $X\ne U$, the splice $o_X\to c$
  agrees with $o_X\to b$ through the mark. The $X$ exit occurred
  before its end, as $X$ cannot carry the mark. Thus
  $D_X(c)=D_X(b)$. With $F$ common laps the prices agree by G4.
  With the other source of $X$, six common laps still give prices
  within nine by G3. Reversing the splice compares the destinations
  on the other side. No exchange at a single shared lap is used.

### B3. No visible turn and a single visible turn

*Lean.* `Step/Strip.lean` and `Step/InsideLoss.lean` treat the empty
row. `Long/LongB3.lean` and `Long/LongScreens.lean` give the two
screens and `SecondScreen97.tableB3`. See also `Joint97.single` in
`Long/LongMiddle.lean`.

With no visible turn, $u=z$ is impossible. Both counts on $S_1$
would be zero, against (B2).
For a pivot, replace $u$ and $z$ by its two ends by A2. Call them $y,y'$.
The path to $y$ misses the first lap of $S_1$ from $a$, so $y\to b$
keeps its last lap and everything after it. On this path split the
last six laps of $S_d$ at $y'$. Since $y'\to b$ misses its last
lap, $y\to y'$ keeps the last lap of $S_1$, all of $S_2$, and a
lap of $S_d$. The fixed part is on the pivot line. Indeed the addresses are
fixed by the suffix toward $b$. The representatives escape every fixed
ball along the opposite periodic rays, so these addresses are outside
the bounded end pieces of the path between the representatives. The mark of $S_2$
identifies the pivot with that line. It cannot contain the displayed
lap of the distinct equal-period $S_1$.

For the remaining cases use the left fence of (A2) and the point $c$
with the $X$ finish price. Denote by $p_i(c)$ the number of laps on
$S_i$ retained from $a$, and by $q_i(c)$ those from $b$. These are
word counts, distinct from prices $p_X$.

**First screen.** If $X\ne S_1$, either end of $X$ shows at most ten
laps of $S_1$ from $a$. Indeed $u\to b$ keeps $k-5$ since
$a\to u$ misses the first lap. Eleven from the $X$ end would give
$11-5=6$ common laps, **no slack**, hence prices of $u$ and $a$ within
nine on $X$, contrary to the fence. Both ends of $X$ therefore show at least
$k-14$ of $S_1$ toward $b$ and all of $S_2$. In particular
$X\ne S_2$, since an end of $S_2$ would show all of $S_1$
from $a$. If $X=S_1$, either $X$ end shows at least $k-5$ of $S_2$
toward $b$ by the equal-period comparison in B2.

**Second screen.** Compare the deciding source of $X$ to $c$ by B2. We
obtain

```math
 \begin{array}{c|c|c}
 & p_2(c)\text{ at most}&
 \text{extra test}\\ \hline
 X\ne S_1&F-1=25&
 p_1(c)\ge20\ \Longrightarrow\ \kappa(X)\ge H\\ X=S_1&F+4=30&
 p_2(c)\ge11\ \Longrightarrow\ k\ge H .
 \end{array} \tag{B3}
```

Indeed $p_X(c)\ne p_X(b)$, so $F$ common laps on $S_2$ are
impossible. For the extra tests the overlaps $20-14=6$ on $S_1$
and $11-5=6$ on $S_2$ are **exactly sufficient** for equal
deciding departures and (A5). In the second row $X$ has exactly $k$ laps
by B1. All these statements reverse for $Z$, starting at $S_d$, with
$c'$ or the single $c$ as required.

With only one visible turn take $c=z$. Its right miss on $S_d$
forces all of $S_2$ from $a$ by (6). In the first row $k\ge F$
contradicts the cap. In the second $k\ge11$ first forces
$k\ge H\ge36$, contradicting the cap 30. Thus we may use both
fences and the one- or two-point alternative of A3.

## C. Four missed copies prove (6)

There are two inner placements, $S_2$ and $S_3$. Write $c'=c$ for
a one-point comparison. In the two-point case we will use the following
order test on the middle line $Y$.

Suppose $q_3(c') \lt k$ and $Y\ne S_2$. Every marked interval of $Y$
on the base follows $S_2$ in the order of starts and finishes. For if
one preceded $S_2$, either end of $Y$ would retain at least $k-9$
laps of $S_2$ toward $b$ by B2. Even one retained lap includes all of
$S_3$ in the suffix. This contradicts the cut of $c'$ by A3.
Reflecting, $p_2(c) \lt k$ and $Y\ne S_3$ put every such interval before
$S_3$. We can apply the test first to a short mark and later to a
longer interval on the same line.

*Lean.* `Long/LongRow.lean` and `Long/LongMiddle.lean`,
in particular `Joint97.beyond`.

### C1. Some run has at least $F+5=31$ laps

*Lean.* `Long/LongMiddle.lean`, `Joint97.longer` and `Joint97.exact_sight`,
and `Long/LongC1.lean`, `Joint97.large`.

Choose $S$ of largest **period in letters** among such runs, maximal at
its location. Each occupied word fits in a circle of length $v$, so
the choice is finite. We claim

```math
                p_2(c)\le k-6,\qquad q_3(c')\le k-6. \tag{C1}
```

At $k\ge F+10$ use $F+4\le k-6$. At $F+5\le k \lt F+10$, use $F-1\le k-6$
if $X\ne S_1$, and the cap ten otherwise, since $k \lt H$.
Reflect for the other bound. The two numerical cap comparisons have
**no slack at $k=36$ and $k=31$** respectively.

Apply (6) on the last six of $S_2$. The left prefix cannot include
even the first of those whole laps, so $c\to b$ includes the last
lap and all of $S_3$. This contradicts (C1) for one point.

For two points, (A4) gives a run of at least 17 laps on $Y$.
If $Y=S_2$, either end of $Y$ retains at least $k-5$ laps of $S_3$
toward $b$ by the equal-period estimate of B2, contrary to (C1).
Reflection excludes $Y=S_3$. The order test puts every marked
interval of $Y$ strictly between $S_2$ and $S_3$ in the order of
starts and finishes.

We claim $r(Y) \gt r$. If $r(Y)\le r$, B2 gives both ends of $Y$ at
least $k-5$ laps on $S_2$ from $a$, again contradicting (C1).
Without the period restriction B2 still gives both ends at least
$k-9$ laps of $S_2$ from $a$ and $k-9$ of $S_3$ from $b$.

The deciding source of $X$ retains at least $k-5$ laps of $S_2$
toward $b$ by the first screen. Thus $a\to o_Y$ and $o_X\to b$
overlap there in at least $k-14\ge17$ laps. Exchange, read backwards
from $o_Y$, gives $D_Y(X)=D_Y(a)$ since $Y\ne S_2$. Reflection
on $S_3$ gives $D_Y(Z)=D_Y(b)$. Both sights are exact, so (A4)
gives $\kappa(Y)\ge35$.

Apply the order test to these 35 laps. Their first cut follows the
start of $S_2$ and their last cut precedes the end of $S_3$, so all
35 lie in the periodic strip. This gives a run of at least $F+5$ laps
of strictly larger period than $r$, contrary to the choice of $S$.

### C2. All runs have at most $F+4=30$ laps

*Lean.* `Long/LongEdge.lean`, `Long/LongMiddle.lean` (`Joint97.identify`)
and `Long/LongC2.lean` (`Joint97.small`). `Long/LongWork97.lean`
combines the cases and `Long/LongField97.lean` supplies `long_field97`.

Choose any maximal $S$ with $k\ge F$. We first prove

```math
    p_2(c)\ge11\ \Longrightarrow\ X=S_0\text{ with deciding source toward b}. \tag{C2}
```

The notation $S_0$ refers to the line determined by its available
part. There may be additional laps outside the strip.

Indeed $X=S_1$ is excluded by (B3) since $k \lt H$.
The cut shows all of $S_1$, so the first row of (B3) gives
$\kappa(X)\ge H$. The $X$ run is earlier than $S_1$ because a
later line has an end that sees all of $S_1$ from $a$, against
the first screen. It ends before the end of $S_1$. Since $H \gt 30$,
its first whole lap must start before the strip, or its whole marked
interval would give a forbidden long run in the periodic word. This
is a test on whole laps even if the line starts with a partial lap.

The path $X^-\to b$ contains the base suffix **from the beginning
of the $X$ mark**, before the strip, so it sees all of $S_1$. As $c$
shows all of $S_1$ from $a$ this would force $p_X(c)=p_X(b)$ if
$o_X=X^-$. Hence $o_X=X^+$.

Suppose $X\ne S_0$. At least $k-1$ complete laps of $S_0$
are available in the strip. Apply (6) to the last six of them with
third point $X^+$. Reaching the first of these six from $a$ would
put at least $k-6$ whole laps of $S_0$ on $X$, since the path
toward $X^+$ is already running on $X$ before the strip. This would
identify $X$ with $S_0$. Thus $X^+\to b$ contains all of
$S_1$, again freezing the price. This proves (C2).

The right-hand test at eleven would force $Z=S_5$ with deciding
source toward $a$. The two conclusions cannot coexist by coherence
under translation. After reflection assume $p_2(c)\le10$.
Also $q_3(c') \lt k$, by the right cap $F-1$ or the test at eleven
if $Z=S_4$. A single $c$ is impossible since (B2) on $S_2$
leaves at least $k-14$ on the right and then all of $S_3$.

For two points we again have at least 17 laps of $Y$ on the base.
If $Y\ne S_2$, the order test puts those laps after $S_2$. Both ends
of $Y$ would then retain at least $k-9\ge17$ laps of $S_2$ from $a$,
contradicting $p_2(c)\le10$. Thus $Y=S_2$. Let $y,y'$ be the
corresponding ends from A3.

Now $y'\to b$ keeps at least $k-5$ of $S_3$, so $Z=S_5$
with deciding source toward $a$. We compute both exact sights.

* Each $Y$ end keeps at least $k-5$ of $S_1$ from $a$. If $X\ne S_1$,
  the deciding source of $X$ sees at least $k-14$ on $S_1$ toward $b$.
  If $X=S_1$, it decides from the side of $a$ by the just established
  choice on $Z$, so it sees the whole of $S_1$ toward $b$. Either
  way at least $k-19\ge7$ common laps give $D_Y(X)=D_Y(a)$.
* On the right, either $Y$ end keeps at least $k-5$ of $S_3$
  toward $b$. The $Z$ end keeps all of $S_3$ from $a$ because $S_4$
  intervenes. Thus $D_Y(Z)=D_Y(b)$.

By (A4), $\kappa(Y)\ge35$, whereas the maximal interior placement
$S_2$ has only $k\le30$. This proves (6) in the long-run case.

## D. Three missed copies reduce (3) to U and T

Set the **fixed** cutoff $K=F+10=36$. If there is any run of at least
$K$ laps in the periodic word, choose one of largest period in letters
and extend it maximally at its location. Otherwise extend any run of
at least $F$ laps maximally. Thus $F\le k \lt K$ implies that the periodic
word has no run of $K$ laps. We use $H=h-12\ge K$, with equality at
$h=48$.

Orient the row once for all of D and E. If necessary reverse the base,
the strip and the row of turns together, interchanging $a,b$ and $u,z$,
swapping the outer turns, and indexing the three missed placements
in reverse order. The cuts, period choice and spins are preserved.
By coherence we may thus take the deciding source of **every**
translate $S_i$ to be its $b$-side end $S_i^+$. In particular
$a\to S_i^+$ retains its entire placement. We use this asymmetry
in D3.

*Lean.* `ThreeLaps/D97Row.lean` supplies `SelectD97.choose` and
`DRow97.flip`. See `Faced.home` in `ThreeLaps/CopyFacts.lean` and
`DRow97.closeEnds97` in `Assembly/FinishInside97.lean` for the
orientation.

### D1. Excluding an earlier $X$

*Lean.* `Step/Inside.lean`, `only_inside`, and `ThreeLaps/D97First.lean`,
`DRow97.earlier` and `DRow97.owns_first`.

Suppose $X\ne S_1$ and $p_1(c)\ge20$. By (B3), $\kappa(X)\ge H$.
The first screen puts $X$ before $S_1$, since an end of a later
marked line would see all of $S_1$ from $a$.

These $H$ whole laps lie in the strip. This is the instance of the
inside-line lemma used in D1, and follows directly from the first kept
copy. The run ends before the end of $S_1$. If the
first whole lap began at or before the strip, the line would have to
leave before the end of the first $W$, since it cannot contain $W$.
The common prefix toward $b$ and $u$ would contain the mark and the
first letter off $X$. Exchange from $X^-$ would give identical letter
exits to $b$ and $u$, hence prices within nine. But $u$ has the start
price, at distance at least $N$ from the price of $b$. This proves the
claim. The last turn has the reflected proof using the last kept copy.

Consequently, for $X\ne S_1$ we have

```math
 \begin{array}{ll}
 k \lt K:& p_1(c)\le19,\\ k\ge K:&p_1(c) \lt k-5 .
 \end{array} \tag{D1}
```

The first assertion follows from $H\ge K$ and the choice of $S$.
For the second, seeing $k-5$ would in particular show twenty and put $X$ inside with
$r(X)\le r(S)$ by the period choice. B2 would give the deciding
source of $X$ at least $k-5$ on $S_1$ toward $b$. The overlap is

```math
                  k-10\ge K-10=F .
```

There is **no slack at 36**. The high gate gives $p_X(c)=p_X(b)$,
contrary to A4. The reverse assertion holds for $Z\ne S_3$.

It follows that in the lower range $p_2(c),q_2(c')\le10$.
For $X\ne S_1$ one cannot reach past the incomplete $S_1$.
For $X=S_1$ use (B3) and $k \lt H$. Reflect at the other side.
In the upper range both counts are at most $F+4=30$ by (B3),
leaving at least six missing at each respective end. **At 36
exactly six may remain.**

### D2. One point

*Lean.* `ThreeLaps/D97First.lean`, `DRow97.one`, with the one-point
alternative of `ChainOf.ends` in `Step/EndArms.lean`.

For $k \lt K$, two positive counts would give $k\le10+10+4=24 \lt F$
by (B2), and a zero would give $k\le10+5$. For $k\ge K$ split
the last six of $S_2$ at $c$. Its right test keeps the last lap and
therefore all of $S_3$. Splitting the first six forces the left
test to keep all of $S_1$. By (D1) the lines are $X=S_1$,
$Z=S_3$. Write $Y=S_2$ for the intervening copy. This is **U**.
This also covers three visible turns when one endpoint of the
middle turn supplied both prices in A3. We use only those prices and
the outer spins.

### D3. Two points

*Lean.* `ThreeLaps/D97Middle.lean` proves `DRow97.two` using the
orientation-independent comparison in `ThreeLaps/D97Shift.lean`.
With the orientation fixed first, `Faced.home` in `ThreeLaps/CopyFacts.lean`
gives the left-hand comparison directly.

The actual middle turn is on $Y$, with $\kappa(Y)\ge17$ by (A4).
Its ends realize the cuts, both of which miss at least one lap of
$S_2$. If $Y$ precedes $S_1$, the intervening $S_1$ makes the
right test on $S_2$ complete by B2. If $Y$ follows $S_3$, the left
test is complete. Thus $Y$ is between $S_1$ and $S_3$ inclusive.
Equality with $S_1$ would give $q_2(c')\ge k-5$, exceeding ten
in the lower range and 30 in the upper range. Equality with $S_3$
is excluded by the left test.

**If $S_1 \lt Y \lt S_2$**, B2 gives $q_2(c')\ge k-9$. This exceeds ten
even in the lower range, forcing $k\ge36$. Now $q_2(c')\ge27 \gt F-1$,
so the reflected first row of (B3) forces $Z=S_3$. Its deciding source
is $Z^+$. Since $a\to Z^+$ retains $S_3$, it already contains all of
$S_2$. The overlap with $c'\to b$ on $S_2$ has at least $27 \gt F$ laps.
Exchange and the high gate give $p_Z(c')=p_Z(a)$, impossible for the
start of the turn on $Z$.

**If $S_2 \lt Y \lt S_3$**, the left count satisfies $p_2(c)\ge k-9$.
The same numerical tests give $k\ge36$ and $X=S_1$. This time
$a\to X^+$ reaches the first placement. We need information on
$X^+\to b$ instead, so we use the periodic word. Translate the 17-lap interval of $Y$
back by $v$ letters. Its start lies strictly between the starts of
$S_1$ and $S_2$, and its finish strictly between their finishes.
It is therefore still in the strip. Its line differs from both
neighbors. On $S_1$ it would extend past the last whole lap of $S_1$,
and on $S_2$ it would begin before the first whole lap of $S_2$.
Either would contradict continuity, phase and maximality in B1.

The translated interval has at least 15 laps, so the intervening-run
estimate in B2 gives $X^+\to b$ all of $S_2$. Its overlap with
$a\to c$ there has at least $k-9\ge27$ laps. Hence
$p_X(c)=p_X(b)$, contrary to the finish price on $X$.

We are left with $Y=S_2$. The outer tests now keep $k-5$
or more on $S_1,S_3$ respectively. Both inequalities in (D1)
exclude any other $X$ or $Z$, since $k-5\ge21$. Thus
$X=S_1,Y=S_2,Z=S_3$, all three turned. This is **T**.
In T the only lower bound on $k$ so far is $F$.

## E. The clock and the two end cases

Recall that the deciding sources are on the $b$ side. Their coordinates
increase toward $a$. On every one of the three copies
$D(a) \gt D(b)$ and $p(a) \gt p(b)$ by G3 and $k\ge26$. In particular

```math
       p_X(c) \lt p_X(b) \lt p_X(a),\qquad
       p_Z(c')\gt p_Z(a)\gt p_Z(b).                         \tag{E0}
```

Here $c'=c$ in U. A path from the deciding source on one line can
follow either direction of another line.

### E1. What a different first line forces

*Lean.* `Gates/LineD.lean` proves the interior estimate `sharp`.
`Step/Follow.lean` contains `root_near`, `leaves`, `both_follow` and
`reading`. `Step/FollowReal.lean` gives the resulting `Follows.price`.

In the tree of prefixes from one deciding source $o$, call the first
directed line of a chain its **root**. Write $R[i]$
for the cut after $i$ counted laps toward the indicated end of $R$,
$\sigma_R$ for the actual letter start of that terminal $R$ run,
and $\beta_R$ for the split of the two ends of $R$. Thus
$\sigma_R\le R[0]$, with less than one lap between them.
$\beta_R$ has the same location for both directions. Compare cuts
by length on the prefix in question, using distant representatives
in the same tree. To **follow $R$ through $i$** means to agree through
$R[i]$ with the path to its indicated end. It includes the prefix
before the first phase. We need the following elementary tests.

* **Separation.** If the two different directions $R,B$ agree through
  $R[i+6]$, $i\ge0$, then $\sigma_B \gt R[i]$. Otherwise $B$
  contains a mark of $R$. For reverse directions of the same line the
  conclusion comes from incompatibility of opposite directed runs.
  We use this test on distinct lines unless specified.
* **Interior test.** Suppose $i\ge1$, $\beta_B\le R[i]$
  and the paths agree through $R[i+5]$. Then
  $\sigma_B \lt R[i+4]$. Apply (6) on $R$ laps $i$ through $i+5$
  on the path toward $B$, with the other $B$ end as third point.
  Its prefix cannot keep the first lap and one more letter. The
  path between $B$ ends therefore gives the last lap **and the
  preceding letter**. The common suffix toward $B$ begins on $B$ by
  that preceding letter. This proves the strict bound, including
  equality in the split hypothesis.
* A direction $B$ leaves the observing line before $B[6]$, and
  before $B[1]$ for equal periods, by the exclusions in G2.
  Its end split satisfies $\beta_B \lt B[6]$, since an agreement of
  both ends to that cut would carry the mark in both directions
  on the way to the other end. For a direction $R$ to be a
  root, its split must be on the observing line. Thus $\beta_R$ is
  at or before the letter exit from that line toward $R$.

If $t$ is raised above its raw departure, the chain rule supplies a
root $R$ that $t$ follows through $\ell$, and the assigned value is
the larger of the two rounded exits to $R$. It is also the price of
$R$ as a line, since its indicated end follows this root past $F$.
The first gate is $F$. We need only the following alternatives at
the first step.

* **Direct.** $t$ follows $R$ through $F$.
* **Successor.** A new direction $M$ leaves $R$ with $t$.

```math
\begin{gathered}
R[\ell]\le\beta_M \lt R[F],\\ \text{the back of }M\text{ follows }R\text{ through }F,\qquad
t\text{ follows }M\text{ through }\ell .
\end{gathered}
\tag{E1a}
```

Also $t$ agrees with $R$ to $\beta_M$. Indeed stopping short of $F$
with no successor would give the raw value. To continue past the
first line while short of $F$, the back of $M$ must follow $R$
through $F$. The two $M$ directions part
where $t$ leaves this $R$ prefix, which is at or beyond $R[\ell]$
and before $R[F]$. $M$ has a different underlying line from $R$,
since $\beta_M\ge R[\ell]$ excludes the reverse of $R$.

**Claim.** Suppose $V$ has the period of the observer, $t$ follows $V$
through eleven, and the raising root $R$ is on a different line. Then

```math
 \begin{split}
 R[\ell]&\le V[11],\\ \sigma_V&\gt R[\ell-6]=R[10],\\ \text{any cut shared by }t,R,V& \lt V[6],\\ \beta_V&\gt R[11].
 \end{split}                                                   \tag{E1b}
```

The start estimate leaves **only $R[10]$**. Getting eleven laps on
the other direction requires a separate estimate for the split.

1. In fact a different root cannot agree with $V$ through $V[11]$.
   Its split would be on the observer before $V[1]$, since $V$
   has the period of the observer. The interior test at $i=1$ gives
   $\sigma_R \lt V[5]$, whereas separation on the last six gives
   $\sigma_R \gt V[5]$. This is **exactly eleven**. It proves the
   first assertion since $t$ follows both specified prefixes.
2. Apply separation to the last six of $R[\ell]$, proving the
   second assertion. $R$ has already begun before $V$ begins. Thus an
   agreement as far as $V[6]$ would put a mark of $V$ on $R$. This
   proves the third assertion.
3. Suppose $\beta_V\le R[11]$. Apply the interior test with
   $i=11$ on $R$. It requires agreement through $R[16]$, available
   because $6+2\cdot5=16=\ell$, **no slack**. It gives
   $\sigma_V \lt R[15]$. In particular the whole lap from $R[15]$
   to $R[16]$ is on $V$, so $r(R) \lt r(V)$. Now the common prefix
   cannot even reach $V[1]$, since $R$, already running, cannot
   contain a whole lap of the longer period.
4. In the direct alternative, if $V[11]\le R[F]$, $R$ agrees through
   $V[11]$, impossible by step 1. Otherwise separation at $R[F]$
   gives $\sigma_V \gt R[F-6]=R[20]$, contrary to step 3.
5. In the successor alternative $\beta_M \lt V[1]$, since $t$ still
   follows $R$ to $\beta_M$ and step 3 forbids their reaching
   $V[1]$ together. Also $\beta_M\ge R[16] \gt R[11]\ge\beta_V$,
   so $M$ cannot be either direction of $V$. If $V[11]\le M[\ell]$,
   the interior test at $V[1]$ and separation at $V[5]$
   again contradict one another. In the other order separation gives

   $\sigma_V\gt M[\ell-6]=M[10]\gt \beta_M\ge R[16],$

   using $\beta_M \lt M[6]$. This contradicts $\sigma_V \lt R[15]$.

This proves (E1b). In particular an exit on one direction of $V$ can
be used to infer a common **eleven** laps of $R$ on the other. No
lower bound $\sigma_V \gt R[11]$ was used.

### E2. No third line can put eleven laps between adjacent copies

*Lean.* `Step/EndArms.lean` and `ThreeLaps/OnePoint.lean` give the
outside cuts. `ThreeLaps/StripRun.lean` proves `ThreeMissed.runs_inside`
and `ThreeMissed.between`. `ThreeLaps/NoThird.lean` proves
`ThreeMissed.clock` and `ThreeMissed.not_above`.

We first locate the two outside cuts. The cuts exclude intervals of
eleven laps on a third line. Only then can we use E1 to control a price.

**Outer arms in case U.** We give the first estimate of E3 here since
we need it to locate the cuts. In U put $p=p_2(c)$ and $q=q_2(c)$.
Then $p\le F+4=30$ by (B3). Also $q\le F-1=25$, since $a\to Z^+$
shows all of $Y$ and $F$ laps from the right would give
$p_Z(c)=p_Z(a)$. Neither count is zero. Otherwise (B2) makes the
other at least $k-5\ge31$. Consequently

```math
 p\ge k-4-q\ge36-4-25=7,\qquad q\ge1 .
```

In particular, **both outer price arms in U are at most nine**.

* On the left $a\to c$ contains the first six laps of $Y$.
  The path $X^-\to b$ runs through $X$ and retains all of $Y$.
  Exchange on these six laps gives the same letter exit from $X^-$
  toward $c$ and $b$. Although $X^-$ is the opposite source,
  the common band estimate in G3.1 gives $|p_X(c)-p_X(b)|\le9$.
* On the right $c\to b$ contains the last whole lap of $Y$ and
  all of $Z$. Read from $b$. The routes to $c$ and $a$ agree
  through $Z$ and then through this lap of $Y$. Redirect the source
  to $Z^+$ by exchange on a mark of $Z$. The agreement includes the
  first letter off $Z$, since $Z$ cannot contain a whole lap of the
  distinct equal-period line $Y$. Thus $D_Z(c)=D_Z(a)$ and
  $|p_Z(c)-p_Z(a)|\le9$. Here a single lap detects the exit.
  Exchange itself takes place on six laps of $Z$.

**Outside exits in both cases.** In T, A3 bounds both outer raw arms
by nine, hence the price arms by 18. Set $\delta=9$ in U and
$\delta=18$ in T. The outer price spins survive suppression of hidden
turns. Subtract the base gap and the finish arm from the spin on $X$,
and then allow the one-sided reading error. This gives

```math
\begin{aligned}
 |p_X(u)-p_X(a)|&\ge n-h-\delta=N-\delta,\\ |D_X(u)-D_X(a)|&\ge N-\delta-9\ge
 \begin{cases}31 &\text{in U},\\22 &\text{in T}.\end{cases}
\end{aligned}
```

The same bounds hold on $Z$ for $z$ and $b$. By the price order,
$u$ lies beyond $a$ on the $a$ side of $X$, and $z$ beyond $b$
on the $b$ side of $Z$. A2 identifies their cuts with the cuts of
$X^-$ and $Z^+$, respectively.

**Exclusion on the whole strip.** Take any interval of eleven phased
laps of a current line in the periodic word. Let $s'$ be its offset
given by (B1) with its own period $r'$. Put a copy of it at the
first missed $W$ if $s' \lt s$, and at the third missed $W$ if $s'\ge s$.

* In the first case, if on a line different from $X$ it precedes $X$.
  The path from $a$ to $X^-$ retains at least $11-9=2$ laps
  by B2. Even the **first** retained lap would end strictly past the
  forbidden left edge, since $s' \gt -r'$. This contradicts the cut of $u$.
* In the second case, if on a line different from $Z$ it follows $Z$
  (equal starts of distinct marked intervals are impossible).
  The path from $Z^+$ to $b$ retains at least two laps. Even the
  **last** would start strictly before the forbidden right edge,
  since $s'+11r' \lt v+r'$. This contradicts the cut of $z$.

If the line is the same as the corresponding copy, continuity, phase
and maximality put all eleven laps within that copy of $S$. This proves
that every such interval is a subinterval of some translate of $S$.
In particular between the beginning of one marked copy and the end of
the next no third line can contribute eleven laps. Indeed the starts
are $v$ apart, $kr\le v$, and an interval contained in an earlier
or later translate cannot be there. This reasoning includes the
available final $k-1$ laps of $S_0$ when it is cut by the beginning
of the strip. We will use it only for intervals actually put on the
base within the strip.

**Transfer toward $a$.** Let $B$ be the later of two consecutive copies,
$A$ the earlier, with a displayed terminal part of $m$ whole laps of $A$,
$m\ge F$. We allow $m=k-1$ for $S_0$. In the tree from $B^+$
write $V_-$ for the direction of $A$ toward $a$, $V_+$ for its
opposite. The path to $a$ follows $V_-$ for at least $m$ counted laps.
Indeed it reads the reversed base from the $b$-side end of the $B$ mark
toward $a$, including the displayed $A$ mark. Extending through that
mark toward $A^-$ shows that $V_-[0]$ is at or before the first
displayed $A$ phase in this reading. Consequently $V_-[m]$ is no
later than the far boundary of the displayed $m$ laps on the way to $a$.

Suppose $t$ follows either direction $V$ of $A$ through eleven, and is raised
by a root $R$ on a line different from $A$. It differs also from $B$, the
observer. In the case $V=V_-$, the path to $a$ follows $R$ to
$R[\ell]\le V_-[11]$ by E1. In the case $V=V_+$, both ends of $A$
follow $R$ through $R[11]$ because

```math
 R[11]\lt \beta_{V_+}=\beta_{V_-} \lt V_-[6].
```

The path to $a$ follows them that far. Thus in either case $a$ shows
at least the first eleven laps of $R$ ending by $V_-[m]$.
In the second case we have **exactly the eleven required** from E1.

To locate the eleven laps on the base, read from $B^+$ toward $a$.
The cut $R[0]$ cannot precede the $b$-side boundary of the displayed
$B$ run. Up to that boundary and through the run the path is on $B$.
If $R[0]$ came earlier, either the first six laps of $R$ would lie on
$B$, or $R$ would continue far enough to contain the entire displayed
$B$ run. Both are impossible. From the boundary onward, exchange on
$B$ identifies the entire suffix to $a$ with the reversed base. Since
$R[11]$ comes no later than $V_-[m]$, these eleven laps lie between
the beginning of the displayed part of $A$ and the end of $B$ in base
order. This contradicts the exclusion above.

The local clock conclusion is

```math
\begin{gathered}
  t\text{ follows either direction of A through eleven from }B^+
  \quad\Longrightarrow\\ p_B(t)=D_B(t)\quad\text{or}\quad
  p_B(t)=P_B(A)=\max\{D_B(A^-),D_B(A^+)\}.
\end{gathered}                                                   \tag{E2}
```

The second alternative describes a raising root on $A$. The equality
to the maximum is asserted there only in that event. We have not
assumed that following eleven freezes an arbitrary reading.

### E3. U, one point

*Lean.* `ThreeLaps/OnePoint.lean`, `Strip97.one_point`. The outer
arm estimates use `Tile.price_near` in `Long/LongB2.lean` and
`raw_of_last` in `ThreeLaps/CopyFacts.lean`. See also
`ThreeLaps/CopyShift.lean` and `Step/LastCount.lean`.

Recall that $k\ge36$ and $c'=c$. The first estimate in E2 gives

```math
 |p_X(c)-p_X(b)|\le9,\qquad |p_Z(c)-p_Z(a)|\le9 .
```

Keep $p=p_2(c)$ and $q=q_2(c)$. From $Z^+$ the path to $a$ follows
the direction toward $Y^-$ for at least $k$ laps, so $p_Z(a)=P_Z(Y)$.
If $c$ followed **either** direction of $Y$ through eleven, its raw
departure on $Z$ would equal the exit to that end, at most $P_Z(Y)$.
By (E2) its price would also be at most $P_Z(Y)$. This contradicts
$p_Z(c) \gt p_Z(a)$ in (E0).

Normalize the $Y$ coordinate in laps, with zero at the $b$-side marked
boundary of $Y$, $k$ at its a-side boundary. The first counted phase
toward $Y^-$ from $Z^+$ is at or before zero. If the letter
departure to $c$ in this direction were at least phase 11, then $c$
would follow through eleven. Indeed the entrance toward $Y^-$
and the exit to $c$ would overlap in a mark, and exchange gives the
route from $Z^+$ to $c$. Consequently

```math
             e_Y(c)\lt 11r,\qquad D_Y(c)\le11,\qquad q\le10 .
             \tag{E3a}
```

The rounded bound is **eleven**, since a partial lap counts upwards.
For the last inequality, eleven whole laps from $b$ on the base would
by exchange from $Y^+$ force the letter departure to reach phase 11.

Both counts are positive, so (B2) gives

```math
 p\ge k-14\ge22,\qquad k\le (F+4)+10+4=44 .
```

On $S_2=Y$ the $X$ source keeps at least $k-5$ from the right.
Hence $p-5\ge17$ common laps give $D_X(c)=D_X(b)$. Moreover,
the suffix from $X^+$ contains at least $k-5\ge31$ laps of $Y$.
Splicing to $Y^+$ there and using the high gate gives
$p_X(b)=P_X(Y)$. Since $c$ has the finish price on $X$,

```math
 p_X(a)\ge p_X(c)+N\ge D_X(b)+N,\qquad
 p_X(c)\ne P_X(Y).
 \tag{E3b}
```

By the contrapositive of G3.3, the latter inequality gives
$|D_Y(X)-D_Y(c)|\le f-1=J$. Thus

```math
                 D_Y(X)\le D_Y(c)+J\le11+29=40 .       \tag{E3c}
```

Normalize $X$ in the same way as $Y$. If $a$ is read raw on $X$, (E3b)
and G3 give

```math
                         N\le k+4\le48.
```

This falls short of $N\ge49$ by **one** at $h=48$.

If $a$ is raised on $X$, use $A=S_0,\ B=X$ in (E2). At least
$k-1\ge35$ whole preceding laps are present. Thus $a$ is read at
the larger of the two exits toward $S_0$. The exit to $S_0^-$
is the actual departure to $a$, so the strictly larger one must be to
$S_0^+$. Translate the two addressed copies $S_0,X$ one $W$ to
$X,Y$. The $b$-side phase origins correspond and the deciding source
of $S_0$ is $S_0^+$. Equivariance of departures therefore gives

```math
               p_X(a)=D_X(S_0^+)=D_Y(X)\le40.
```

Both origins are phase cuts, so the translation shifts coordinates
by an integral number of laps before rounding.
In the decreasing direction along $X$ the base reaches phase zero
and cannot reach phase $-1$ before exiting, by maximality on the
strip. The opposite-end exit to $b$ is thus strictly greater than
$-r$, so G3 gives $D_X(b)\ge-3$. Now (E3b) gives
$N\le40+3=43$, again impossible. This excludes U.

### E4. T, two points

*Lean.* `ThreeLaps/TwoPoints.lean`, `Strip97.two_points`.
The bound on the first arm is `ThreeMissed.arm14` in
`ThreeLaps/NoThird.lean`. For the count see `Step/LastCount.lean`.
The transfer and the raw reading are `toward_b` and `raw_b` in
`ThreeLaps/TowardB.lean`. The final translation uses `three_sights`
in `ThreeLaps/CopyShift.lean`.

Write $d(t)=D_Y(t)$, measured from $b$ toward $a$. By the
orientation and spin of the $Y$ turn,

```math
 d(c)-d(c')=n .
```

At this stage we use only $k\ge F$ to obtain

```math
 d(Z)=d(b),\qquad P_Y(X)=p_Y(a),\qquad P_Z(Y)=p_Z(a).    \tag{E4a}
```

For the first, $Y^+\to b$ keeps at least $k-5$ laps of $Z$,
while $a\to Z^+$ keeps all of them. The common mark gives the
same $Y$ departure. The other two comparisons read from the later copy toward $a$
and use all $k$ laps of the preceding copy. At $k=F$
there is **no spare lap** in this application of the high gate.

**1. The arm toward $b$.** Put $y=d(Z)-d(c')$, now a number.
If $y\ge15$, the ray estimate G3 from $Z^+$ puts $c'$
on the direction toward $Y^+$ for $15-4=11$ counted laps,
**no slack at 15**. Its $Z$ departure is that toward $Y^+$,
so is at most $P_Z(Y)=p_Z(a)$. Yet $p_Z(c') \gt p_Z(a)$. This
violates (E2). Thus

```math
                            y\le14 .                       \tag{E4b}
```

**2. Obtaining the other comparison without assuming the reading of $b$.**
By (A3), $d(c)\le d(X)+J$, and $d(X)\le P_Y(X)=p_Y(a)$.
Consequently

```math
 \begin{aligned}
 n&=d(c)-d(X)+d(X)-d(b)+y\\ &\le J+9+(k+4)+14 .
 \end{aligned}
```

It follows that $k\ge97-29-9-4-14=41$. In particular $k-5\ge F$,
so $X^+\to b$ follows the direction toward $Y^+$ through $F$
and $Y^+\to b$ follows the direction toward $Z^+$ through $F$.
Indeed each suffix contains at least $k-5$ laps, with the first
counted phase no later than the beginning of that suffix on the line.
Thus

```math
 p_X(b)=P_X(Y),\qquad D_X(b)=D_X(Y),\qquad p_Y(b)=P_Y(Z). \tag{E4c}
```

We still have to determine whether the reading of $b$ is raw.

Moreover $d(X)\le p_Y(a)\le p_Y(b)+h\le d(b)+9+h$, so

```math
              d(c)-d(X)\ge n-14-9-h=h-22\ge26.            \tag{E4d}
```

By G3, $c$ follows the direction toward $Y^-$ from $X^+$ through
at least eleven. The distance in (E4d) is measured from the sight
of $X$ on $Y$. A distance from the base interval alone would be insufficient.

**3. Transferring a root and its successor toward $b$.** We must
locate the retained interval as well as bound its length.
Write $o=X^+$, and $V$ for the direction of $Y$ toward $b$.
The path $o\to b$ follows $V$ through $F$. Measured in the forward
direction of the base, $V[0]$ is at or before phase five of $Y$,
since the last $k-5$ whole laps occur with their suffix on this
path. Consequently $V[F]$ is no later than phase $5+F\le k$.
Compare positions by **letters remaining to $b$**, which is independent
of the remote representative. In particular a cut on a suffix
transferred to the base and lying at or before $V[F]$ cannot land
past the end of $Y$. The comparison permits $V[F]$ to precede the
start of the displayed suffix.

Suppose a root $R$ of $b$ is followed to at least $R[\ell]$. On
$o\to b$, split the first $\ell$ counted $R$ laps at $a$.
The common prefix toward $a$ lies on $X$, since $o\to a$ stays on $X$
strictly longer than $o\to b$ by the signed gap for $X$. Hence it
keeps at most five counted $R$ laps. For a positive count $i$ use (B2),
which loses at most $i+4\le9$, and for zero it loses at most five.
Therefore

```math
 \begin{gathered}
 a\to b\text{ contains }R\text{ from lap 10 of this count onward,}\\ \text{with the entire suffix to }b.
 \end{gathered} \tag{E4e}
```

In cut coordinates the common part starts by $R[9]$, inclusively.
At $\ell=16$ it already includes seven counted laps. A direct
root followed to $F$ thus keeps $F-9=17$ laps.

For a successor $M$ as in (E1a), $M$ and $R$ agree through $R[\ell]$.
Separation gives

```math
             \sigma_M\gt R[\ell-6]=R[10].
```

The comparison $\ell-6\ge10$ has **no slack**. Thus even the
letter start of $M$ is strictly inside the common suffix from (E4e).
All its first $\ell=16$ counted laps transfer with their addresses.
There is no second loss for changing the source.

For either retained interval, suppose its line differs from $X$ and
$Y$, and it ends by $V[F]$ in the path to $b$. The suffix comparison
puts its last cut at or before the end of $Y$ on the base. Its initial
cut cannot precede the beginning of $X$. Otherwise the suffix shared
by $o\to b$ and $a\to b$ would contain the entire $X$ run. But
$a\to o$ runs through $X$ as well. This puts the same directed
mark in $a\to o$ and $o\to b$ at the same address, contrary to (O).
Thus the interval lies between the beginning of $X$ and the end of
$Y$. Both retained lengths, 17 and 16, exceed the ten allowed by E2.

**4. The reading on $X$ toward $b$ is raw.** Assume it is raised. Its
first line cannot be $Y$. Indeed by (E4c) one rounded exit to $Y$
is $D_X(b)$. The other is $D_X(c)$ by (E4d) and agreement
through a mark in the opposite direction. Both would be strictly
below $p_X(b)$, the second because $D_X(c)\le p_X(c) \lt p_X(b)$
by (E0). A raising root on $Y$ would take their maximum.

Write $R$ for the different raising root. Apply E1 to $t$ equal to $b$
and to $V$. In particular $\sigma_V \gt R[10]$, and a prefix shared
by $b$, $R$ and $V$ ends before $V[6]$. Separate the direct case and
the successor case (E1a).

* In the direct case $R[F] \lt V[6]$. Otherwise there would be an
  agreement through $V[6]$. Thus step 3 puts $F-9=17$ whole
  laps of $R$ between $X$ and $Y$, impossible.
* In the successor case let $M$ be as in (E1a). Its split is before
  $V[6]$, since $b$ agrees with $R$ through the split and follows $V$
  well beyond $V[6]$. If the line of $M$ differs from $Y$, then
  $M[\ell] \lt V[16]$. Otherwise $M$ and $V$ agree through $V[16]$.
  The interior test at $V[6]$ gives $\sigma_M \lt V[10]$, and
  separation on the six ending at $V[16]$ gives
  $\sigma_M \gt V[10]$. Hence the $M$ interval ends by $V[F]$.
  $M$ is distinct from $X$ by its being a direction in the observer
  tree. Step 3 places all $\ell=16$ laps of $M$ between $X$ and $Y$,
  impossible.
* If $M$ is the direction opposite $V$, $b$ would follow both $Y$ ends
  past their split, which is before the sixth cut on either.
  If $M=V$, its back end follows $R$ to $R[F]$. By E1 step 1,
  an $R$ root cannot itself agree through the first eleven of that
  back direction, which has the period of $X$. Thus $R[F]$ is before
  the eleventh cut on that direction. By (E4d) $c$ follows the
  back direction through eleven, so $c$ follows $R$ through $F$.
  Then $p_X(c)=P_X(R)=p_X(b)$, contrary to (E0).

This exhausts the possibilities and proves $p_X(b)=D_X(b)$.
The whole interval on the successor is essential. Up to the split
we might see only 16 laps of the first line. Losing nine in the
transfer would leave just seven, short of the eleven required by E2.

**5. Transport and conclusion.** By step 4 and (E4c),
$P_X(Y)=D_X(Y)$. Translate the two copies $X,Y$ one $W$ to $Y,Z$.
Both sides of the equality change by the same integral change of
phase. Thus $P_Y(Z)=D_Y(Z)$, and (E4a) and (E4c) give $p_Y(b)=d(b)$.
The last comparison now incurs no reading error at $b$ and gives

```math
 \begin{aligned}
 2h+1 &= d(c)-d(X)+d(X)-d(b)+y\\ &\le J+p_Y(a)-p_Y(b)+14\\ &\le 29+h+14 .
 \end{aligned}
```

It would follow that $h\le42$, contradicting $h\ge48$. This
excludes T. Together with E3, D and B3 it proves (3) for $W$. C and
B3 proved (6), completing both long-run implications.

*Lean.* `Assembly/FinishInside97.lean` combines the exclusions of U
and T in `DRow97.closeFaced97`, reverses the row when necessary in
`DRow97.closeEnds97`, and obtains `closeInside97`. The stage-level
theorem is `inside97`.

## Boundary values at $n=97$

| Place | Quantity at the lower endpoint | Use |
| --- | ---: | --- |
| G4 | $6+10=16,\ 16+10=26$ | Both gate inequalities are equalities |
| G3.1 | Laps 11 through 16 | Opposite source, six at equality |
| A2 | $10-3-1=6$ | A whole common mark, no spare lap |
| A3 | $17,26,35$ | Zero, one, two exact sights |
| A3 | $h-21=27$ | Outside runs with two actual middle endpoints |
| B2, B3 | $15-9=6,\ 11-5=6,\ 20-14=6$ | Whole marks at equality |
| C1 | $31-25=36-30=6$ | Six missed at the two cutoffs |
| C2 | $26-19=7$ | Minimum overlap for the left sight |
| D | $H=K=36,\ K-10=26$ | Interior period choice and price lock at equality |
| D | $10+10+4=24 \lt 26$ | Single point below $K$ |
| E1 | $16-6=10,\ 11+5=16$ | Start beyond cut ten, split beyond eleven |
| E2 | $11-9=2$ | At least one whole lap crosses the forbidden edge |
| E3 | $9,9$ | The two price arms in U |
| E3 | $N\ge49,\ N\le48$ or $N\le43$ | Raw and raised alternatives separately |
| E4 | $k\ge41,\ d(c)-d(X)\ge26$ | Obtain before using both prices toward $b$ |
| E4 | $26-9=17,\ 16$ | First counted lap transferred on $R$ is at worst lap ten. $M$ starts after cut ten |
| E4 | $h\le42$ | Contradiction |
