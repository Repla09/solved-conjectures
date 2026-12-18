# The maximum number of algebraic sides

**Theorem.** In the hyperbolic plane of curvature $-1$, for every integer
$n\ge 4$ the maximum number of sides of algebraic length in a simple
rational-angled $n$-gon without straight vertices is **$n-2$**.
It is attained by a convex polygon with all interior angles in
$\lbrace \pi/3,\pi/2,2\pi/3\rbrace$, all algebraic lengths in $\lbrace 1,2\rbrace$, and two
nonadjacent sides of the same transcendental length

```math
 x=2\mathrm{artanh}\left(\frac{2-\sqrt3}{\tanh(1/2)}\right).
```

For $n=3$ the maximum is zero. The maxima are unchanged if one allows
self-intersections and uses rational signed turns, excluding straight
vertices and reversals.

The construction uses $n-3$ copies of one quadrilateral. Each time we
attach a copy along a side of length $x$, exactly one endpoint disappears
as a vertex. This answers question (1) of §7 of O. Khrulev, *Transcendental
side lengths of hyperbolic polygons: a proof of Calcut's conjecture*
([doi:10.5281/zenodo.25247804](https://doi.org/10.5281/zenodo.25247804)).

## Lemma 1. The quadrilateral

There is a simple convex quadrilateral $ABCD$ with

```math
 AB=CD=1,\quad BC=DA=x,\qquad
 \angle A=\angle C=\pi/2,\quad \angle B=\angle D=\pi/3.
```

**Proof.** First, $\tanh(1/2)=(e-1)/(e+1)>1/3>2-\sqrt3>0$, so $x$
is finite and positive.

Make a right triangle $BAD$ with legs $AB=1$, $AD=x$ and hypotenuse
$BD=d$. Denote the angles at $B,D$ by $u,v$. Write $C_t=\cosh t$,
$S_t=\sinh t$. The hyperbolic cosine and sine laws give

```math
 C_d=C_1C_x,\qquad
 \sin u=\frac{S_x}{S_d},\quad \cos u=\frac{S_1C_x}{S_d},
 \qquad
 \sin v=\frac{S_1}{S_d},\quad \cos v=\frac{S_xC_1}{S_d}.
```

Thus, using $S_d^2=(C_1C_x-1)(C_1C_x+1)$,

```math
 \sin(u+v)=\frac{C_1+C_x}{C_1C_x+1},\qquad
 \cos(u+v)=\frac{S_1S_x}{C_1C_x+1}.
```

In particular $0<u+v<\pi/2$, and

```math
 \tan\frac{\pi/2-u-v}{2}
 =\frac{\cos(u+v)}{1+\sin(u+v)}
 =\frac{S_1S_x}{(C_1+1)(C_x+1)}
 =\tanh(1/2)\tanh(x/2)=2-\sqrt3=\tan(\pi/12).
```

Hence $u+v=\pi/3$.

Rotate the triangle by $\pi$ about the midpoint of $BD$, interchanging
$B,D$ and taking $A$ to $C$. The two triangles are on opposite sides of
$BD$ and meet exactly in that segment. Their union has simple boundary
$ABCD$, the stated lengths and angles $u+v$ at both $B$ and $D$.
All four angles are less than $\pi$, so the quadrilateral is convex. $\square$

Here and below we use the elementary convexity criterion for simple polygons.
In the Klein disk geodesic segments are straight segments. Although angle
measures change, a corner is reflex, straight or convex exactly when its
image is, since these distinctions depend only on the interior sector and
its bounding rays. A simple Euclidean polygon without reflex corners is
convex. Indeed, traversed counterclockwise its edge directions turn
monotonically through one full turn by the exterior angle sum. Relative to
each directed edge the signed height to its left first increases and then
decreases back to zero, so each edge supports the polygon.

## Lemma 2. Adding one vertex

For every $m\ge 1$ there is a simple convex $(m+3)$-gon with two marked
nonadjacent sides of length $x$. Each marked side has a right angle at
one end and angle $\pi/3$ at the other. The two intervening chains each
have length $m$, made of sides of length $1$ or $2$. All corners other
than the marked endpoints have angle $2\pi/3$.

**Proof.** Start with Lemma 1 and mark $DA$ and $BC$. Keep $DA$ fixed.
At every step the other marked edge $E$ belongs to the most recently
attached quadrilateral (initially $ABCD$). Reflect **only this quadrilateral**
in the complete line of $E$ and adjoin the reflected copy.

By convexity the entire old polygon lies in one closed half-plane of that
line and meets the line precisely in $E$, since neither endpoint is straight.
The new copy lies in the opposite closed half-plane and meets the line
precisely in $E$ as well. Hence the two regions intersect exactly in $E$.
Replacing $E$ by the other three edges of the copy gives a simple boundary.
At the endpoints the interior angles add. The two right angles give $\pi$,
so erase that vertex and combine its incident segments. The two angles
of $\pi/3$ give $2\pi/3$, which remains a corner. The two new vertices
are the endpoints of the new marked side opposite $E$ and have angles
$\pi/2,\pi/3$. All surviving angles are less than $\pi$, proving convexity
for the next step.

The side opposite $E$ in the copy has length $x$ and the other two new
segments each have length $1$, one added to each chain. To check the
merger, follow the unit side of the old end tile from the right-angled
endpoint of $E$ to its other endpoint. There the tile has angle $\pi/3$.
At the first step this is an original corner. At every later step it is
where the preceding attachment produced a $2\pi/3$ corner, so the unit
side was never extended there. Thus the merged side has length $2$.
The chains stay nonempty, each gains length $1$, and the
side count increases by $3-1-1=1$. This proves the induction. $\square$

### Explicit pentagon

Reflect $ABCD$ in $BC$, writing $A',D'$ for the images of $A,D$.
The point $C$ is the midpoint of $D'D$. Choose the original labeling
counterclockwise. The complete boundary data, with lengths **outgoing**,
are

| Vertex | Interior angle | Next side | Length |
|---|---:|---|---:|
| $A$ | $\pi/2$ | $AB$ | $1$ |
| $B$ | $2\pi/3$ | $BA'$ | $1$ |
| $A'$ | $\pi/2$ | $A'D'$ | $x$ |
| $D'$ | $\pi/3$ | $D'D$ | $2$ |
| $D$ | $\pi/3$ | $DA$ | $x$ |

Here $x=2\mathrm{artanh}((2-\sqrt3)/\tanh(1/2))\approx1.32441183744$.

## Lemma 3. The arithmetic bound

In a closed geodesic polygon with positive sides and signed turns
$\theta\in(-\pi,\pi)\setminus\lbrace 0\rbrace$ rational multiples of $\pi$, at
least two side lengths are transcendental. In a triangle all three are.

**Proof** (the off-diagonal argument of Khrulev's Theorem B).
Use the Lindemann–Weierstrass theorem in the form that exponentials of
distinct algebraic numbers are linearly independent over the algebraic
numbers. In the upper half-plane the matrices

```math
 A_l=\begin{pmatrix}e^{l/2}&0\\0&e^{-l/2}\end{pmatrix},\qquad
 K_\theta=\begin{pmatrix}\cos(\theta/2)&\sin(\theta/2)\\
 -\sin(\theta/2)&\cos(\theta/2)\end{pmatrix}
```

encode travel and turning. Indeed, represent a unit tangent by the
Möbius isometry taking the upward tangent at $i$ to it. Right multiplication
by $A_l$ travels length $l$ since its map is $z\mapsto e^l z$.
Right multiplication by $K_\theta$ turns by $\theta$ since it fixes $i$
with derivative $e^{i\theta}$. Returning to the same point and direction
gives the identity isometry, hence matrix $\pm I$.

Suppose all sides except possibly $u$ are algebraic. Start with $u$, so

```math
 A_u N=\pm I,\qquad
 N=K_{\theta_1} A_{l_1} K_{\theta_2}\cdots A_{l_{n-1}} K_{\theta_n}.
```

Then $N_{12}=0$. Expanding this entry gives a sum of exponentials of
$\frac12\sum_j\pm l_j$ with algebraic coefficients, since the half-angle
trigonometric values come from roots of unity. The largest exponent
$\frac12\sum_j l_j$ occurs only by choosing the first diagonal entry of
every travel matrix, by positivity. Its coefficient is

```math
 \left(\prod_{j=1}^{n-1}\cos(\theta_j/2)\right)\sin(\theta_n/2)\ne0.
```

Even after grouping coincident exponents this contradicts
Lindemann–Weierstrass.

For a triangle with angles $A,B,C$ the angle cosine law gives
$\cosh a=(\cos A+\cos B\cos C)/(\sin B\sin C)$ algebraic for the side
opposite $A$. Hence $e^a$ is algebraic by the quadratic equation
$z^2-2\cosh(a)z+1=0$, impossible for nonzero algebraic $a$ by the same
theorem. This applies to each side. $\square$

**Conclusion.** Take $m=n-3$ in Lemma 2. The $n-2$ unmarked lengths are
integers. Lemma 3 forces both marked lengths to be transcendental and
proves optimality. The triangle bound is attained, for example by the
hyperbolic triangle with all angles $\pi/4$. This proves the theorem.
