# Algebraic sides of rational-angled hyperbolic polygons

![A hyperbolic pentagon with sides 1, 1, 2 and two transcendental sides, and the same construction with 7 and 9 sides](hyperbolic-polygons.png)

## The question

Take a polygon in the hyperbolic plane of curvature $-1$ whose angles are all rational multiples of $\pi$, with no straight vertices. In 2014 Calcut ([arXiv:1412.3825](https://arxiv.org/abs/1412.3825)) conjectured that its side lengths cannot all be algebraic.

Oleg Khrulev proved this in December 2026 ([doi:10.5281/zenodo.25247804](https://doi.org/10.5281/zenodo.25247804)). He showed that **at least two** sides are transcendental, and that exactly two occurs for every even number of sides $n \ge 4$. He left this open (Section 7, question 1):

> Is there, for odd $n \ge 5$, a rational angled hyperbolic $n$-gon without straight vertices that has exactly two transcendental sides?

## The result

**Theorem.** Yes, for every odd $n \ge 5$. In fact, for every $n \ge 4$ there is a simple convex $n$-gon with all angles in $\lbrace \pi/3, \pi/2, 2\pi/3\rbrace$, with $n-2$ sides of length $1$ or $2$, and with two transcendental sides of length

```math
x = 2\mathrm{artanh}\left(\frac{2-\sqrt3}{\tanh(1/2)}\right) \approx 1.32441.
```

Together with Khrulev's lower bound, the maximum number of algebraic sides is exactly $n-2$ for every $n \ge 4$.

**Idea.** Start with one quadrilateral with angles 90°, 60°, 90°, 60° and sides $1, x, 1, x$. Reflect the last tile across its free side of length $x$. The two right angles merge into a straight line and the two 60° angles become a 120° corner, so each reflection adds exactly one vertex.

The lower bound and the argument behind it are Khrulev's. New here are the odd case and the convex construction that covers all $n$ at once. [PROOF.md](PROOF.md) includes a short proof of the bound so that it can be read on its own.

## What is checked, and how

| Part | Method | Status |
| :--- | :--- | :-: |
| Theorem, all $n \ge 4$ | Written proof: [PROOF.md](PROOF.md) | ✅ |
| Closure, sides, angles, convexity for $4 \le n \le 25$ | [`scripts/verify.py`](scripts/verify.py), 110 digits | ✅ |
| Sides and angles measured from reflected tiles, $4 \le n \le 15$ | [`scripts/independent_check.py`](scripts/independent_check.py) | ✅ |

The proof has not been formalized in Lean or refereed.

```sh
pip install mpmath
python3 results/hyperbolic-polygons/scripts/verify.py
python3 results/hyperbolic-polygons/scripts/independent_check.py
```
