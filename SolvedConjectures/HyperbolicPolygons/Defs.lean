import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.Algebraic.Basic

/-!
# Rational-angled hyperbolic polygons: definitions

The hyperbolic plane is Mathlib's upper half-plane `ℍ` with its metric of curvature `-1`.
A closed polygon with `n` vertices is a map `P : ZMod n → ℍ`, so indices are cyclic.
-/

open UpperHalfPlane

namespace HyperbolicPolygons

/-- The unsigned angle `∠ A B C ∈ [0, π]` at `B`, given by the hyperbolic law of cosines. -/
noncomputable def angle (A B C : ℍ) : ℝ :=
  Real.arccos ((Real.cosh (dist B A) * Real.cosh (dist B C) - Real.cosh (dist A C)) /
    (Real.sinh (dist B A) * Real.sinh (dist B C)))

/-- The orientation of a triple of points. It is positive exactly when `C` lies strictly to the
left of the geodesic line from `A` to `B`, and zero exactly when the points lie on a geodesic. -/
noncomputable def orient (A B C : ℍ) : ℝ :=
  Matrix.det !![A.re, Complex.normSq A, 1; B.re, Complex.normSq B, 1; C.re, Complex.normSq C, 1]

variable {n : ℕ}

/-- The length of the side from vertex `i` to vertex `i + 1`. -/
noncomputable def side (P : ZMod n → ℍ) (i : ZMod n) : ℝ := dist (P i) (P (i + 1))

/-- The unsigned angle of the polygon at vertex `i`. For a reflex corner of a simple polygon this
is `2π` minus the interior angle, which is a rational multiple of `π` in the same cases. -/
noncomputable def cornerAngle (P : ZMod n → ℍ) (i : ZMod n) : ℝ :=
  angle (P (i - 1)) (P i) (P (i + 1))

/-- A closed polygon with positive sides, all of whose angles are rational multiples of `π`,
without straight vertices (angle `π`) and without reversals (angle `0`).
Self-intersections are allowed. -/
structure IsRationalAngled (P : ZMod n → ℍ) : Prop where
  ne_next : ∀ i, P i ≠ P (i + 1)
  rational : ∀ i, ∃ q : ℚ, cornerAngle P i = q * Real.pi
  ne_zero : ∀ i, cornerAngle P i ≠ 0
  ne_pi : ∀ i, cornerAngle P i ≠ Real.pi

/-- Strict convexity: every other vertex lies strictly to the left of each directed side.
In particular the polygon is simple. -/
def IsStrictlyConvex (P : ZMod n → ℍ) : Prop :=
  ∀ i j, j ≠ i → j ≠ i + 1 → 0 < orient (P i) (P (i + 1)) (P j)

open Classical in
/-- The number of sides of algebraic length. -/
noncomputable def algebraicSides [NeZero n] (P : ZMod n → ℍ) : ℕ :=
  (Finset.univ.filter fun i => IsAlgebraic ℚ (side P i)).card

end HyperbolicPolygons
