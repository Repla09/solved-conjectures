import SolvedConjectures.HyperbolicPolygons.Defs

/-! The exact statements, fixed before the proofs were written. `Audit.lean` checks the proofs against them. -/

namespace HyperbolicPolygons

/-- Part 1: at least two sides are transcendental. -/
def LowerBoundStatement : Prop :=
  ∀ (n : ℕ) [NeZero n] (P : ZMod n → UpperHalfPlane),
    IsRationalAngled P → algebraicSides P + 2 ≤ n

/-- Part 2: for every `n ≥ 4` some strictly convex polygon has exactly `n - 2` algebraic sides. -/
def ConstructionStatement : Prop :=
  ∀ (n : ℕ) [NeZero n], 4 ≤ n → ∃ P : ZMod n → UpperHalfPlane,
    IsRationalAngled P ∧ IsStrictlyConvex P ∧ algebraicSides P = n - 2

/-- The full result: the maximum is exactly `n - 2`, with or without requiring convexity. -/
def MainStatement : Prop :=
  ∀ (n : ℕ) [NeZero n], 4 ≤ n →
    IsGreatest {k | ∃ P : ZMod n → UpperHalfPlane, IsRationalAngled P ∧ algebraicSides P = k} (n - 2) ∧
    IsGreatest {k | ∃ P : ZMod n → UpperHalfPlane,
      IsRationalAngled P ∧ IsStrictlyConvex P ∧ algebraicSides P = k} (n - 2)

end HyperbolicPolygons
