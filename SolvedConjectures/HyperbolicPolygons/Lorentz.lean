import SolvedConjectures.HyperbolicPolygons.Defs
import Mathlib.NumberTheory.Niven

/-! The hyperboloid model, with a frame facing back along the preceding edge. -/
noncomputable section
namespace HyperbolicPolygons.LB
open Real UpperHalfPlane

abbrev V := ℝ × ℝ × ℝ

def B (x y : V) : ℝ := x.1*y.1 - x.2.1*y.2.1 - x.2.2*y.2.2

def cross (x y : V) : V :=
  (x.2.1*y.2.2-x.2.2*y.2.1, x.1*y.2.2-x.2.2*y.1, x.2.1*y.1-x.1*y.2.1)

lemma B_symm (x y : V) : B x y = B y x := by unfold B; ring
lemma B_add (w x y : V) : B w (x+y) = B w x + B w y := by simp [B]; ring
lemma B_sub (w x y : V) : B w (x-y) = B w x - B w y := by simp [B]; ring
lemma B_mul (w x : V) (b : ℝ) : B w (b • x) = b * B w x := by simp [B]; ring

lemma B_cross (x y z : V) : B (cross x y) z = -B y (cross x z) := by
  unfold B cross
  dsimp
  ring

lemma cross_dot (x y z : V) :
    B (cross x y) (cross x z) = B x x * B y z - B x y * B x z := by
  simp only [B, cross]
  ring

lemma cross_zero (x y : V) : B (cross x y) x = 0 := by
  simp only [B, cross]
  ring

lemma cross_zero' (x y : V) : B (cross x y) y = 0 := by
  simp only [B, cross]
  ring

/-- Lagrange's identity for the form with signature (+,-,-). -/
lemma gram (x u w t : V) :
    B (cross x u) w * B (cross x u) t =
    (B x x * B u u - B x u ^ 2) * B w t -
    B x w * (B u u * B x t - B x u * B u t) -
    B u w * (B x x * B u t - B x u * B x t) := by
  simp only [B, cross]
  ring

lemma project (x u w t : V) (hx : B x x = 1) (hu : B u u = -1)
    (hxu : B x u = 0) (ht : B x t = 0) :
    B w t = -B u t * B w u + -B (cross x u) t * B w (cross x u) := by
  have e := gram x u w t
  rw [hx, hu, hxu, ht, B_symm _ w, B_symm u w] at e
  linarith

def X (p : ℍ) : V :=
  ((p.re^2+p.im^2+1)/(2*p.im), p.re/p.im, (p.re^2+p.im^2-1)/(2*p.im))

lemma X_dot (p q : ℍ) : B (X p) (X q) = cosh (dist p q) := by
  rw [UpperHalfPlane.cosh_dist']
  simp only [B, X]
  have := p.im_pos
  have := q.im_pos
  field_simp
  ring

lemma X_unit (p : ℍ) : B (X p) (X p) = 1 := by simp [X_dot]

def U (p q : ℍ) : V :=
  (sinh (dist p q))⁻¹ • (X q - cosh (dist p q) • X p)

def N (p q : ℍ) : V := cross (X p) (U p q)

lemma B_U (w : V) (p q : ℍ) :
    B w (U p q) = (B w (X q) - cosh (dist p q) * B w (X p)) / sinh (dist p q) := by
  rw [U, B_mul, B_sub, B_mul, div_eq_inv_mul]

lemma U_perp (p q : ℍ) : B (X p) (U p q) = 0 := by
  rw [B_U, X_unit, X_dot]
  simp

lemma sinh_ne {p q : ℍ} (h : p ≠ q) : sinh (dist p q) ≠ 0 :=
  (sinh_pos_iff.mpr (dist_pos.mpr h)).ne'

lemma U_dot (p q r : ℍ) :
    B (U p q) (U p r) = (cosh (dist q r) - cosh (dist p q) * cosh (dist p r)) /
      (sinh (dist p q) * sinh (dist p r)) := by
  rw [B_U, B_symm _ (X p), U_perp, mul_zero, sub_zero, B_symm, B_U,
    X_dot, X_dot, dist_comm r q, dist_comm r p]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

lemma U_unit {p q : ℍ} (h : p ≠ q) : B (U p q) (U p q) = -1 := by
  rw [U_dot, dist_self, cosh_zero, div_eq_iff (mul_ne_zero (sinh_ne h) (sinh_ne h))]
  linarith [cosh_sq_sub_sinh_sq (dist p q)]

lemma N_rev (p q : ℍ) : N q p = -N p q := by
  unfold N U
  rw [dist_comm q p]
  ext <;> simp [cross] <;> ring

lemma N_unit {p q : ℍ} (h : p ≠ q) : B (N p q) (N p q) = -1 := by
  rw [N, cross_dot, X_unit, U_unit h, U_perp]
  norm_num

lemma move_X (w : V) {p q : ℍ} (h : p ≠ q) :
    B w (X q) = cosh (dist p q) * B w (X p) + sinh (dist p q) * B w (U p q) := by
  rw [B_U, mul_div_cancel₀ _ (sinh_ne h)]
  ring

lemma move_U (w : V) {p q : ℍ} (h : p ≠ q) :
    B w (U q p) = -(sinh (dist p q) * B w (X p) + cosh (dist p q) * B w (U p q)) := by
  rw [B_U, dist_comm q p, move_X w h, div_eq_iff (sinh_ne h)]
  linear_combination -B w (X p) * cosh_sq_sub_sinh_sq (dist p q)

def C (p q r : ℍ) := -B (U p q) (U p r)
def S (p q r : ℍ) := -B (N p q) (U p r)

variable {p q r : ℍ}

lemma turn_U (w : V) (h : p ≠ q) (r : ℍ) :
    B w (U p r) = C p q r * B w (U p q) + S p q r * B w (N p q) :=
  project _ _ _ _ (X_unit p) (U_unit h) (U_perp p q) (U_perp p r)

lemma turn_N (w : V) (h : p ≠ q) (r : ℍ) :
    B w (N r p) = S p q r * B w (U p q) + -C p q r * B w (N p q) := by
  have e := project (X p) (U p q) w (N p r) (X_unit p) (U_unit h) (U_perp p q)
    (by rw [B_symm]; exact cross_zero _ _)
  have e' : B (U p q) (N p r) = S p q r := by
    unfold S N
    rw [B_cross, neg_neg]
  unfold N at e' e ⊢
  rw [e', cross_dot, X_unit, U_perp] at e
  have rev := N_rev p r
  unfold N at rev
  rw [rev, show ∀ a b, B a (-b) = -B a b by intros; simp [B]; ring, e, C]
  ring

lemma circle (h : p ≠ q) (k : p ≠ r) : S p q r ^ 2 = 1 - C p q r ^ 2 := by
  have e := turn_U (U p r) h r
  rw [U_unit k, B_symm _ (U p q), B_symm _ (N p q)] at e
  unfold C S at e ⊢
  linarith

lemma angle_eq (p q r : ℍ) : angle q p r = arccos (C p q r) := by
  unfold angle C
  rw [U_dot, ← neg_div, neg_sub]

lemma turn_data (h : p ≠ q) (k : p ≠ r)
    (h₀ : angle q p r ≠ 0) (hπ : angle q p r ≠ π)
    (hr : ∃ a : ℚ, angle q p r = a * π) :
    IsAlgebraic ℚ (C p q r) ∧ IsAlgebraic ℚ (S p q r) ∧ C p q r < 1 ∧ S p q r ≠ 0 := by
  rw [angle_eq, Ne, arccos_eq_zero, not_le] at h₀
  rw [angle_eq, Ne, arccos_eq_pi, not_le] at hπ
  obtain ⟨a, ha⟩ := hr
  rw [angle_eq] at ha
  have hc : IsAlgebraic ℚ (C p q r) := by
    rw [← cos_arccos hπ.le h₀.le, ha]
    exact (isAlgebraic_cos_rat_mul_pi a).extendScalars (algebraMap ℤ ℚ).injective_int
  refine ⟨hc, .of_pow (n := 2) (by decide) ?_, h₀, ?_⟩
  · rw [circle h k, sq]
    exact isAlgebraic_one.sub (hc.mul hc)
  · intro hs
    have e := circle h k
    rw [hs] at e
    nlinarith [mul_pos (sub_pos.mpr h₀) (sub_pos.mpr hπ)]

end HyperbolicPolygons.LB
