import SolvedConjectures.HyperbolicPolygons.ExpTerms
import SolvedConjectures.HyperbolicPolygons.Lorentz

/-!
Project the polygon onto the normal to a distinguished side. The two endpoints
have projection zero. Starting at the second endpoint, every positive number
of steps of algebraic length gives a nonzero projection.
-/

namespace HyperbolicPolygons
open UpperHalfPlane
namespace LB

variable {n : ℕ} {P : ZMod n → ℍ}

def FrameReady (P : ZMod n → ℍ) (w : V) (i : ZMod n) : Prop :=
  Ready (B w (X (P i))) (B w (U (P i) (P (i-1)))) (B w (N (P i) (P (i-1))))

lemma step (h : IsRationalAngled P) (w : V) (i : ZMod n)
    (hi : FrameReady P w i) (ha : Alg (side P i)) :
    B w (X (P (i+1))) ≠ 0 ∧ FrameReady P w (i+1) := by
  have prev : P i ≠ P (i-1) := by simpa using (h.ne_next (i-1)).symm
  have next := h.ne_next i
  obtain ⟨hc, hs, hc', hs'⟩ :=
    turn_data prev next (h.ne_zero i) (h.ne_pi i) (h.rational i)
  unfold FrameReady
  rw [add_sub_cancel_right, move_X w next, move_U w next,
    turn_N w prev (P (i+1)), turn_U w prev (P (i+1))]
  exact advance hi hc hs hc' hs' ha (dist_pos.mpr next)

lemma walk (h : IsRationalAngled P) (i : ZMod n)
    (ha : ∀ j, j ≠ i → Alg (side P j)) (k : ℕ) (hk : k < n) :
    let w := N (P (i+1)) (P i)
    let j := i + ((k+1 : ℕ) : ZMod n)
    FrameReady P w j ∧ (0 < k → B w (X (P j)) ≠ 0) := by
  induction k with
  | zero =>
    refine ⟨?_, by simp⟩
    simp only [zero_add, Nat.cast_one, FrameReady, add_sub_cancel_right]
    rw [N_unit (h.ne_next i).symm]
    unfold N
    rw [cross_zero, cross_zero']
    exact start
  | succ k ih =>
    let j := i + ((k+1 : ℕ) : ZMod n)
    have hj : j ≠ i := by
      intro e
      have hz : ((k+1 : ℕ) : ZMod n) = 0 := add_left_cancel (e.trans (add_zero i).symm)
      exact (Nat.not_le.mpr hk) (Nat.le_of_dvd (Nat.succ_pos _) ((ZMod.natCast_eq_zero_iff _ _).mp hz))
    obtain ⟨hn, hr⟩ := step h _ j (ih (by omega)).1 (ha j hj)
    have eq : i + ((k.succ+1 : ℕ) : ZMod n) = j+1 := by
      rw [Nat.cast_add_one, ← add_assoc]
    dsimp only
    rw [eq]
    exact ⟨hr, fun _ => hn⟩

lemma cannot_close [NeZero n] (h : IsRationalAngled P) (i : ZMod n)
    (ha : ∀ j, j ≠ i → Alg (side P j)) : False := by
  have hn : 0 < n := NeZero.pos n
  have hn' : n ≠ 1 := by
    intro e
    have hz : (1 : ZMod n) = 0 := by
      simpa only [Nat.cast_one] using (show ((1 : ℕ) : ZMod n) = 0 from
        (ZMod.natCast_eq_zero_iff _ _).mpr (by simp [e]))
    exact h.ne_next i (by rw [hz, add_zero])
  have end_ne := (walk h i ha (n-1) (by omega)).2 (by omega)
  rw [Nat.sub_add_cancel hn, ZMod.natCast_self, add_zero] at end_ne
  apply end_ne
  rw [move_X _ (h.ne_next i).symm, N, cross_zero, cross_zero']
  ring

end LB

theorem lower_bound (n : ℕ) [NeZero n] (P : ZMod n → UpperHalfPlane)
    (h : IsRationalAngled P) : algebraicSides P + 2 ≤ n := by
  classical
  let bad := Finset.univ.filter fun i => ¬ IsAlgebraic ℚ (side P i)
  have total : algebraicSides P + bad.card = n := by
    unfold algebraicSides bad
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, ZMod.card]
  by_contra hf
  have small : bad.card ≤ 1 := by omega
  obtain ⟨i, hi⟩ := Finset.card_le_one_iff_subset_singleton.mp small
  apply LB.cannot_close h i
  intro j hj
  by_contra e
  exact hj (Finset.mem_singleton.mp (hi (Finset.mem_filter.mpr ⟨Finset.mem_univ j, e⟩)))

end HyperbolicPolygons
