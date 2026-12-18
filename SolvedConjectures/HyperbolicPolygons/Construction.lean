import SolvedConjectures.HyperbolicPolygons.Convex
import SolvedConjectures.HyperbolicPolygons.LowerBound

namespace HyperbolicPolygons
open Strip

/-- Every edge except possibly the two horizontal edges has length one or two. -/
lemma Strip.count {n : ℕ} [NeZero n] (hn : 4 ≤ n) :
    n - 2 ≤ algebraicSides (polygon n) := by
  classical
  let bad := Finset.univ.filter fun i => ¬ IsAlgebraic ℚ (side (polygon n) i)
  have total : algebraicSides (polygon n) + bad.card = n := by
    unfold algebraicSides bad
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, ZMod.card]
  let a : ZMod n := ↑(n-1 : ℕ)
  let b : ZMod n := ↑((n-1)/2 : ℕ)
  have sub : bad ⊆ ({a,b} : Finset (ZMod n)) := by
    intro i hi
    have h := (Finset.mem_filter.mp hi).2
    rcases jump hn i.val_lt (i+1).val_lt (nextVal i) with ⟨_,s,_⟩ | ⟨_,_,g,_⟩
    · exfalso
      apply h
      unfold side polygon
      rcases s.1 with e|e <;> rw [e]
      · exact isAlgebraic_one
      · simpa using (isAlgebraic_natCast (R := ℚ) (A := ℝ) 2)
    · simp only [Finset.mem_insert,Finset.mem_singleton]
      rcases g with g|g
      · left
        unfold a
        rw [show n-1=i.val by omega,ZMod.natCast_zmod_val]
      · right
        unfold b
        rw [← g,ZMod.natCast_zmod_val]
  have small : bad.card ≤ 2 := (Finset.card_le_card sub).trans Finset.card_le_two
  omega

theorem construction (n : ℕ) [NeZero n] (hn : 4 ≤ n) :
    ∃ P : ZMod n → UpperHalfPlane,
      IsRationalAngled P ∧ IsStrictlyConvex P ∧ algebraicSides P = n - 2 := by
  refine ⟨polygon n, rational hn, convex hn, ?_⟩
  have lo := Strip.count hn
  have hi := lower_bound n (polygon n) (rational hn)
  omega

end HyperbolicPolygons
