import SolvedConjectures.HyperbolicPolygons.Construction

namespace HyperbolicPolygons

theorem main (n : ℕ) [NeZero n] (hn : 4 ≤ n) :
    IsGreatest {k | ∃ P : ZMod n → UpperHalfPlane, IsRationalAngled P ∧ algebraicSides P = k} (n - 2) ∧
    IsGreatest {k | ∃ P : ZMod n → UpperHalfPlane,
      IsRationalAngled P ∧ IsStrictlyConvex P ∧ algebraicSides P = k} (n - 2) := by
  obtain ⟨P,hP,hc,hs⟩ := construction n hn
  refine ⟨⟨⟨P,hP,hs⟩,?_⟩,⟨⟨P,hP,hc,hs⟩,?_⟩⟩
  · rintro k ⟨Q,hQ,rfl⟩
    have := lower_bound n Q hQ
    omega
  · rintro k ⟨Q,hQ,_,rfl⟩
    have := lower_bound n Q hQ
    omega

end HyperbolicPolygons
