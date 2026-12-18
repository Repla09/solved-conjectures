import SolvedConjectures.HyperbolicPolygons.Order

noncomputable section
namespace HyperbolicPolygons.Strip
open Real UpperHalfPlane

variable {n i j k u w : ℕ} {e : ℝ}

lemma det (p q z : ℍ) :
    orient p q z = (q.re-p.re)*(Complex.normSq z-Complex.normSq p) -
      (z.re-p.re)*(Complex.normSq q-Complex.normSq p) := by
  simp [orient,Matrix.det_fin_three]
  ring

lemma gap (u k : ℕ) :
    r * (R k^2 + R u^2 - 2*R u*d*R k) =
    (R k - R (u+1)) * (R (k+1) - R u) := by
  have eq : r^2+1=2*d*r := by unfold r; linarith [dt]
  rw [show R (u+1)=R u*r from pow_succ r u,show R (k+1)=R k*r from pow_succ r k]
  linear_combination R k * R u * eq

def gapAt (u : ℕ) (v : Node) :=
  A.T * (R v.k^2 + R u^2) - 2*R u*v.p.T*R v.k

lemma gapA (u k : ℕ) (e : ℝ) :
    gapAt u ⟨e,k,A⟩ = A.T*(R k-R u)^2 := by simp only [gapAt]; ring

lemma gapB (u k : ℕ) (e : ℝ) :
    r * gapAt u ⟨e,k,B⟩ = A.T * ((R k-R (u+1))*(R (k+1)-R u)) := by
  simp only [gapAt]
  rw [← gap,← chord]
  ring

lemma onLine (hn : 4 ≤ n) (hu : u+2<n) (e : ℝ) :
    gapAt u (chain n e u)=0 ∧ gapAt u (chain n e (u+2))=0 := by
  constructor
  · unfold chain kind
    split
    · rw [gapA,show ht n u=u by unfold ht; omega, sub_self]
      ring
    · apply mul_left_cancel₀ rpos.ne'
      rw [gapB,show ht n u+1=u by unfold ht; omega, sub_self]
      ring
  · unfold chain kind
    split
    · rw [gapA,show ht n (u+2)=u by unfold ht; omega, sub_self]
      ring
    · apply mul_left_cancel₀ rpos.ne'
      rw [gapB,show ht n (u+2)=u+1 by unfold ht; omega, sub_self]
      ring

lemma offLine (hn : 4 ≤ n) (hu : u+2<n) (hw : w<n) (h : w<u ∨ u+2<w) (e : ℝ) :
    0 < gapAt u (chain n e w) := by
  unfold chain kind
  split
  · rw [gapA]
    exact mul_pos ta (sq_pos_of_ne_zero (sub_ne_zero.mpr
      (inc.injective.ne (show ht n w ≠ u by unfold ht; omega))))
  · refine pos_of_mul_pos_right ?_ rpos.le
    rw [gapB]
    apply mul_pos ta
    rcases h with h|h
    · exact mul_pos_of_neg_of_neg (sub_neg.mpr (inc (by unfold ht; omega)))
        (sub_neg.mpr (inc (by unfold ht; omega)))
    · exact mul_pos (sub_pos.mpr (inc (by unfold ht; omega)))
        (sub_pos.mpr (inc (by unfold ht; omega)))

lemma posT (n w) : 0 < (kind n w).T := by
  unfold kind
  split
  · exact ta
  · exact tb


def line (e : ℝ) (u : ℕ) (p : ℍ) :=
  A.T * (Complex.normSq p + R u^2) - 2*R u*e*p.re

lemma line_eq (he : e^2=1) (u n w) :
    line e u (V (chain n e w)) = gapAt u (chain n e w) := by
  simp only [line,V,chain,norm he,re,gapAt]
  linear_combination -2*R u*(kind n w).T*R (ht n w)*he

lemma line_opp (he : e^2=1) (u n w) :
    0 < line e u (V (chain n (-e) w)) := by
  have hh : (-e)^2=1 := by rwa [neg_sq]
  simp only [line,V,chain,norm hh,re]
  rw [show 2*R u*e*(-e*(kind n w).T*R (ht n w)) = -(2*R u*(kind n w).T*R (ht n w)) by
    linear_combination -2*R u*(kind n w).T*R (ht n w)*he,sub_neg_eq_add]
  have := ta
  have := posT n w
  have := posR u
  have := posR (ht n w)
  positivity


lemma supported {p q z : ℍ} (hp : line e u p=0) (hq : line e u q=0)
    (hz : 0 < line e u z) (hy : Complex.normSq p < Complex.normSq q) :
    0 < e*orient p q z := by
  refine pos_of_mul_pos_right ?_ (mul_pos two_pos (posR u)).le
  have eq : 2*R u*(e*orient p q z) =
      (Complex.normSq q-Complex.normSq p)*line e u z := by
    rw [det]
    unfold line at hp hq ⊢
    linear_combination (Complex.normSq z-Complex.normSq q)*hp -
      (Complex.normSq z-Complex.normSq p)*hq
  rw [eq]
  exact mul_pos (sub_pos.mpr hy) hz

lemma Y (n i) : Complex.normSq (V (node n i)) = R (ht n (idx n i))^2 :=
  norm (sqsign n i) _ _

lemma rising (hn : 4 ≤ n) (hi : i<n) (hj : j<n) (hk : k<n)
    (hi' : k ≠ i) (hj' : k ≠ j)
    (h : idx n j = idx n i + 2) (hs : sign n j = sign n i) :
    0 < sign n i * orient (V (node n i)) (V (node n j)) (V (node n k)) := by
  have bi := bound hi
  have bj := bound hj
  have bk := bound hk
  have hu : idx n i+2<n := by omega
  have he : sign n i ^2 = 1 := sqsign n i
  have hh := onLine hn hu (sign n i)
  apply supported (u := idx n i)
  · unfold node
    rw [line_eq he]
    exact hh.1
  · unfold node
    rw [hs,h,line_eq he]
    exact hh.2
  · unfold node
    by_cases eq : sign n k = sign n i
    · rw [eq,line_eq he]
      apply offLine hn hu bk
      have h1 := inj hk hi hi'
      have h2 := inj hk hj hj'
      have h3 : idx n k ≠ idx n i+1 := by
        unfold sign at eq
        unfold idx
        split_ifs at eq ⊢ <;> first | omega | norm_num at eq
      omega
    · have opp : sign n k = -sign n i := by
        unfold sign at eq ⊢
        split_ifs at eq ⊢ <;> first | norm_num at eq; done | norm_num
      rw [opp]
      exact line_opp he _ _ _
  · rw [Y,Y]
    exact pow_lt_pow_left₀ (inc (by unfold ht; omega)) (posR _).le (by decide)

lemma X (n i) : (V (node n i)).re =
    sign n i * (kind n (idx n i)).T * R (ht n (idx n i)) := rfl

lemma rightX (hi : 2*i<n) : 0 < (V (node n i)).re := by
  rw [X,sign,ite_eq_left hi,one_mul]
  exact mul_pos (posT _ _) (posR _)

lemma leftX (hi : ¬2*i<n) : (V (node n i)).re < 0 := by
  rw [X,sign,ite_eq_right hi,neg_one_mul,neg_mul]
  exact neg_neg_of_pos (mul_pos (posT _ _) (posR _))


lemma ylt (h : ht n (idx n i) < ht n (idx n j)) :
    Complex.normSq (V (node n i)) < Complex.normSq (V (node n j)) := by
  rw [Y,Y]
  exact pow_lt_pow_left₀ (inc h) (posR _).le (by decide)

lemma strictlyLeft (hn : 4 ≤ n) (hi : i<n) (hj : j<n) (hk : k<n)
    (hi' : k ≠ i) (hj' : k ≠ j) (h : Next n i j) :
    0 < orient (V (node n i)) (V (node n j)) (V (node n k)) := by
  have h1 := inj hk hi hi'
  have h2 := inj hk hj hj'
  have bk := bound hk
  rcases edges hn hi hj h with ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,_,f⟩ | ⟨a,b,_,f,g⟩
  · have hh := rising hn hi hj hk hi' hj' c (by simp [sign,a,b])
    simpa only [sign,ite_eq_left a,one_mul] using hh
  · have hh := rising hn hj hi hk hj' hi' c (by simp [sign,a,b])
    rw [sign,ite_eq_right b,det] at hh
    rw [det]
    linarith only [hh]
  · have eq : Complex.normSq (V (node n j)) = Complex.normSq (V (node n i)) := by
      rw [Y,Y,show ht n (idx n j) = ht n (idx n i) by unfold ht; omega]
    rw [det,eq,sub_self,mul_zero,sub_zero]
    exact mul_pos_of_neg_of_neg (sub_neg.mpr ((leftX b).trans (rightX a)))
      (sub_neg.mpr (ylt (by unfold ht; omega)))
  · have eq : Complex.normSq (V (node n j)) = Complex.normSq (V (node n i)) := by
      rw [Y,Y,show ht n (idx n j) = ht n (idx n i) by unfold ht; omega]
    rw [det,eq,sub_self,mul_zero,sub_zero]
    exact mul_pos (sub_pos.mpr ((leftX a).trans (rightX b)))
      (sub_pos.mpr (ylt (by unfold ht; omega)))

lemma convex [NeZero n] (hn : 4 ≤ n) : IsStrictlyConvex (polygon n) := by
  intro i j h g
  exact strictlyLeft hn i.val_lt (i+1).val_lt j.val_lt
    (fun e => h (by simpa using congrArg (fun a : ℕ => (a : ZMod n)) e))
    (fun e => g (by simpa using congrArg (fun a : ℕ => (a : ZMod n)) e)) (nextVal i)

end HyperbolicPolygons.Strip
