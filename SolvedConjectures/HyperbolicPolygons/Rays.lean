import SolvedConjectures.HyperbolicPolygons.Strip

noncomputable section
namespace HyperbolicPolygons.Strip
open Real UpperHalfPlane

structure Node where
  e : ℝ
  k : ℕ
  p : Profile

def V (v : Node) := pt v.e v.k v.p

def H (v w : Node) :=
  D v.k w.k * v.p.s * w.p.c - (v.e*w.e)*v.p.c*w.p.s
def J (v w : Node) := E v.k w.k * w.p.c

structure Ray (v w : Node) (x y : ℝ) : Prop where
  pos : 0 < dist (V v) (V w)
  fst : H v w = x * sinh (dist (V v) (V w))
  snd : J v w = y * sinh (dist (V v) (V w))

lemma dot (v w z : Node) (hv : v.e^2=1) (hw : w.e^2=1) (hz : z.e^2=1) :
    cosh (dist (V v) (V w)) * cosh (dist (V v) (V z)) - cosh (dist (V w) (V z)) =
    H v w * H v z + J v w * J v z := by
  unfold V H J
  rw [metric hv hw, metric hv hz, metric hw hz, Dsub v.k w.k z.k]
  linear_combination (D v.k w.k * D v.k z.k * w.p.c * z.p.c -
    v.e^2*w.e*z.e*w.p.s*z.p.s)*v.p.unit - w.e*z.e*w.p.s*z.p.s*hv

lemma angle_ray {v w z : Node} {x y u b : ℝ} (hv : v.e^2=1) (hw : w.e^2=1)
    (hz : z.e^2=1) (h : Ray v w x y) (g : Ray v z u b) :
    angle (V w) (V v) (V z) = arccos (x*u+y*b) := by
  rw [angle, dot v w z hv hw hz, h.fst, h.snd, g.fst, g.snd]
  congr 1
  rw [div_eq_iff (mul_ne_zero (sinh_pos_iff.mpr h.pos).ne' (sinh_pos_iff.mpr g.pos).ne')]
  ring

lemma dist_eq {u v : ℍ} {x : ℝ} (hx : 0 ≤ x)
    (h : cosh (dist u v) = cosh x) : dist u v = x := by
  have e : |dist u v| = |x| := by
    apply le_antisymm <;> apply le_of_not_gt <;> rw [← cosh_lt_cosh,h] <;> exact lt_irrefl _
  simpa [abs_of_nonneg hx,abs_of_nonneg dist_nonneg] using e


lemma dc : d * B.c = C * A.c := by simp only [d,A,B]; ring
lemma tc : t * B.c = S := by
  have := ap
  simp only [t,B]
  field_simp
lemma tc' : t * A.c = L/2*S := by
  have := ap
  simp only [t,A]
  field_simp
lemma ds : d^2 - 1 = t^2 := by linarith [dt]
lemma ab : d * A.c * B.c - A.s*B.s = C := by
  change d * A.c * B.c - A.s*(C*A.s) = C
  linear_combination A.c * dc + C * A.unit
lemma baH : d * B.s * A.c - B.c * A.s = 1/2*S := by
  change d * (C*a) * A.c - B.c * a = _
  have h : t*a = 1/2 := by have := ap; unfold t; field_simp
  linear_combination -d*a*dc + a*B.c*ds + t*B.c*h + 1/2*tc

lemma bb : (2*d^2-1)*B.c*B.c - B.s*B.s = cosh 2 := by
  rw [show (2:ℝ) = 2*1 from (mul_one _).symm, cosh_two_mul]
  change (2*1*d^2-1)*B.c*B.c - B.s*B.s = C^2+S^2
  linear_combination 2*B.c^2*ds + 2*(t*B.c+S)*tc + B.unit - cs

lemma bbH : (2*d^2-1)*B.s*B.c - B.c*B.s = 1/2*sinh 2 := by
  have h : t*B.s = C/2 := by
    have := ap
    simp only [t,B]
    field_simp
  rw [show (2:ℝ) = 2*1 from (mul_one _).symm, sinh_two_mul]
  change (2*1*d^2-1)*B.s*B.c - B.c*B.s = 1/(2*1)*(2*S*C)
  linear_combination 2*B.s*B.c*ds + 2*t*B.c*h + C*tc


def Slant (v w : Node) (σ : ℝ) : Prop :=
  (dist (V v) (V w) = 1 ∨ dist (V v) (V w) = 2) ∧
  ((v.p = A ∧ Ray v w 0 σ) ∨ (v.p = B ∧ Ray v w (1/2) (σ*(L/2))))

variable {i j : ℕ} {e σ : ℝ}

lemma abRay (he : e^2=1) (hd : D i j = d) (ht : E i j = σ*t) :
    Slant ⟨e,i,A⟩ ⟨e,j,B⟩ σ := by
  have he' : e*e = 1 := by rwa [← sq]
  have h : dist (pt e i A) (pt e j B) = 1 := by
    apply dist_eq zero_le_one
    rw [metric he he, hd, he', one_mul]
    exact ab
  refine ⟨.inl h, .inl ⟨rfl, ?_⟩⟩
  constructor <;> simp only [V,H,J,h,hd,ht,he',one_mul,zero_mul]
  · exact one_pos
  · change d*A.s*B.c - A.c*(C*A.s) = 0
    linear_combination A.s*dc
  · rw [mul_assoc,tc]
    rfl

lemma baRay (he : e^2=1) (hd : D i j = d) (ht : E i j = σ*t) :
    Slant ⟨e,i,B⟩ ⟨e,j,A⟩ σ := by
  have he' : e*e = 1 := by rwa [← sq]
  have h : dist (pt e i B) (pt e j A) = 1 := by
    apply dist_eq zero_le_one
    rw [metric he he, hd, he', one_mul]
    change _ = C
    linarith only [ab]
  refine ⟨.inl h, .inr ⟨rfl, ?_⟩⟩
  constructor <;> simp only [V,H,J,h,hd,ht,he',one_mul]
  · exact one_pos
  · exact baH
  · rw [mul_assoc,tc',← mul_assoc]
    rfl

lemma bbRay (he : e^2=1) (hd : D i j = 2*d^2-1) (ht : E i j = σ*(2*d*t)) :
    Slant ⟨e,i,B⟩ ⟨e,j,B⟩ σ := by
  have he' : e*e = 1 := by rwa [← sq]
  have h : dist (pt e i B) (pt e j B) = 2 := by
    apply dist_eq (by norm_num)
    rw [metric he he, hd, he', one_mul]
    exact bb
  refine ⟨.inr h, .inr ⟨rfl, ?_⟩⟩
  constructor <;> simp only [V,H,J,h,hd,ht,he',one_mul]
  · exact two_pos
  · exact bbH
  · rw [show sinh 2 = 2*S*C by simpa [S,C] using sinh_two_mul (1:ℝ),d]
    linear_combination σ*L*C*tc

lemma flatRay {v w : Node} (hv : v.e^2=1) (hw : w.e = -v.e)
    (hk : w.k = v.k) (hs : 0 < v.p.s) (hs' : 0 < w.p.s) : Ray v w 1 0 := by
  have he : w.e^2=1 := by rw [hw,neg_sq,hv]
  have hj : J v w = 0 := by rw [J,hk,(same _).2,zero_mul]
  have hh : 0 < H v w := by
    rw [H,hk,(same _).1,hw,mul_neg,← sq,hv,neg_one_mul,neg_mul,sub_neg_eq_add]
    have := v.p.pos
    have := w.p.pos
    positivity
  have h := dot v w w hv he he
  rw [hj,dist_self,cosh_zero] at h
  have h' : H v w = sinh (dist (V v) (V w)) := by
    have hn : 0 ≤ sinh (dist (V v) (V w)) := sinh_nonneg_iff.mpr dist_nonneg
    nlinarith [cosh_sq_sub_sinh_sq (dist (V v) (V w))]
  rw [h'] at hh
  exact ⟨sinh_pos_iff.mp hh, by rw [one_mul,h'], by rw [zero_mul,hj]⟩

end HyperbolicPolygons.Strip
