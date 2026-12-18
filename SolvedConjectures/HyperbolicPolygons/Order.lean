import SolvedConjectures.HyperbolicPolygons.Rays

noncomputable section
namespace HyperbolicPolygons.Strip
open Real UpperHalfPlane

-- Index each chain by a virtual height, including both clipped ends.
def idx (n i : ℕ) := if 2*i < n then 2*i else 2*(n-i)-1
def sign (n i : ℕ) : ℝ := if 2*i < n then 1 else -1
def ht (n u : ℕ) := min (u-1) (n-3)
def kind (n u : ℕ) := if u = 0 ∨ u+1 = n then A else B
def chain (n : ℕ) (e : ℝ) (u : ℕ) : Node := ⟨e,ht n u,kind n u⟩
def node (n i : ℕ) := chain n (sign n i) (idx n i)

variable {n i j k u : ℕ}

def Next (n i j : ℕ) : Prop := i+1=j ∨ i+1=n ∧ j=0

lemma nextVal [NeZero n] (i : ZMod n) : Next n i.val (i+1).val := by
  have h := i.val_lt
  have e : i+1 = ((i.val+1 : ℕ) : ZMod n) := by simp
  rw [e,ZMod.val_natCast]
  by_cases h' : i.val+1 < n
  · exact .inl (Nat.mod_eq_of_lt h').symm
  · have he : i.val+1=n := by omega
    exact .inr ⟨he,by rw [he,Nat.mod_self]⟩

lemma bound (hi : i<n) : idx n i < n := by unfold idx; split <;> omega
lemma inj (hi : i<n) (hj : j<n) (hne : i ≠ j) : idx n i ≠ idx n j := by
  unfold idx
  split_ifs <;> omega

lemma sqsign (n i) : (node n i).e^2 = 1 := by
  change sign n i ^2 = 1
  unfold sign
  split <;> norm_num

lemma edges (hn : 4 ≤ n) (hi : i<n) (hj : j<n) (h : Next n i j) :
    (2*i < n ∧ 2*j < n ∧ idx n j = idx n i + 2) ∨
    (¬2*i < n ∧ ¬2*j < n ∧ idx n i = idx n j + 2) ∨
    (2*i < n ∧ ¬2*j < n ∧ 2*(i+1) ≥ n ∧
      ((idx n i = n-1 ∧ idx n j = n-2) ∨ (idx n i = n-2 ∧ idx n j = n-1))) ∨
    (¬2*i < n ∧ 2*j < n ∧ i+1=n ∧ idx n i=1 ∧ idx n j=0) := by
  unfold Next at h
  unfold idx
  split_ifs <;> omega

lemma rays (hn : 4 ≤ n) (hu : u+2<n) {e : ℝ} (he : e^2=1) :
    Slant (chain n e u) (chain n e (u+2)) 1 ∧
    Slant (chain n e (u+2)) (chain n e u) (-1) := by
  by_cases h : u=0
  · subst u
    have hd := step 0
    simp only [chain,kind,ht,ite_eq_right (show ¬(0+2=0 ∨ 0+2+1=n) by omega),
      show min (0-1) (n-3) = 0 by omega,show min (0+2-1) (n-3) = 0+1 by omega]
    exact ⟨abRay he hd.1 (by rw [one_mul,hd.2]),
      baRay he (by rw [Dsym,hd.1]) (by rw [Esym,hd.2,neg_one_mul])⟩
  have h1 : kind n u = B := ite_eq_right (by omega)
  by_cases h' : u+3=n
  · have h2 : kind n (u+2) = A := ite_eq_left (by omega)
    have hd := step (ht n u)
    unfold chain
    rw [h1,h2,show ht n (u+2) = ht n u + 1 by unfold ht; omega]
    exact ⟨baRay he hd.1 (by rw [one_mul,hd.2]),
      abRay he (by rw [Dsym,hd.1]) (by rw [Esym,hd.2,neg_one_mul])⟩
  · have h2 : kind n (u+2) = B := ite_eq_right (by omega)
    have hd := double (ht n u)
    unfold chain
    rw [h1,h2,show ht n (u+2) = ht n u + 2 by unfold ht; omega]
    exact ⟨bbRay he hd.1 (by rw [one_mul,hd.2]),
      bbRay he (by rw [Dsym,hd.1]) (by rw [Esym,hd.2,neg_one_mul])⟩


lemma positive (n i) : 0 < (node n i).p.s := by
  change 0 < (kind n (idx n i)).s
  unfold kind
  split
  · exact ap
  · exact mul_pos cp ap

def Jump (n i j : ℕ) :=
  ((idx n i+2 = idx n j ∨ idx n j+2 = idx n i) ∧ Slant (node n i) (node n j) (sign n i) ∧
   Slant (node n j) (node n i) (-sign n j)) ∨
  (Ray (node n i) (node n j) 1 0 ∧ Ray (node n j) (node n i) 1 0 ∧
    (i+1=n ∨ i=(n-1)/2) ∧ (j=0 ∨ j=(n-1)/2+1))

lemma across (h : sign n j = -sign n i) (h' : ht n (idx n j) = ht n (idx n i))
    (hi : i+1=n ∨ i=(n-1)/2) (hj : j=0 ∨ j=(n-1)/2+1) : Jump n i j := by
  exact .inr ⟨flatRay (sqsign n i) h h' (positive n i) (positive n j),
    flatRay (sqsign n j) (show sign n i = -sign n j by rw [h,neg_neg])
      h'.symm (positive n j) (positive n i),hi,hj⟩

lemma jump (hn : 4 ≤ n) (hi : i<n) (hj : j<n) (h : Next n i j) : Jump n i j := by
  have bi := bound hi
  have bj := bound hj
  rcases edges hn hi hj h with ⟨a,b,c⟩ | ⟨a,b,c⟩ | ⟨a,b,c,f⟩ | ⟨a,b,c,f,g⟩
  · refine .inl ⟨.inl c.symm, ?_⟩
    simp only [node,sign,ite_eq_left a,ite_eq_left b,c]
    exact rays hn (show idx n i+2<n by omega) (show (1:ℝ)^2=1 by norm_num)
  · refine .inl ⟨.inr c.symm, ?_⟩
    simp only [node,sign,ite_eq_right a,ite_eq_right b,c,neg_neg]
    exact (rays hn (show idx n j+2<n by omega) (show (-1:ℝ)^2=1 by norm_num)).symm
  · unfold Next at h
    apply across (by simp [sign,a,b]) _ (by omega) (by omega)
    unfold ht
    omega
  · unfold Next at h
    apply across (by simp [sign,a,b]) _ (by omega) (by omega)
    unfold ht
    omega

lemma neq : A ≠ B := by
  intro h
  have hc := congrArg Profile.c h
  change L*S*a = 2*S*a at hc
  have hl : L = 2 := mul_right_cancel₀ sp.ne' (mul_right_cancel₀ ap.ne' hc)
  nlinarith [ls]

def Good (x : ℝ) : Prop := (∃ q : ℚ, x = q * π) ∧ x ≠ 0 ∧ x ≠ π

lemma good {x : ℝ} (h : x = 0 ∨ x = 1/2 ∨ x = -(1/2)) : Good (arccos x) := by
  have hp := Real.pi_pos
  rcases h with h | h | h
  · rw [h,arccos_zero]
    exact ⟨⟨1/2, by norm_num; ring⟩,by linarith,by linarith⟩
  · rw [h,← cos_pi_div_three,arccos_cos (by positivity) (by linarith)]
    exact ⟨⟨1/3, by norm_num; ring⟩,by linarith,by linarith⟩
  · rw [h,arccos_neg,← cos_pi_div_three,arccos_cos (by positivity) (by linarith)]
    exact ⟨⟨2/3, by norm_num; ring⟩,by linarith,by linarith⟩

lemma corners (hn : 4 ≤ n) (hi : i<n) (hj : j<n) (hk : k<n)
    (h : Next n i j) (g : Next n j k) :
    Good (angle (V (node n i)) (V (node n j)) (V (node n k))) := by
  rcases jump hn hi hj h with ⟨hij,_,r⟩ | ⟨_,r,_,b⟩ <;>
    rcases jump hn hj hk g with ⟨hjk,s,_⟩ | ⟨s,_,c,_⟩
  · rcases r.2 with ⟨a,r⟩ | ⟨a,r⟩ <;> rcases s.2 with ⟨b,s⟩ | ⟨b,s⟩
    · have hi' := bound hi
      have hk' := bound hk
      unfold Next at h g
      have hne := inj hi hk (by omega)
      have hb : (node n j).p = B := ite_eq_right (show ¬(idx n j=0 ∨ idx n j+1=n) by omega)
      exact (neq (a.symm.trans hb)).elim
    · exact (neq (a.symm.trans b)).elim
    · exact (neq (b.symm.trans a)).elim
    · rw [angle_ray (sqsign n j) (sqsign n i) (sqsign n k) r s]
      apply good
      right; right
      have e : sign n j ^2=1 := sqsign n j
      linear_combination -L^2/4*e - 1/4*ls
  · rcases r.2 with ⟨_,r⟩ | ⟨_,r⟩ <;> rw [angle_ray (sqsign n j) (sqsign n i) (sqsign n k) r s] <;> apply good <;> norm_num
  · rcases s.2 with ⟨_,s⟩ | ⟨_,s⟩ <;> rw [angle_ray (sqsign n j) (sqsign n i) (sqsign n k) r s] <;> apply good <;> norm_num
  · omega


def polygon (n : ℕ) (i : ZMod n) : ℍ := V (node n i.val)

lemma rational [NeZero n] (hn : 4 ≤ n) : IsRationalAngled (polygon n) := by
  have h (i : ZMod n) : Good (cornerAngle (polygon n) i) := by
    have hi := nextVal (i-1)
    rw [sub_add_cancel] at hi
    exact corners hn (i-1).val_lt i.val_lt (i+1).val_lt hi (nextVal i)
  refine ⟨?_,fun i => (h i).1,fun i => (h i).2.1,fun i => (h i).2.2⟩
  intro i
  apply dist_pos.mp
  unfold polygon
  rcases jump hn i.val_lt (i+1).val_lt (nextVal i) with ⟨_,s,_⟩ | ⟨r,_⟩
  · rcases s.1 with e|e <;> rw [e] <;> norm_num
  · exact r.pos

end HyperbolicPolygons.Strip
