import SolvedConjectures.HyperbolicPolygons.Defs

noncomputable section
namespace HyperbolicPolygons.Strip
open Real UpperHalfPlane

def C := cosh 1
def S := sinh 1
def L := √3
def a := 1 / √(3*C^2 - 4)
def d := L*C/2
def t := 1/(2*a)
def r := d+t

lemma cp : 0 < C := cosh_pos _
lemma sp : 0 < S := sinh_pos_iff.mpr one_pos
lemma lp : 0 < L := by unfold L; positivity
lemma ls : L^2 = 3 := Real.sq_sqrt (by norm_num)
lemma cs : C^2 - S^2 = 1 := cosh_sq_sub_sinh_sq _
lemma rad : 0 < 3*C^2 - 4 := by
  have h : 1 < S := self_lt_sinh_iff.mpr one_pos
  nlinarith [cs]
lemma ap : 0 < a := one_div_pos.mpr (sqrt_pos.2 rad)
lemma asq : (3*C^2 - 4)*a^2 = 1 := by
  unfold a
  rw [div_pow, sq_sqrt rad.le]
  have := rad
  field_simp
lemma dp : 0 < d := by have := lp; have := cp; unfold d; positivity
lemma tp : 0 < t := by have := ap; unfold t; positivity
lemma dt : d^2 - t^2 = 1 := by
  have := ap
  unfold d t
  rw [div_pow, mul_pow, ls, div_pow]
  field_simp
  linarith [asq]
lemma rp : 1 < r := by
  unfold r
  nlinarith [dt, dp, tp]
lemma rpos : 0 < r := by linarith [rp]

structure Profile where
  s : ℝ
  c : ℝ
  pos : 0 < c
  unit : c^2 - s^2 = 1

def A : Profile where
  s := a
  c := L*S*a
  pos := mul_pos (mul_pos lp sp) ap
  unit := by
    rw [mul_pow, mul_pow, ls]
    linear_combination asq - 3*a^2*cs

def B : Profile where
  s := C*a
  c := 2*S*a
  pos := mul_pos (mul_pos two_pos sp) ap
  unit := by
    linear_combination asq - 4*a^2*cs

def Profile.T (p : Profile) := p.s / p.c
lemma ta : 0 < A.T := div_pos ap A.pos
lemma tb : 0 < B.T := div_pos (mul_pos cp ap) B.pos
lemma chord : A.T * d = B.T := by
  have := lp
  have := sp
  have := ap
  simp only [Profile.T, A, B, d]
  field_simp


def R (i : ℕ) := r^i
lemma posR (i : ℕ) : 0 < R i := pow_pos rpos _
lemma inc : StrictMono R := pow_right_strictMono₀ rp

def pt (e : ℝ) (i : ℕ) (p : Profile) : ℍ :=
  ⟨⟨e * p.T * R i, R i / p.c⟩, div_pos (posR i) p.pos⟩

lemma re (e i p) : (pt e i p).re = e * p.T * R i := rfl
lemma im (e i p) : (pt e i p).im = R i / p.c := rfl

lemma circle {e : ℝ} (he : e^2 = 1) (i p) :
    (pt e i p).re^2 + (pt e i p).im^2 = R i ^ 2 := by
  rw [re, im, mul_pow, mul_pow, he, Profile.T]
  have := p.pos
  field_simp
  linear_combination -R i^2 * p.unit

lemma norm {e : ℝ} (he : e^2 = 1) (i p) :
    Complex.normSq (pt e i p) = R i ^ 2 := by
  rw [Complex.normSq_apply]
  change (pt e i p).re * (pt e i p).re + (pt e i p).im * (pt e i p).im = _
  simpa only [sq] using circle he i p

def D (i j : ℕ) := (R j/R i + R i/R j)/2
def E (i j : ℕ) := (R j/R i - R i/R j)/2

lemma Dsym (i j) : D j i = D i j := by unfold D; ring
lemma Esym (i j) : E j i = -E i j := by unfold E; ring
lemma Dsub (i j k) : D j k = D i j * D i k - E i j * E i k := by
  have := posR i
  have := posR j
  have := posR k
  unfold D E
  field_simp
  ring

lemma metric {e f : ℝ} (he : e^2 = 1) (hf : f^2 = 1) (i j p q) :
    cosh (dist (pt e i p) (pt f j q)) =
    D i j * p.c * q.c - (e*f)*p.s*q.s := by
  rw [UpperHalfPlane.cosh_dist', sub_sq]
  have h := circle he i p
  have h' := circle hf j q
  rw [show (pt e i p).re^2 - 2*(pt e i p).re*(pt f j q).re +
    (pt f j q).re^2 + (pt e i p).im^2 + (pt f j q).im^2 = R i^2 + R j^2 -
    2*(pt e i p).re*(pt f j q).re by linarith only [h,h']]
  rw [re, re, im, im, Profile.T, Profile.T, D]
  have := posR i
  have := posR j
  have := p.pos
  have := q.pos
  field_simp
  ring


lemma same (i) : D i i = 1 ∧ E i i = 0 := by
  simp [D, E, (posR i).ne']

lemma step (i) : D i (i+1) = d ∧ E i (i+1) = t := by
  have h : R (i+1)/R i = r := by
    rw [R, R, pow_succ, mul_div_cancel_left₀ _ (pow_pos rpos i).ne']
  have h' : R i/R (i+1) = d-t := by
    rw [← inv_div, h, inv_eq_of_mul_eq_one_right]
    unfold r
    linarith [dt]
  rw [D,E,h,h',r]
  constructor <;> ring

lemma double (i) : D i (i+2) = 2*d^2-1 ∧ E i (i+2) = 2*d*t := by
  have h := step i
  have h' := step (i+1)
  have eq : E i (i+2) = E i (i+1)*D (i+1) (i+2) + D i (i+1)*E (i+1) (i+2) := by
    have := posR i
    have := posR (i+1)
    have := posR (i+2)
    unfold E D
    field_simp
    ring
  rw [Dsub (i+1) i (i+2), Dsym i (i+1), Esym i (i+1), eq, h.1,h.2,h'.1,h'.2]
  constructor <;> linarith [dt]

end HyperbolicPolygons.Strip
