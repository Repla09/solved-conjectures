import SolvedConjectures.HyperbolicPolygons.Lindemann
import Mathlib.RingTheory.Algebraic.Basic

/-! Exponential polynomials with a strict upper bound on their exponents. -/
noncomputable section
namespace HyperbolicPolygons.LB
open Real

abbrev Alg (x : ℝ) := IsAlgebraic ℚ x

inductive Below (a : ℝ) : ℝ → Prop
  | zero : Below a 0
  | term {b : ℝ} : Alg b → b < a → Below a (exp b)
  | add {x y : ℝ} : Below a x → Below a y → Below a (x + y)
  | scale {c x : ℝ} : Alg c → Below a x → Below a (c * x)

variable {a b c x y : ℝ}

lemma Below.mono (h : Below a x) (hab : a ≤ b) : Below b x := by
  induction h with
  | zero => exact .zero
  | term ht hl => exact .term ht (hl.trans_le hab)
  | add _ _ i j => exact .add i j
  | scale hc _ i => exact .scale hc i

lemma Below.shift (h : Below a x) (hb : Alg b) : Below (a + b) (exp b * x) := by
  induction h with
  | zero => rw [mul_zero]; exact .zero
  | term ht hl =>
    rw [mul_comm, ← exp_add]
    exact .term (ht.add hb) (add_lt_add_left hl _)
  | add _ _ i j => rw [mul_add]; exact .add i j
  | scale hc _ i => rw [mul_left_comm]; exact .scale hc i

private abbrev Index := {t : ℝ // Alg t}
private def E (i : Index) : ℂ := Complex.exp i.val

private lemma algCast (h : Alg c) : IsAlgebraic ℚ (c : ℂ) := by
  simpa only [Complex.coe_algebraMap] using h.algebraMap (A := ℂ)

private lemma inSpan (h : Below a x) :
    (x : ℂ) ∈ Submodule.span (integralClosure ℚ ℂ) (E '' {i | i.val < a}) := by
  induction h with
  | zero => simp
  | @term t ht hl =>
    rw [Complex.ofReal_exp]
    exact Submodule.subset_span ⟨⟨t, ht⟩, hl, rfl⟩
  | add _ _ i j => rw [Complex.ofReal_add]; exact Submodule.add_mem _ i j
  | @scale r z hr _ i =>
    let d : integralClosure ℚ ℂ := ⟨r, (algCast hr).isIntegral⟩
    rw [Complex.ofReal_mul]
    exact Submodule.smul_mem _ d i

lemma exp_not_below (ha : Alg a) : ¬ Below a (exp a) := by
  have li : LinearIndependent (integralClosure ℚ ℂ) E :=
    Complex.linearIndependent_exp (fun i : Index => (i.val : ℂ))
      (fun i => algCast i.property) (Complex.ofReal_injective.comp Subtype.val_injective)
  intro h
  apply li.notMem_span_image (x := ⟨a, ha⟩) (s := {i | i.val < a}) (lt_irrefl a)
  simpa only [E, Complex.ofReal_exp] using inSpan h

/-- The coefficient at exponent a is b, possibly zero. -/
structure Coeff (a b x : ℝ) : Prop where
  alg : Alg b
  rest : Below a (x - b * exp a)

lemma Coeff.ne (h : Coeff a b x) (ha : Alg a) (hb : b ≠ 0) : x ≠ 0 := by
  intro e
  apply exp_not_below ha
  convert Below.scale h.alg.neg.inv h.rest using 1
  rw [e]
  field_simp
  ring

lemma Coeff.add {d : ℝ} (h : Coeff a b x) (k : Coeff a d y) :
    Coeff a (b+d) (x+y) := by
  refine ⟨h.alg.add k.alg, ?_⟩
  convert h.rest.add k.rest using 1
  ring

lemma Coeff.scale (h : Coeff a b x) (hc : Alg c) : Coeff a (c*b) (c*x) := by
  refine ⟨hc.mul h.alg, ?_⟩
  convert Below.scale hc h.rest using 1
  ring

lemma Coeff.weaken (h : Coeff a b x) (ha : Alg a) (hac : a < c) : Coeff c 0 x := by
  refine ⟨isAlgebraic_zero, ?_⟩
  convert (h.rest.mono hac.le).add (.scale h.alg (.term ha hac)) using 1
  ring

lemma Coeff.shift (h : Coeff a b x) (hc : Alg c) : Coeff (a+c) b (exp c * x) := by
  refine ⟨h.alg, ?_⟩
  convert h.rest.shift hc using 1
  rw [exp_add]
  ring


lemma Coeff.backShift (h : Coeff a b x) (ha : Alg a) (hc : Alg c) (hp : 0 < c) :
    Coeff (a+c) 0 (exp (-c) * x) :=
  (h.shift hc.neg).weaken (ha.add hc.neg) (by linarith)

lemma halfAlg : Alg (1/2) := by
  have h : Alg 1 := isAlgebraic_one
  rw [one_div, show (2:ℝ) = 1+1 by norm_num]
  exact (h.add h).inv

lemma boost {d l : ℝ} (hx : Coeff a b x) (hy : Coeff a d y)
    (ha : Alg a) (hl : Alg l) (hp : 0 < l) :
    Coeff (a+l) ((b+d)/2) (cosh l*x + sinh l*y) ∧
    Coeff (a+l) (-((b+d)/2)) (-(sinh l*x + cosh l*y)) := by
  have h₁ := (hx.add hy).shift hl
  have hn : Alg (-1) := isAlgebraic_one.neg
  have h₂ := (hx.add (hy.scale hn)).backShift ha hl hp
  constructor
  · convert (h₁.add h₂).scale halfAlg using 1
    · ring
    · rw [cosh_eq, sinh_eq]; ring
  · convert (h₁.add (h₂.scale hn)).scale halfAlg.neg using 1
    · ring
    · rw [cosh_eq, sinh_eq]; ring

/-- Projected position, backwards tangent and normal, ready for any genuine turn. -/
def Ready (x y z : ℝ) : Prop :=
  ∃ a b d e : ℝ, Alg a ∧ Coeff a b x ∧ Coeff a d y ∧ Coeff a e z ∧
    ∀ c s : ℝ, c < 1 → s ≠ 0 → b + (c*d+s*e) ≠ 0

lemma start : Ready 0 0 (-1) := by
  have h : Coeff 0 0 0 := ⟨isAlgebraic_zero, by simp; exact .zero⟩
  refine ⟨0, 0, 0, -1, isAlgebraic_zero, h, h,
    ⟨isAlgebraic_one.neg, by simp; exact .zero⟩, ?_⟩
  intro c s _ hs
  simpa using hs

lemma advance {z s l : ℝ} (H : Ready x y z) (hc : Alg c) (hs : Alg s)
    (hc' : c < 1) (hs' : s ≠ 0) (hl : Alg l) (hp : 0 < l) :
    let t := c*y + s*z
    let p := cosh l*x + sinh l*t
    p ≠ 0 ∧ Ready p (-(sinh l*x + cosh l*t)) (s*y + -c*z) := by
  obtain ⟨a,b,d,e,ha,hx,hy,hz,h⟩ := H
  have ht := (hy.scale hc).add (hz.scale hs)
  obtain ⟨h₁,h₂⟩ := boost hx ht ha hl hp
  have Hn := div_ne_zero (h c s hc' hs') (two_ne_zero : (2:ℝ) ≠ 0)
  refine ⟨h₁.ne (ha.add hl) Hn, a+l, _, _, 0, ha.add hl, h₁, h₂,
    ((hy.scale hs).add (hz.scale hc.neg)).weaken ha (by linarith), ?_⟩
  intro r t hr _
  convert mul_ne_zero (sub_pos.mpr hr).ne' Hn using 1
  ring

end HyperbolicPolygons.LB
