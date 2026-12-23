import PutVerification.Scale

noncomputable section
open AmericanPut Set
open scoped Real
namespace PutVerification

def upperArg (k t z : ℝ) := ((1+k)*t-z)/√(2*t)
def lowerArg (k t z : ℝ) := upperArg k t z - √(2*t)
def callCost (k L t y : ℝ) := Real.exp (-y) *
  (normalCDF (upperArg k t (L+y)) - Real.exp (L+y-k*t) * normalCDF (lowerArg k t (L+y)))

variable {L k H A ε s t v y : ℝ}

lemma Scale.args (p : Scale L k H A ε) (hs : |s| ≤ 8192) (hv : |v| ≤ H)
    (ht : t = L+√(2*L)*s+v) (hy : |y| ≤ 100000001) :
    |upperArg k t (L+y)-s| ≤ 1/A ∧ lowerArg k t (L+y) ≤ -A := by
  have hb := p.big
  have ha := p.aux
  have ha0 : 0 < A := by linarith
  have hL := p.large
  obtain ⟨htl,hth⟩ := ht.symm ▸ p.mid hs hv
  have htp : 0 < t := by linarith
  have hR := p.root
  have hr : H ≤ √(2*L) := by nlinarith
  have hsq := Real.sq_sqrt (show 0 ≤ 2*L by linarith)
  have hsq' := Real.sq_sqrt (show 0 ≤ 2*t by linarith)
  have hr' : 0 < √(2*t) := by positivity
  have hx : √(2*L) ≤ 2*√(2*t) := by nlinarith
  have hδ : |√(2*L)-√(2*t)| ≤ 20000 := by
    obtain ⟨hs₁,hs₂⟩ := abs_le.mp hs
    obtain ⟨hv₁,hv₂⟩ := abs_le.mp hv
    have h0 := Real.sqrt_nonneg (2*L)
    have h₁ := mul_le_mul_of_nonneg_left hs₁ h0
    have h₂ := mul_le_mul_of_nonneg_left hs₂ h0
    have hsum : 0 < √(2*L)+√(2*t) := by positivity
    rw [abs_le]
    constructor <;> apply (mul_le_mul_iff_left₀ hsum).mp <;> nlinarith
  have hc : k*t ≤ 1 := by nlinarith [p.kt,p.kp]
  have he : |upperArg k t (L+y)-s| ≤ 1/A := by
    unfold upperArg
    rw [div_sub' hr'.ne',mul_comm (√(2*t)) s,abs_div,abs_of_pos hr',div_le_div_iff₀ hr' ha0]
    have hmul := mul_le_mul hδ hs (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at hmul
    have hn : |((1+k)*t-(L+y))-s*√(2*t)| ≤ A/2 := by
      obtain ⟨hm,hM⟩ := abs_le.mp hmul
      obtain ⟨h₁,h₂⟩ := abs_le.mp hv
      obtain ⟨h₃,h₄⟩ := abs_le.mp hy
      rw [abs_le]
      constructor <;> linarith [mul_nonneg p.kp.le htp.le]
    nlinarith [mul_le_mul_of_nonneg_right hn ha0.le]
  refine ⟨he,?_⟩
  have hu := (abs_le.mp he).2
  have ho : 1/A ≤ 1 := (div_le_one ha0).mpr (by linarith)
  unfold lowerArg
  nlinarith [(abs_le.mp hs).2]

lemma Scale.call (p : Scale L k H A ε) (hs : |s| ≤ 8192) (hv : |v| ≤ H)
    (ht : t = L+√(2*L)*s+v) (hy : |y| ≤ 100000001) :
    (1-ε)*Real.exp (Real.log (normalCDF s)-y) ≤ callCost k L t y ∧
    callCost k L t y ≤ (1+ε)*Real.exp (Real.log (normalCDF s)-y) := by
  let z := L+y
  let r := upperArg k t z
  let q := lowerArg k t z
  have hA : 0 < A := by linarith [p.big,p.aux]
  have htp : 0 < t := by linarith [(p.mid hs hv).1,p.large]
  obtain ⟨h1,h2⟩ := p.args hs hv ht hy
  change |r-s| ≤ 1/A at h1
  change q ≤ -A at h2
  have hq : q < 0 := by linarith
  have heq : z-k*t + -(q^2)/2 = -(r^2)/2 := by
    have hh : r * √(2*t) = (1+k)*t-z :=
      div_mul_cancel₀ _ (by positivity)
    change z-k*t + -((r-√(2*t))^2)/2 = _
    nlinarith [Real.sq_sqrt (show 0 ≤ 2*t by positivity)]
  have hb : Real.exp (z-k*t)*normalCDF q ≤ 1/A := by
    refine (mul_le_mul_of_nonneg_left (mills hq) (Real.exp_pos _).le).trans ?_
    rw [← mul_div_assoc,← Real.exp_add,heq]
    exact div_le_div₀ zero_le_one (Real.exp_le_one_iff.mpr (by nlinarith)) hA (by linarith)
  have hp := mul_nonneg (Real.exp_pos (z-k*t)).le (cdf_pos q).le
  have hrel := p.rel.trans (mul_le_mul_of_nonneg_left (cdf_lower hs) p.ep.le)
  rw [show 10/A = 10*(1/A) by ring] at hrel
  obtain ⟨h₁,h₂⟩ := abs_le.mp ((cdf_lipschitz r s).trans h1)
  change _ ≤ Real.exp (-y)*(normalCDF r - Real.exp (z-k*t)*normalCDF q) ∧
    Real.exp (-y)*(normalCDF r - Real.exp (z-k*t)*normalCDF q) ≤ _
  rw [sub_eq_neg_add (Real.log (normalCDF s)) y,Real.exp_add,Real.exp_log (cdf_pos s)]
  constructor <;> rw [mul_left_comm _ (Real.exp (-y))] <;>
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le <;> linarith [one_div_pos.mpr hA]

end PutVerification
