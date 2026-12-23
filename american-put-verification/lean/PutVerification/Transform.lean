import PutVerification.Laplace
import PutVerification.Expiry

/-! Two factorizations of the transition density as a moment generating function.
The time parameter uses a nonnegative statistic. The space parameter ranges over ℝ. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Real Topology ENNReal
namespace PutVerification

def tilt (ν : Measure ℝ) (w : ℝ → ℝ) := ν.withDensity fun y => ↑(w y).toNNReal

lemma transform_price {w X g : ℝ → ℝ} {c q : ℝ} (ν : Measure ℝ)
    (hm : Measurable w) (hp : ∀ y, 0 ≤ w y) (hc : 0 < c)
    (he : ∀ y, g y = c * (w y * Real.exp (q * X y))) :
    (Integrable g ν ↔ q ∈ integrableExpSet X (tilt ν w)) ∧
    (∫ y, g y ∂ν) = c * mgf X (tilt ν w) q := by
  have hm' := hm.real_toNNReal
  rw [funext he]
  constructor
  · change _ ↔ Integrable (fun y => Real.exp (q * X y)) (tilt ν w)
    rw [integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hc.ne'), tilt,
      integrable_withDensity_iff_integrable_smul hm']
    simp only [NNReal.smul_def,Real.coe_toNNReal _ (hp _),smul_eq_mul]
  · rw [integral_const_mul,mgf,tilt,integral_withDensity_eq_integral_toReal_smul
      hm'.coe_nnreal_ennreal (Eventually.of_forall fun _ => ENNReal.coe_lt_top)]
    simp only [ENNReal.coe_toReal,Real.coe_toNNReal _ (hp _),smul_eq_mul]

def rateArg (t : ℝ) := -1 / (4*t)
def pref (k t : ℝ) := Real.exp (-gamma k*t) / √(4*π*t)
def weight (k x y : ℝ) := Real.exp ((1-k)*(y-x)/2)
def sqDist (x y : ℝ) := (y-x)^2
def price (ν : Measure ℝ) (k x t : ℝ) := ∫ y, realKernel k x t y ∂ν

lemma rate_invol (t : ℝ) (ht : t ≠ 0) : rateArg (rateArg t) = t := by
  unfold rateArg; field_simp

lemma rate_neg {t : ℝ} (ht : 0 < t) : rateArg t < 0 :=
  div_neg_of_neg_of_pos (by norm_num) (by positivity)
lemma rate_pos {q : ℝ} (hq : q < 0) : 0 < rateArg q :=
  div_pos_of_neg_of_neg (by norm_num) (by linarith)
lemma pref_pos (k : ℝ) {t : ℝ} (ht : 0 < t) : 0 < pref k t := by unfold pref;positivity

lemma time_transform (ν : Measure ℝ) (k x : ℝ) {t : ℝ} (ht : 0 < t) :
    (Integrable (realKernel k x t) ν ↔
      rateArg t ∈ integrableExpSet (sqDist x) (tilt ν (weight k x))) ∧
    price ν k x t = pref k t * mgf (sqDist x) (tilt ν (weight k x)) (rateArg t) := by
  apply transform_price (w := weight k x) ν (by unfold weight;fun_prop) (fun _ => (Real.exp_pos _).le) (pref_pos k ht)
  intro y
  rw [realKernel,expand_exponent k x y ht,pref,weight,sqDist,rateArg,div_mul_eq_mul_div,
    ← Real.exp_add,← Real.exp_add]
  congr 2
  field_simp;ring

def spacePref (k t x : ℝ) := Real.exp (-x^2/(4*t) - (1-k)*x/2)

lemma space_transform (ν : Measure ℝ) (k x : ℝ) {t : ℝ} (ht : 0 < t) :
    (Integrable (realKernel k x t) ν ↔
      x/(2*t) ∈ integrableExpSet id (tilt ν (realKernel k 0 t))) ∧
    price ν k x t = spacePref k t x * mgf id (tilt ν (realKernel k 0 t)) (x/(2*t)) := by
  apply transform_price (c := spacePref k t x) ν (by unfold realKernel;fun_prop)
    (fun y => (kernel_pos k 0 ht y).le) (Real.exp_pos _)
  intro y
  rw [realKernel,realKernel,spacePref,id,div_mul_eq_mul_div,← mul_div_assoc,
    ← Real.exp_add,← Real.exp_add]
  congr 2
  field_simp;ring

lemma arg_analytic {q : ℝ} (hq : q ≠ 0) : AnalyticAt ℝ rateArg q := by
  exact (analyticAt_const (v := (-1:ℝ))).div (analyticAt_const.mul analyticAt_id)
    (show (4:ℝ)*q ≠ 0 by positivity)

lemma sqrt_analytic {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ Real.sqrt x := by
  have hu : AnalyticAt ℝ (fun t => Real.log t * (1/2 : ℝ)) x :=
    (analyticAt_log hx).mul analyticAt_const
  apply (analyticAt_rexp.comp (f := fun t => Real.log t * (1/2 : ℝ)) hu).congr
  filter_upwards [Ioi_mem_nhds hx] with y hy
  exact ((Real.sqrt_eq_rpow y).trans (Real.rpow_def_of_pos hy _)).symm

lemma pref_analytic (k : ℝ) {t : ℝ} (ht : 0 < t) : AnalyticAt ℝ (pref k) t := by
  have hn : AnalyticAt ℝ (fun u => Real.exp (-gamma k*u)) t :=
    analyticAt_rexp.comp (f := fun u => -gamma k*u) (analyticAt_const.mul analyticAt_id)
  have hd : AnalyticAt ℝ (fun u => √(4*π*u)) t :=
    (sqrt_analytic (show 0 < 4*π*t by positivity)).comp
      (f := fun u => 4*π*u) (analyticAt_const.mul analyticAt_id)
  exact hn.div hd (show √(4*π*t) ≠ 0 by positivity)

end PutVerification
