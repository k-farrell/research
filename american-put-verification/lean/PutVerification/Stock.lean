import PutVerification.Theorem

/-! Original stock-price formulation of the payoff-function claim. -/
noncomputable section
open AmericanPut AmericanPut.Stochastic MeasureTheory ProbabilityTheory Set Filter
open scoped Real NNReal Topology
namespace PutVerification

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  (M : Market Ω μ) (p : BS)

def exercise (S : ℝ) := max (p.strike - S) 0

def american (S v : ℝ) :=
  optimalStoppingPut p μ (Filtration.natural M.W M.meas) M.W S v.toNNReal

def european (f : ℝ → ℝ) (S v : ℝ) :=
  Real.exp (-p.rate*v) * ∫ ω, f (stockProcess p M.W S v.toNNReal ω) ∂μ

/-- The requirements at expiry and at positive maturities are written separately.
Values of f at nonpositive stock prices are immaterial. -/
structure StockRepresentation (T : ℝ) (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  expiry : ∀ S, 0 < S → exercise p S ≤ f S
  finite : ∀ S v, 0 < S → 0 < v → v ≤ T →
    Integrable (fun ω => f (stockProcess p M.W S v.toNNReal ω)) μ
  cover : ∀ S v, 0 < S → 0 < v → v ≤ T → exercise p S ≤ european M p f S v
  matchValue : ∀ S v, 0 < S → 0 < v → v ≤ T → exercise p S < american M p S v →
    european M p f S v = american M p S v

def normalized (f : ℝ → ℝ) (x : ℝ) := f (spot p x) / p.strike

lemma normalize_exercise (x : ℝ) : payoff x = exercise p (spot p x) / p.strike := by
  rw [eq_div_iff p.strike_pos.ne',payoff,max_mul_of_nonneg _ _ p.strike_pos.le,
    zero_mul,sub_mul,one_mul,mul_comm,exercise,spot]

lemma gaussian_kernel (k x y : ℝ) {t : ℝ} (ht : 0 < t) :
    realKernel k x t y = Real.exp (-k*t) *
      gaussianPDFReal (x+(1-k)*t) (2*t).toNNReal y := by
  rw [realKernel,gaussianPDFReal,Real.coe_toNNReal _ (by positivity),
    show 2*π*(2*t) = 4*π*t by ring,show 2*(2*t) = 4*t by ring,
    sub_add_eq_sub_sub,neg_div,Real.exp_sub,Real.exp_neg]
  ring

lemma terminal_law (x : ℝ) {t : ℝ} (ht : 0 < t) :
    HasLaw (fun ω => x+(1-ratio p)*t + -p.volatility * M.W (t/speed p).toNNReal ω)
      (gaussianReal (x+(1-ratio p)*t) (2*t).toNNReal) μ := by
  have h := gaussianReal_const_add (gaussianReal_const_mul
    (M.brownian.toIsPreBrownianReal.hasLaw_eval (t/speed p).toNNReal) (-p.volatility))
    (x+(1-ratio p)*t)
  rw [mul_zero,zero_add] at h
  have he : NNReal.mk ((-p.volatility)^2) (sq_nonneg _) * (t/speed p).toNNReal =
      (2*t).toNNReal := by
    ext
    rw [NNReal.coe_mul,NNReal.coe_mk,Real.coe_toNNReal _ (div_pos ht (speed_pos p)).le,
      Real.coe_toNNReal _ (by positivity),neg_sq]
    have hv := p.volatility_pos
    unfold speed Dividends.diffusionTimeScale
    field_simp
  rwa [he] at h

lemma terminal_spot (hq : p.dividend = 0) (x : ℝ) {t : ℝ} (ht : 0 < t) (ω : Ω) :
    stockProcess p M.W (spot p x) (t/speed p).toNNReal ω =
    spot p (x+(1-ratio p)*t + -p.volatility * M.W (t/speed p).toNNReal ω) := by
  rw [stockProcess,spot,spot,Real.coe_toNNReal _ (div_pos ht (speed_pos p)).le,
    mul_assoc,← Real.exp_add,Dividends.drift,hq,sub_zero,ratio]
  have hs := speed_pos p
  congr 2
  field_simp;ring

lemma european_kernel (hq : p.dividend = 0) {f : ℝ → ℝ} (hm : Measurable f)
    (x : ℝ) {t : ℝ} (ht : 0 < t) :
    (∫ y, normalized p f y * realKernel (ratio p) x t y) =
      european M p f (spot p x) (t / speed p) / p.strike := by
  have hl := terminal_law M p x ht
  have hm' : Measurable (fun y => f (spot p y)) := hm.comp (by unfold spot;fun_prop)
  have he := hl.integral_comp hm'.aestronglyMeasurable
  simp only [Function.comp_apply,← terminal_spot M p hq x ht] at he
  rw [integral_gaussianReal_eq_integral_smul (Real.toNNReal_pos.mpr
    (show 0 < 2*t by positivity)).ne'] at he
  rw [european,he,← integral_const_mul,← integral_div]
  apply integral_congr_ae
  filter_upwards with y
  rw [gaussian_kernel _ _ _ ht,normalized,smul_eq_mul,
    show -ratio p*t = -p.rate*(t/speed p) by unfold ratio;ring]
  ring

end PutVerification

namespace PutVerification

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  (M : Market Ω μ) (p : BS)

lemma european_finite (hq : p.dividend = 0) {f : ℝ → ℝ} (hm : Measurable f)
    (x : ℝ) {t : ℝ} (ht : 0 < t)
    (hi : Integrable (fun ω => f (stockProcess p M.W (spot p x) (t/speed p).toNNReal ω)) μ) :
    Integrable (fun y => normalized p f y * realKernel (ratio p) x t y) := by
  let m := x+(1-ratio p)*t
  let v := (2*t).toNNReal
  let F := fun y => f (spot p y)
  have hl := terminal_law M p x ht
  have hm' : Measurable F := hm.comp (by unfold spot;fun_prop)
  have hF : Integrable F (gaussianReal m v) := by
    rw [← hl.map_eq,integrable_map_measure hm'.aestronglyMeasurable hl.aemeasurable]
    simpa only [Function.comp_def,F,← terminal_spot M p hq x ht] using hi
  have hv : v ≠ 0 := (Real.toNNReal_pos.mpr (by positivity : 0 < 2*t)).ne'
  have hg : gaussianReal m v = law (gaussianPDFReal m v) := by
    rw [gaussianReal_of_var_ne_zero _ hv,law]
    rfl
  rw [hg,(law_integral (measurable_gaussianPDFReal _ _) (gaussianPDFReal_nonneg _ _)).1] at hF
  refine ((hF.div_const p.strike).const_mul (Real.exp (-ratio p*t))).congr ?_
  filter_upwards with y
  rw [gaussian_kernel _ _ _ ht,normalized]
  dsimp only [m,v,F]
  ring

theorem normalize_representation (hq : p.dividend = 0) {T : ℝ} {f : ℝ → ℝ}
    (h : StockRepresentation M p T f) :
    RepresentsFunction (ratio p) (speed p*T) (M.value p) (normalized p f) := by
  have hs := speed_pos p
  have hK := p.strike_pos
  have hu {t : ℝ} (ht : t ≤ speed p*T) : t/speed p ≤ T :=
    (div_le_iff₀ hs).mpr (by rwa [mul_comm T])
  constructor
  · have := h.meas
    unfold normalized spot;fun_prop
  · intro x
    rw [normalize_exercise,normalized]
    exact div_le_div_of_nonneg_right (h.expiry _ (spot_pos p x)) hK.le
  · intro x t ht ht'
    exact european_finite M p hq h.meas x ht
      (h.finite _ _ (spot_pos p x) (div_pos ht hs) (hu ht'))
  · intro x t ht ht'
    rw [normalize_exercise,european_kernel M p hq h.meas x ht]
    exact div_le_div_of_nonneg_right (h.cover _ _ (spot_pos p x) (div_pos ht hs) (hu ht')) hK.le
  · intro x t ht ht' hx
    rw [normalize_exercise,Market.value,div_lt_div_iff_of_pos_right hK] at hx
    rw [european_kernel M p hq h.meas x ht,h.matchValue _ _ (spot_pos p x)
      (div_pos ht hs) (hu ht') hx]
    rfl

variable [IsProbabilityMeasure μ]

theorem finite_counterexample_stock :
    ¬ ∃ f, StockRepresentation M exampleParameters (2*exampleL) f := by
  rintro ⟨f,h⟩
  exact finite_counterexample_function M ⟨_,normalize_representation M exampleParameters rfl h⟩

/-- Theorem 1. The payoff-function price is an expectation of the terminal
stock payoff. The measure price uses the log-coordinate transition kernel. -/
theorem theorem_one (hq : p.dividend = 0) {T : ℝ} (hT : 0 < T)
    (hsize : Real.exp (10^12) ≤ Real.log (1 / (2*p.rate / p.volatility^2))) :
    (¬ ∃ f, StockRepresentation M p T f) ∧
    (¬ ∃ ν, Represents (ratio p) (speed p*T) (M.value p) ν) := by
  refine ⟨?_,no_measure M p hq hT hsize⟩
  rintro ⟨f,h⟩
  exact no_function M p hq hT hsize ⟨_,normalize_representation M p hq h⟩

end PutVerification
