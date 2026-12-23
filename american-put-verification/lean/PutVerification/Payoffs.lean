import PutVerification.Brownian
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! Payoffs as measures in the normalized log coordinate. -/
noncomputable section
open AmericanPut MeasureTheory Set Filter
open scoped Real NNReal ENNReal Topology

namespace PutVerification

def law (f : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ↑(f x).toNNReal)

lemma law_integral {f g : ℝ → ℝ} (hf : Measurable f) (hp : ∀ x, 0 ≤ f x) :
    (Integrable g (law f) ↔ Integrable (fun y => f y * g y)) ∧
    (∫ y, g y ∂law f) = ∫ y, f y * g y := by
  have hm : Measurable (fun y => (f y).toNNReal) := hf.real_toNNReal
  unfold law
  constructor
  · rw [integrable_withDensity_iff_integrable_smul hm]
    simp only [NNReal.smul_def,Real.coe_toNNReal _ (hp _),smul_eq_mul]
  · rw [integral_withDensity_eq_integral_toReal_smul hm.coe_nnreal_ennreal
      (Eventually.of_forall fun _ => ENNReal.coe_lt_top)]
    simp only [ENNReal.coe_toReal,Real.coe_toNNReal _ (hp _),smul_eq_mul]

lemma law_mono {f g : ℝ → ℝ} (h : ∀ x, f x ≤ g x) : law f ≤ law g := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [law,law,withDensity_apply _ hs,withDensity_apply _ hs]
  exact lintegral_mono fun x => ENNReal.coe_le_coe.mpr (Real.toNNReal_mono (h x))

lemma payoff_meas : Measurable payoff := by unfold payoff;fun_prop
lemma payoff_pos (x : ℝ) : 0 ≤ payoff x := le_max_right _ _
lemma payoff_le (x : ℝ) : payoff x ≤ 1 :=
  max_le (sub_le_self _ (Real.exp_pos _).le) zero_le_one

instance : IsLocallyFiniteMeasure (law payoff) := by
  have h : law payoff ≤ volume := by
    have he : law (fun _ => 1) = volume := by simp [law]
    exact (law_mono (g := fun _ => 1) payoff_le).trans_eq he
  exact Measure.isLocallyFiniteMeasure_of_le h

lemma kernel_heat (k x t y : ℝ) : realKernel k x t y =
    Real.exp (-k*t) * heatGaussian t (y - (x+(1-k)*t)) := by
  unfold realKernel heatGaussian
  rw [Real.exp_sub,sub_add_eq_sub_sub]
  rw [neg_div, Real.exp_neg]
  simp only [div_eq_mul_inv]
  ring

lemma kernel_pos (k x : ℝ) {t : ℝ} (ht : 0 < t) (y : ℝ) : 0 < realKernel k x t y := by
  unfold realKernel; positivity

lemma kernel_integrable (k x : ℝ) {t : ℝ} (ht : 0 < t) :
    Integrable (realKernel k x t) := by
  have hi := integrable_exp_mul_heatGaussian ht 0 (x+(1-k)*t)
  simp only [zero_mul,Real.exp_zero,one_mul] at hi
  simpa only [funext (kernel_heat k x t)] using hi.const_mul (Real.exp (-k*t))

lemma put_heat {t : ℝ} (ht : 0 < t) (m : ℝ) :
    (∫ y, payoff y * heatGaussian t (y-m)) =
    normalCDF (m/√(2*t)) - Real.exp (-m+t)*normalCDF ((m-2*t)/√(2*t)) := by
  have he : (fun y => payoff y * heatGaussian t (y-m)) =
      (Ici 0).indicator (fun y => heatGaussian t (y-m) -
        Real.exp (-1*y)*heatGaussian t (y-m)) := by
    ext y
    unfold payoff
    by_cases hy : 0 ≤ y
    · rw [indicator_of_mem hy, max_eq_left (sub_nonneg.mpr
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hy))),sub_mul,one_mul,neg_one_mul]
    · rw [indicator_of_notMem (show y ∉ Ici 0 from hy),
        max_eq_right (sub_nonpos.mpr (Real.one_le_exp_iff.mpr (by linarith))),zero_mul]
  have hi := integrable_exp_mul_heatGaussian ht 0 m
  simp only [zero_mul,Real.exp_zero,one_mul] at hi
  rw [he,integral_indicator measurableSet_Ici,integral_sub hi.integrableOn
    (integrable_exp_mul_heatGaussian ht (-1) m).integrableOn,
    integral_heatGaussian_Ici ht,integral_exp_mul_heatGaussian_Ici ht]
  ring_nf

lemma european_integral (k x : ℝ) {t : ℝ} (ht : 0 < t) :
    Integrable (realKernel k x t) (law payoff) ∧
    (∫ y, realKernel k x t y ∂law payoff) = euro k x t := by
  obtain ⟨hi,he⟩ := law_integral (g := realKernel k x t) payoff_meas payoff_pos
  constructor
  · apply hi.mpr
    apply (kernel_integrable k x ht).mono' (by unfold payoff realKernel; fun_prop)
    filter_upwards with y
    rw [Real.norm_of_nonneg (mul_nonneg (payoff_pos _) (kernel_pos _ _ ht _).le)]
    exact mul_le_of_le_one_left (kernel_pos _ _ ht _).le (payoff_le _)
  · rw [he]
    simp_rw [kernel_heat,mul_left_comm (payoff _) (Real.exp (-k*t)),integral_const_mul,put_heat ht]
    rw [mul_sub,← mul_assoc,← Real.exp_add,euro,lower_eq ht,upperArg]
    ring_nf

lemma measure_split {ν : Measure ℝ} [SigmaFinite ν] (h : law payoff ≤ ν) :
    ∃ ρ : Measure ℝ, ν = ρ + law payoff := by
  let f := (law payoff).rnDeriv ν
  refine ⟨ν.withDensity (1-f),?_⟩
  have he : ν.withDensity f = law payoff :=
    Measure.withDensity_rnDeriv_eq _ _ (Measure.absolutelyContinuous_of_le h)
  calc
    ν = ν.withDensity ((1-f)+f) := by
      nth_rw 1 [← withDensity_one (μ := ν)]
      apply withDensity_congr_ae
      filter_upwards [Measure.rnDeriv_le_one_of_le h] with x hx
      exact (tsub_add_cancel_of_le hx).symm
    _ = _ := by rw [withDensity_add_right _ (Measure.measurable_rnDeriv _ _),he]

/-- Proposition 3 applied directly to the Brownian stopping supremum. -/
theorem finite_window {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M : Market Ω μ) (p : BS) (hq : p.dividend = 0)
    {L : ℝ} (hk : ratio p = Real.exp (-L)) (hsize : Real.exp (10^12) ≤ L)
    (ν : Measure ℝ) [SigmaFinite ν] (h : law payoff ≤ ν) :
    ¬ ∀ t, InWindow L t → Integrable (realKernel (ratio p) (L-10^8) t) ν ∧
      (∫ y, realKernel (ratio p) (L-10^8) t y ∂ν) = M.value p (L-10^8) t := by
  intro hrep
  obtain ⟨ρ,he⟩ := measure_split h
  have hp := ratio_pos p
  apply no_excess M p hq hk hsize
  refine ⟨ENNReal.ofReal (ratio p)⁻¹ • ρ,?_⟩
  intro t ht
  obtain ⟨hi,he'⟩ := hrep t ht
  rw [he,integrable_add_measure] at hi
  have hL : 10^12 ≤ L := by linarith [Real.add_one_le_exp (10^12)]
  have ht' : 0 < t := by linarith [(time_bounds hL ht).1]
  rw [he,integral_add_measure hi.1 hi.2,(european_integral _ _ ht').2] at he'
  refine ⟨hi.1.smul_measure ENNReal.ofReal_ne_top,?_⟩
  rw [integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,
    mul_inv_cancel_left₀ hp.ne']
  linarith

end PutVerification
