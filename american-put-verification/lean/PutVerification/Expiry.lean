import PutVerification.ExpiryKernel

/-! Recovery of expiry domination from positive-time coverage. Integrate over
compact K and bound the off-neighborhood mass by O(√t) times one finite price.
This avoids pointwise assumptions on the payoff measure. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Real Topology ENNReal

namespace PutVerification

lemma coverage_limit {ν : Measure ℝ} {k T : ℝ} (hk : 0 < k) (hT : 0 < T)
    (hi : Integrable (realKernel k 0 T) ν)
    (hcov : ∀ x t, 0 < t → t ≤ T → Integrable (realKernel k x t) ν →
      payoff x ≤ ∫ y, realKernel k x t y ∂ν) : law payoff ≤ ν := by
  have := kernel_local hT hi
  apply Measure.le_iff.mpr
  intro s hs
  rw [hs.measure_eq_iSup_isCompact (law payoff)]
  refine iSup_le fun K => iSup_le fun hKs => iSup_le fun hK => ?_
  refine le_trans ?_ (measure_mono hKs : ν K ≤ ν s)
  rw [K.measure_eq_iInf_isOpen ν]
  refine le_iInf fun U => le_iInf fun hKU => le_iInf fun hU => ?_
  by_cases hu : ν U = ⊤
  · rw [hu];exact le_top
  have hpay : IntegrableOn payoff K :=
    (show Continuous payoff by unfold payoff;fun_prop).continuousOn.integrableOn_compact hK
  rw [law,withDensity_apply _ hK.measurableSet]
  change (∫⁻ x in K, ENNReal.ofReal (payoff x)) ≤ ν U
  rw [← ofReal_integral_eq_lintegral_ofReal hpay (Eventually.of_forall payoff_pos),
    ENNReal.ofReal_le_iff_le_toReal hu]
  obtain ⟨C,_,hC⟩ := adjoint_estimate k hk hT hK hU hKU
  have hlim : Tendsto (fun t : ℝ => (ν U).toReal +
      C * √t * ∫ y, realKernel k 0 T y ∂ν) (𝓝[>] 0) (𝓝 (ν U).toReal) := by
    have hf : Continuous (fun t : ℝ => (ν U).toReal +
        C * √t * ∫ y, realKernel k 0 T y ∂ν) := by fun_prop
    simpa using hf.continuousWithinAt (s := Ioi 0) (x := (0:ℝ)) |>.tendsto
  apply ge_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0 < T/4 by linarith))] with t ht ht'
  have ht0 : 0 < t := ht
  have htT : 4*t ≤ T := by linarith [show t < T/4 from ht']
  let F := fun y x => realKernel k x t y
  let G := fun y => U.indicator (fun _ => (1:ℝ)) y + C * √t * realKernel k 0 T y
  have hm : StronglyMeasurable (Function.uncurry F) := by
    apply Measurable.stronglyMeasurable
    unfold Function.uncurry F realKernel; fun_prop
  have hU' : Integrable (U.indicator (fun _ => (1:ℝ))) ν :=
    (integrable_indicator_iff hU.measurableSet).mpr (integrableOn_const hu)
  have hG : Integrable G ν := hU'.add (hi.const_mul _)
  have hprod : Integrable (Function.uncurry F) (ν.prod (volume.restrict K)) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall fun y => (adjoint_mass k y ht0).1.integrableOn,?_⟩
    have hpos (y x : ℝ) : ‖F y x‖ = F y x := Real.norm_of_nonneg (kernel_pos k x ht0 y).le
    simp_rw [Function.uncurry,hpos]
    refine hG.mono' hm.integral_prod_right'.aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (integral_nonneg fun x => (kernel_pos k x ht0 y).le)]
    exact hC t ht0 htT y
  have hle := integral_mono_ae hpay hprod.integral_prod_right
    (hprod.prod_left_ae.mono fun x hx => hcov x t ht0 (by linarith) hx)
  change (∫ x in K, payoff x) ≤ ∫ x in K, ∫ y, F y x ∂ν at hle
  rw [← integral_integral_swap hprod] at hle
  refine hle.trans ((integral_mono hprod.integral_prod_left hG (hC t ht0 htT)).trans_eq ?_)
  unfold G
  rw [integral_add hU' (hi.const_mul _),integral_indicator hU.measurableSet,
    setIntegral_const,smul_eq_mul,mul_one,integral_const_mul]
  rfl

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (M : Market Ω μ) (p : BS)

theorem expiry_dominance (hq : p.dividend = 0) {U : ℝ} (hU : 0 < U)
    {ν : Measure ℝ} (h : Represents (ratio p) U (M.value p) ν) : law payoff ≤ ν := by
  have m := M.model p hq
  have h0 := m.strict 0 U hU (m.nonneg U hU)
  exact coverage_limit (ratio_pos p) hU (h.matchValue 0 U hU le_rfl h0).1 h.cover

theorem finite_counterexample_measure :
    ¬ ∃ ν, Represents (ratio exampleParameters) (speed exampleParameters * (2*exampleL))
      (M.value exampleParameters) ν := by
  rintro ⟨ν,h⟩
  have hL : 0 < exampleL := Real.exp_pos _
  have hs := speed_pos exampleParameters
  exact long_horizon M exampleParameters rfl example_ratio le_rfl
    (by rw [example_speed,one_mul]) (expiry_dominance M exampleParameters rfl (by positivity) h) h

end PutVerification
