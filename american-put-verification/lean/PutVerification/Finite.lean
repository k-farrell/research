import PutVerification.Payoffs

noncomputable section
open MeasureTheory Set Filter
open scoped Real ENNReal Topology
namespace PutVerification

/-- A single measure in normalized log-price coordinates. Nonintegrable
positive prices mean infinity. Equality requires a finite price. -/
structure Represents (k U : ℝ) (V : ℝ → ℝ → ℝ) (ν : Measure ℝ) : Prop where
  cover : ∀ x t, 0 < t → t ≤ U → Integrable (realKernel k x t) ν →
    payoff x ≤ ∫ y, realKernel k x t y ∂ν
  matchValue : ∀ x t, 0 < t → t ≤ U → payoff x < V x t →
    Integrable (realKernel k x t) ν ∧ (∫ y, realKernel k x t y ∂ν) = V x t

/-- f is the terminal payment divided by strike as a function of log inverse
spot. Strike and maturity normalization are specified by spot and speed. -/
structure RepresentsFunction (k U : ℝ) (V : ℝ → ℝ → ℝ) (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  expiry : ∀ x, payoff x ≤ f x
  finite : ∀ x t, 0 < t → t ≤ U → Integrable (fun y => f y * realKernel k x t y)
  cover : ∀ x t, 0 < t → t ≤ U → payoff x ≤ ∫ y, f y * realKernel k x t y
  matchValue : ∀ x t, 0 < t → t ≤ U → payoff x < V x t →
    (∫ y, f y * realKernel k x t y) = V x t

lemma RepresentsFunction.as_measure {k U : ℝ} {V : ℝ → ℝ → ℝ} {f : ℝ → ℝ}
    (h : RepresentsFunction k U V f) : Represents k U V (law f) := by
  have he (x t : ℝ) := law_integral (g := realKernel k x t) h.meas
    (fun y => (payoff_pos y).trans (h.expiry y))
  constructor
  · intro x t ht hu _
    rw [(he x t).2]; exact h.cover x t ht hu
  · intro x t ht hu hx
    exact ⟨(he x t).1.mpr (h.finite x t ht hu),(he x t).2.trans (h.matchValue x t ht hu hx)⟩

lemma kernel_local {ν : Measure ℝ} {k x t : ℝ} (ht : 0 < t)
    (hi : Integrable (realKernel k x t) ν) : IsLocallyFiniteMeasure ν := by
  constructor
  intro y
  have hc : Continuous (realKernel k x t) := by unfold realKernel; fun_prop
  have hp := kernel_pos k x ht y
  exact ⟨_,hc.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (half_lt_self hp)),
    hi.measure_gt_lt_top (half_pos hp)⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (M : Market Ω μ) (p : BS)

theorem long_horizon (hq : p.dividend = 0) {L U : ℝ}
    (hk : ratio p = Real.exp (-L)) (hsize : Real.exp (10^12) ≤ L) (hU : 2*L ≤ U)
    {ν : Measure ℝ} (he : law payoff ≤ ν) : ¬ Represents (ratio p) U (M.value p) ν := by
  intro h
  have hL := (Real.exp_pos _).trans_le hsize
  have m := M.model p hq
  have h0 := m.strict 0 L hL (m.nonneg L hL)
  have := kernel_local hL (h.matchValue 0 L hL (by linarith) h0).1
  obtain ⟨H,A,ε,hs⟩ := scale_exists hsize hk
  apply finite_window M p hq hk hsize ν he
  intro t ht
  obtain ⟨s,hs',ht'⟩ := window_param hL ht
  obtain ⟨h₁,h₂,h₃,_⟩ := m.estimate hs hs' ht'
  exact h.matchValue _ _ h₁ (h₂.le.trans hU) h₃

def exampleL : ℝ := Real.exp (10^12)

def exampleParameters : BS where
  strike := 1
  volatility := √2
  rate := Real.exp (-exampleL)
  dividend := 0
  strike_pos := one_pos
  volatility_pos := by positivity
  rate_pos := Real.exp_pos _
  dividend_nonneg := le_rfl

lemma example_speed : speed exampleParameters = 1 := by
  norm_num [speed,AmericanPut.Dividends.diffusionTimeScale,exampleParameters,Real.sq_sqrt]

lemma example_ratio : ratio exampleParameters = Real.exp (-exampleL) := by
  rw [ratio,example_speed,div_one]; rfl

/-- The explicit finite counterexample for measurable payoff functions. -/
theorem finite_counterexample_function :
    ¬ ∃ f, RepresentsFunction (ratio exampleParameters) (speed exampleParameters * (2*exampleL))
      (M.value exampleParameters) f := by
  rintro ⟨f,hf⟩
  exact long_horizon M exampleParameters rfl example_ratio le_rfl
    (by rw [example_speed,one_mul]) (law_mono hf.expiry) hf.as_measure

end PutVerification
