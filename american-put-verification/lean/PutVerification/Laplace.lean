module
public import Mathlib.Probability.Moments.MGFAnalytic
public import Mathlib.Analysis.Analytic.ChangeOrigin
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Tactic

/-! The positive Laplace transform argument of Section 4, for any nonnegative
statistic. Equality to a positive analytic function rules out a finite interior
abscissa. No prior integrability beyond the given interval is required. -/
@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Metric
open scoped ENNReal Topology

namespace PutVerification

lemma mgf_extend_step {ν : Measure ℝ} {X F : ℝ → ℝ} (hX : ∀ y, 0 ≤ X y)
    {a d : ℝ} (hd : 0 ≤ d)
    (hi : a ∈ interior (integrableExpSet X ν)) (he : F =ᶠ[𝓝 a] mgf X ν)
    {p : FormalMultilinearSeries ℝ ℝ ℝ} {r : ℝ≥0∞}
    (h : HasFPowerSeriesOnBall F p a r) (hr : ENNReal.ofReal d < r) :
    F (a+d) = mgf X ν (a+d) := by
  let G := fun (n : ℕ) (y : ℝ) => (X y^n * Real.exp (a * X y)) / n.factorial * d^n
  have hiG (n : ℕ) : Integrable (G n) ν :=
    ((integrable_pow_mul_exp_of_mem_interior_integrableExpSet hi n).div_const
      (n.factorial : ℝ)).mul_const _
  have hs : HasSum (fun n => ∫ y, G n y ∂ν) (F (a+d)) := by
    have ht := h.hasSum (y := d) (by
      rw [mem_eball,edist_dist,dist_zero_right,Real.norm_of_nonneg hd]; exact hr)
    rw [(h.hasFPowerSeriesAt.congr he).eq_formalMultilinearSeries (hasFPowerSeriesAt_mgf hi)] at ht
    apply ht.congr_fun
    intro n
    rw [FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul]
    unfold G
    rw [integral_mul_const,integral_div]
  have hs' : Summable fun n => ∫ y, ‖G n y‖ ∂ν := by
    apply hs.summable.congr
    intro n
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    exact (Real.norm_of_nonneg (by unfold G; have := hX y; positivity)).symm
  have hpoint (y : ℝ) : (∑' n, G n y) = Real.exp ((a+d) * X y) := by
    rw [add_mul,Real.exp_add,Real.exp_eq_exp_ℝ]
    apply HasSum.tsum_eq
    refine ((NormedSpace.expSeries_div_hasSum_exp (d * X y)).mul_left
      (NormedSpace.exp (a * X y))).congr_fun ?_
    intro n
    unfold G
    rw [Real.exp_eq_exp_ℝ,mul_pow]; ring
  have hfinal := hs.unique (hasSum_integral_of_summable_integral_norm hiG hs')
  simp_rw [hpoint] at hfinal
  exact hfinal

/-- The transform matches the analytic function on the entire negative ray.
The equality also enforces integrability since the right hand side is positive. -/
theorem positive_transform_continuation {ν : Measure ℝ} {X F : ℝ → ℝ}
    (hX : ∀ y, 0 ≤ X y) (hp : ∀ q < 0, 0 < F q) (ha : AnalyticOnNhd ℝ F (Iio 0))
    {q₀ : ℝ} (h₀ : q₀ < 0) (he : ∀ q < q₀, F q = mgf X ν q) :
    ∀ q < 0, F q = mgf X ν q ∧ q ∈ integrableExpSet X ν := by
  let S := {b : ℝ | b < 0 ∧ ∀ q < b, F q = mgf X ν q}
  have hS : S.Nonempty := ⟨q₀,h₀,he⟩
  have hb : ∀ x ∈ S, x ≤ 0 := fun _ hx => hx.1.le
  let c := sSup S
  have hcle : c ≤ 0 := csSup_le hS hb
  have heq (q : ℝ) (hq : q < c) : F q = mgf X ν q := by
    obtain ⟨b,hb',hlt⟩ := exists_lt_of_lt_csSup hS hq
    exact hb'.2 _ hlt
  have hi (q : ℝ) (hq : q < c) : q ∈ integrableExpSet X ν := by
    by_contra hq'
    have hh := heq q hq
    rw [mgf,integral_undef hq'] at hh
    exact (hp q (hq.trans_le hcle)).ne' hh
  suffices c = 0 by
    intro q hq
    have hqc : q < c := this.symm ▸ hq
    exact ⟨heq _ hqc,hi _ hqc⟩
  by_contra hc
  have hc' := lt_of_le_of_ne hcle hc
  obtain ⟨P,r,hP⟩ := ha c hc'
  obtain ⟨R,_,hR,hR'⟩ := ENNReal.lt_iff_exists_real_btwn.mp hP.r_pos
  have hR0 := ENNReal.ofReal_pos.mp hR
  let δ := min (R/4) (-c/2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ₁ : δ ≤ R/4 := min_le_left _ _
  have hδ₂ : δ ≤ -c/2 := min_le_right _ _
  have har : (↑‖-δ‖₊ : ℝ≥0∞) = ENNReal.ofReal δ := by
    change ‖-δ‖ₑ = _
    rw [← ofReal_norm, norm_neg,Real.norm_of_nonneg hδ.le]
  have hshift : (↑‖-δ‖₊ : ℝ≥0∞) < r := by
    rw [har]; exact lt_trans ((ENNReal.ofReal_lt_ofReal_iff hR0).mpr (by linarith)) hR'
  let a := c + -δ
  have ha' : a < c := by unfold a;linarith
  have hi' : a ∈ interior (integrableExpSet X ν) :=
    mem_interior_iff_mem_nhds.mpr (mem_of_superset (Iio_mem_nhds ha') fun q hq => hi q hq)
  have he' : F =ᶠ[𝓝 a] mgf X ν := (eventually_lt_nhds ha').mono fun q hq => heq _ hq
  have hcδ : c+δ ∈ S := by
    refine ⟨by linarith,?_⟩
    intro q hq
    by_cases hqc : q < c
    · exact heq q hqc
    have hqa : 0 ≤ q-a := by linarith
    have hd : ENNReal.ofReal (q-a) < r - ↑‖-δ‖₊ := by
      rw [har]
      apply lt_of_not_ge
      intro hh
      have hu := tsub_le_iff_right.mp hh
      rw [← ENNReal.ofReal_add hqa hδ.le] at hu
      exact (not_le.mpr (lt_trans ((ENNReal.ofReal_lt_ofReal_iff hR0).mpr
        (show q-a+δ < R by unfold a;linarith)) hR')) hu
    simpa only [add_sub_cancel] using
      mgf_extend_step hX hqa hi' he' (hP.changeOrigin hshift) hd
  have : c+δ ≤ c := le_csSup ⟨0,hb⟩ hcδ
  linarith

end PutVerification
