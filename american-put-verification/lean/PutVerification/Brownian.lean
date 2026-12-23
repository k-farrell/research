import PutVerification.Pricing
import AmericanPut.Dividends.PriceAnalyticity

/-! Model instantiation from the natural-filtration Brownian stopping supremum.
The external library is pinned in lake-manifest.json. -/
noncomputable section
open AmericanPut AmericanPut.Stochastic MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Real Topology
namespace PutVerification

structure Market (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) where
  W : ℝ≥0 → Ω → ℝ
  brownian : IsBrownianReal W μ
  joint : Measurable W.uncurry

namespace Market
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (M : Market Ω μ) (p : BS)

lemma meas (t : ℝ≥0) : StronglyMeasurable (M.W t) :=
  (M.joint.comp (measurable_const (a := t) |>.prodMk measurable_id)).stronglyMeasurable

def boundary := brownianExerciseBoundary p μ (Filtration.natural M.W M.meas) M.W
def value (x t : ℝ) := optimalStoppingPut p μ (Filtration.natural M.W M.meas)
  M.W (spot p x) (t/speed p).toNNReal / p.strike
def logBoundary := level p (M.boundary p)

variable [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
include M in
/-- A continuous version on this space. Only the one-time laws and
the optimal stopping values will be needed for the transfer. -/
lemma continuous_version : ∃ N : Market Ω μ, ∀ ω, Continuous (N.W · ω) := by
  classical
  obtain ⟨s,hs,hm,hn⟩ := exists_measurable_superset_of_null (ae_iff.mp M.brownian.cont)
  let X := fun (t : ℝ≥0) (ω : Ω) => if ω ∈ s then (0:ℝ) else M.W t ω
  have hc (ω : Ω) : Continuous (X · ω) := by
    by_cases h : ω ∈ s
    · simp only [X,ite_eq_left h]; exact continuous_const
    · simp only [X,ite_eq_right h]
      exact of_not_not (fun hh => h (hs hh))
  have hm' (t : ℝ≥0) : Measurable (X t) :=
    Measurable.ite hm measurable_const (M.meas t).measurable
  have he (t : ℝ≥0) : M.W t =ᵐ[μ] X t := by
    filter_upwards [show ∀ᵐ ω ∂μ, ω ∉ s by simpa [ae_iff] using hn] with ω hω
    exact (ite_eq_right hω).symm
  exact ⟨⟨X,⟨M.brownian.toIsPreBrownianReal.congr he,Eventually.of_forall hc⟩,
    measurable_uncurry_of_continuous_of_measurable hc hm'⟩,hc⟩

/-- Both natural filtrations give the same value, since they give
the same sequence of Bermudan prices and both sequences converge. -/
lemma same_stopping (N : Market Ω μ) {S : ℝ} (hs : 0 ≤ S) (T : ℝ≥0) :
    optimalStoppingPut p μ (Filtration.natural M.W M.meas) M.W S T =
    optimalStoppingPut p μ (Filtration.natural N.W N.meas) N.W S T := by
  rcases eq_or_lt_of_le (show 0 ≤ T from zero_le) with h|h
  · rw [← h,optimalStoppingPut_at_expiry p μ _ _ M.brownian,
      optimalStoppingPut_at_expiry p μ _ _ N.brownian]
  exact tendsto_nhds_unique
    (tendsto_bermudanPrice_optimalStoppingPut p μ M.W M.brownian M.meas M.joint hs h)
    (tendsto_bermudanPrice_optimalStoppingPut p μ N.W N.brownian N.meas N.joint hs h)

lemma same_boundary (N : Market Ω μ) : M.boundary p = N.boundary p := by
  funext t
  unfold boundary brownianExerciseBoundary optimalStoppingBoundary
  congr 1
  ext S
  simp only [mem_ofPred_eq]
  exact and_congr_right fun h => by rw [M.same_stopping p N h.1]

lemma premium (S : ℝ) (hs : 0 < S) (t : ℝ) (ht : 0 < t) :
    Dividends.premiumPut p (M.boundary p) S t =
      optimalStoppingPut p μ (Filtration.natural M.W M.meas) M.W S t.toNNReal := by
  have h := premiumPut_eq_optimalStoppingPut_natural p μ M.W M.brownian M.meas
    M.joint hs (Real.toNNReal_pos.mpr ht)
  rwa [Real.coe_toNNReal t ht.le] at h

lemma geometry : Dividends.IsExerciseBoundary p (M.boundary p) := by
  obtain ⟨N,hN⟩ := M.continuous_version
  rw [M.same_boundary p N]
  exact brownianExerciseBoundary_isExerciseBoundary_of_premium_representation
    p μ (Filtration.natural N.W N.meas) N.W N.joint N.brownian
    (Filtration.stronglyAdapted_natural N.meas) hN
    (martingale_brownianExponential_natural N.brownian.toIsPreBrownianReal N.meas
      (-Dividends.perpetualExponent p * p.volatility)) (N.premium p)

lemma log_mono : MonotoneOn (M.logBoundary p) (Ici 0) := by
  have h := M.geometry p
  have hs := speed_pos p
  have hp (t : ℝ) (ht : 0 ≤ t) : 0 < M.boundary p (t/speed p) :=
    (Dividends.perpetualBoundary_pos p).trans_le (h.lower (div_nonneg ht hs.le))
  intro s hs' t ht' hst
  exact sub_le_sub_left (Real.log_le_log (hp t ht') (h.antitone (div_nonneg hs' hs.le)
    (div_nonneg ht' hs.le) (div_le_div_of_nonneg_right hst hs.le))) _

lemma log_pos (t : ℝ) (ht : 0 < t) : 0 < M.logBoundary p t := by
  obtain ⟨h,h'⟩ := (M.geometry p).interior _ (div_pos ht (speed_pos p))
  exact sub_pos.mpr (Real.log_lt_log h h')

lemma cont_iff (x : ℝ) {t : ℝ} (ht : 0 < t) :
    x < M.logBoundary p t ↔ M.boundary p (t/speed p) < spot p x := by
  have hb := ((M.geometry p).interior _ (div_pos ht (speed_pos p))).1
  rw [← Real.log_lt_log_iff hb (spot_pos p x),spot,Real.log_mul p.strike_pos.ne'
    (Real.exp_pos _).ne',Real.log_exp,logBoundary,level]
  constructor <;> intro h <;> linarith

theorem model (hq : p.dividend = 0) :
    Model (ratio p) (M.value p) (euro (ratio p)) (M.logBoundary p) := by
  have hK := p.strike_pos
  have hs := speed_pos p
  have hk := ratio_pos p
  refine ⟨M.log_mono p,M.log_pos p,?_,?_,?_,fun L y t h _ => euro_parity h t y⟩
  · intro x t ht hb
    have h := le_of_not_gt (mt (M.cont_iff p x ht).mpr (not_lt.mpr hb))
    rw [value,optimalStoppingPut_eq_exercisePayoff p μ _ M.W M.joint M.brownian
      (spot_pos p x).le h,spot]
    field_simp
  · intro x t ht hb
    have h := payoff_lt_optimalStoppingPut_of_boundary_lt p μ (Filtration.natural M.W M.meas)
      M.W M.brownian (Real.toNNReal_pos.mpr (div_pos ht hs)) (spot_pos p x) ((M.cont_iff p x ht).mp hb)
    rw [value,payoff,lt_div_iff₀ hK,mul_comm,mul_max_of_nonneg _ _ hK.le,mul_zero,
      mul_sub,mul_one]
    exact h
  · intro x t ht
    refine ⟨moving_integrable hk (M.log_mono p) x,cost_integral hk ht (M.log_mono p) x ?_⟩
    rw [value,← M.premium p _ (spot_pos p x) _ (div_pos ht hs)]
    exact normalized_premium hq (M.geometry p) x ht

lemma time_analytic (x : ℝ) {t : ℝ} (ht : 0 < t) (hx : x < M.logBoundary p t) :
    AnalyticAt ℝ (M.value p x) t := by
  have hb := M.geometry p
  obtain ⟨hc,hm⟩ := premium_contact_and_monotone_of_stopping p μ (Filtration.natural M.W M.meas)
    M.W M.joint M.brownian (fun u hu => (hb.interior u hu).1) (M.premium p)
  have data := Dividends.BoundaryHeatData.of_monotone_premium p hb hc hm
  have hba := (Dividends.boundary_regular_of_uniformGapExtensions p hb data.extensions).1
  have hpt := Dividends.analyticOnNhd_premiumPut_continuation p hb hba (spot p x)
    (t/speed p) ⟨div_pos ht (speed_pos p),(M.cont_iff p x ht).mp hx⟩
  have ht' : AnalyticAt ℝ (fun u => u/speed p) t := analyticAt_id.div_const
  apply ((hpt.comp (f := fun u => u/speed p) ht').div_const (c := p.strike)).congr
  filter_upwards [Ioi_mem_nhds ht] with u hu
  exact congrArg (· / p.strike) (M.premium p _ (spot_pos p x) _ (div_pos hu (speed_pos p)))

end Market

lemma window_param {L t : ℝ} (hL : 0 < L) (ht : InWindow L t) :
    ∃ s : ℝ, |s| ≤ 8192 ∧ t = L+√(2*L)*s := by
  have hp : 0 < √(2*L) := by positivity
  refine ⟨(t-L)/√(2*L),?_,?_⟩
  · rw [abs_div,abs_of_pos hp,div_le_iff₀ hp];exact ht
  · rw [mul_div_cancel₀ _ hp.ne'];ring

/-- Proposition 3 in positive-excess form for the Brownian American put. -/
theorem no_excess {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (M : Market Ω μ) (p : BS) (hq : p.dividend = 0)
    {L : ℝ} (hk : ratio p = Real.exp (-L)) (hsize : Real.exp (10^12) ≤ L) :
    ¬ ∃ η : Measure ℝ, PricesPremium η (ratio p) (L-10^8) L
      (M.value p (L-10^8)) (euro (ratio p) (L-10^8)) := by
  obtain ⟨H,A,ε,hs⟩ := scale_exists hsize hk
  have m := M.model p hq
  apply no_premium normal_real hk hsize
  · intro t ht
    exact m.nonneg_cost _ (by linarith [(time_bounds hs.large ht).1,hs.large])
  · intro s hs'
    exact (m.estimate hs hs' rfl).2.2.2

end PutVerification
