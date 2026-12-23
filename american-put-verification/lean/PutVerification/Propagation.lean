import PutVerification.Transform

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Real Topology
namespace PutVerification

lemma shifted_integrable {k t : ℝ} {ν : Measure ℝ} (ht : 0 < t)
    (hi : Integrable (realKernel k 0 (2*t)) ν) (x : ℝ) : Integrable (realKernel k x t) ν := by
  let D := x^2/(4*t) - (1-k)*x/2 + gamma k*t
  let C := Real.exp D * √(4*π*(2*t)) / √(4*π*t)
  apply (hi.const_mul C).mono' (by unfold realKernel;fun_prop)
  filter_upwards with y
  rw [Real.norm_of_nonneg (kernel_pos _ _ ht _).le, realKernel,realKernel,
    expand_exponent k x y ht,expand_exponent k 0 y (by positivity)]
  dsimp only [C]
  rw [div_mul_div_comm, mul_right_comm (Real.exp D),
    mul_div_mul_right _ _ (by positivity), ← Real.exp_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Real.exp_le_exp.mpr
  unfold D
  field_simp
  nlinarith [sq_nonneg (y-2*x)]

def FinitePrices (ν : Measure ℝ) (k : ℝ) := ∀ x t, 0 < t → Integrable (realKernel k x t) ν

lemma FinitePrices.time {ν : Measure ℝ} {k : ℝ} (h : FinitePrices ν k) (x : ℝ) :
    AnalyticOnNhd ℝ (price ν k x) (Ioi 0) := by
  have hs : Iio 0 ⊆ integrableExpSet (sqDist x) (tilt ν (weight k x)) := by
    intro q hq
    have hp := rate_pos hq
    simpa only [rate_invol q (show q < 0 from hq).ne] using
      (time_transform ν k x hp).1.mp (h x _ hp)
  intro t ht
  have h₁ := analyticAt_mgf (interior_maximal hs isOpen_Iio (rate_neg ht))
  apply ((pref_analytic k ht).mul (h₁.comp (f := rateArg) (arg_analytic (ne_of_gt ht)))).congr
  filter_upwards [Ioi_mem_nhds (show 0 < t from ht)] with u hu
  exact (time_transform ν k x hu).2.symm

lemma FinitePrices.space {ν : Measure ℝ} {k : ℝ} (h : FinitePrices ν k) {t : ℝ} (ht : 0 < t)
    (x : ℝ) : AnalyticAt ℝ (fun y => price ν k y t) x := by
  have hs : univ ⊆ integrableExpSet id (tilt ν (realKernel k 0 t)) := by
    intro q _
    simpa only [mul_div_cancel_right₀ q (show 2*t ≠ 0 by positivity)] using
      (space_transform ν k (q*(2*t)) ht).1.mp (h _ t ht)
  have hm := analyticAt_mgf (interior_maximal hs isOpen_univ (mem_univ (x/(2*t))))
  have ha : AnalyticAt ℝ (fun y => -y^2/(4*t) - (1-k)*y/2) x :=
    ((analyticAt_id.pow 2).neg.div_const).sub ((analyticAt_const.mul analyticAt_id).div_const)
  have hp : AnalyticAt ℝ (spacePref k t) x :=
    analyticAt_rexp.comp (f := fun y => -y^2/(4*t) - (1-k)*y/2) ha
  apply (hp.mul (hm.comp (f := fun y => y/(2*t)) analyticAt_id.div_const)).congr
  exact Eventually.of_forall fun y => (space_transform ν k y ht).2.symm

/-- The hypothesis of Section 4. It requires equality only on an open
time interval and at stock prices at least equal to the strike. -/
def MatchesAboveStrike (k U : ℝ) (V : ℝ → ℝ → ℝ) (ν : Measure ℝ) : Prop :=
  ∀ x, x ≤ 0 → ∀ t, 0 < t → t < U →
    Integrable (realKernel k x t) ν ∧ price ν k x t = V x t

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (M : Market Ω μ) (p : BS) {U : ℝ} {ν : Measure ℝ}

lemma matches_of_representation (hq : p.dividend = 0)
    (h : Represents (ratio p) U (M.value p) ν) :
    MatchesAboveStrike (ratio p) U (M.value p) ν := by
  intro x hx t ht hu
  exact h.matchValue x t ht hu.le
    ((M.model p hq).strict x t ht (hx.trans_lt (M.log_pos p t ht)))

theorem all_prices_finite (hq : p.dividend = 0) (hU : 0 < U)
    (h : MatchesAboveStrike (ratio p) U (M.value p) ν) : FinitePrices ν (ratio p) := by
  let k := ratio p
  let F := fun q => M.value p 0 (rateArg q) / pref k (rateArg q)
  have m := M.model p hq
  have hs (t : ℝ) (ht : 0 < t) := m.strict 0 t ht (M.log_pos p t ht)
  have hp (q : ℝ) (hq' : q < 0) : 0 < F q :=
    div_pos ((payoff_pos 0).trans_lt (hs _ (rate_pos hq'))) (pref_pos k (rate_pos hq'))
  have ha : AnalyticOnNhd ℝ F (Iio 0) := by
    intro q hq'
    have ht := rate_pos hq'
    exact ((M.time_analytic p 0 ht (M.log_pos p _ ht)).div
      (pref_analytic k ht) (pref_pos k ht).ne').comp (f := rateArg)
        (arg_analytic (show q < 0 from hq').ne)
  have he (q : ℝ) (hq' : q < rateArg U) :
      F q = mgf (sqDist 0) (tilt ν (weight k 0)) q := by
    have hneg := hq'.trans (rate_neg hU)
    have ht := rate_pos hneg
    have hu : rateArg q < U := by
      unfold rateArg at *
      rw [div_lt_iff_of_neg (by linarith : 4*q < 0)]
      linarith [(lt_div_iff₀ (by positivity : 0 < 4*U)).mp hq']
    have hm : price ν k 0 (rateArg q) = M.value p 0 (rateArg q) :=
      (h 0 le_rfl _ ht hu).2
    rw [(time_transform ν k 0 ht).2,rate_invol _ hneg.ne] at hm
    dsimp only [F]
    rw [← hm,mul_div_cancel_left₀ _ (pref_pos k ht).ne']
  have hall := positive_transform_continuation (X := sqDist 0)
    (fun y => sq_nonneg _) hp ha (rate_neg hU) he
  intro x t ht
  exact shifted_integrable ht ((time_transform ν k 0 (by positivity : 0 < 2*t)).1.mpr
    (hall _ (rate_neg (by positivity))).2) x

lemma agreement_left (hU : 0 < U)
    (h : MatchesAboveStrike (ratio p) U (M.value p) ν) (hi : FinitePrices ν (ratio p))
    {x t : ℝ} (hx : x < 0) (ht : 0 < t) : price ν (ratio p) x t = M.value p x t := by
  have hs (s : ℝ) (hs : 0 < s) := hx.trans (M.log_pos p s hs)
  have ha : AnalyticOnNhd ℝ (M.value p x) (Ioi 0) :=
    fun s hs' => M.time_analytic p x hs' (hs s hs')
  refine (hi.time x).eqOn_of_preconnected_of_eventuallyEq ha isPreconnected_Ioi
    (show U/2 ∈ Ioi (0:ℝ) from half_pos hU) ?_ ht
  filter_upwards [Ioo_mem_nhds (half_pos hU) (half_lt_self hU)] with s hu
  exact (h x hx.le s hu.1 hu.2).2

end PutVerification
