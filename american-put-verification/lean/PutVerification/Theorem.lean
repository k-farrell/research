import PutVerification.Moving

/-! Theorem 1 for all positive horizons in the normalized log-price coordinate. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Real Topology
namespace PutVerification

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (M : Market Ω μ) (p : BS)

lemma Market.log_continuous {t : ℝ} (ht : 0 < t) : ContinuousAt (M.logBoundary p) t := by
  have hu := div_pos ht (speed_pos p)
  have hb := (M.geometry p).continuous _ hu
  have hp := ((M.geometry p).interior _ hu).1
  exact continuousAt_const.sub ((hb.comp (f := fun s => s/speed p)
    (by fun_prop)).log hp.ne')

lemma Market.space_analytic (hq : p.dividend = 0) {t : ℝ} (ht : 0 < t) :
    AnalyticOnNhd ℝ (fun x => M.value p x t) (Iio (M.logBoundary p t)) := by
  intro x hx
  have m := M.model p hq
  have hk := ratio_pos p
  have ha := moving_analytic hk ht m.mono (M.log_continuous p ht) hx
  let k := ratio p
  have hb : AnalyticAt ℝ (fun y => 1 - Real.exp (-k*t) + euro k y t -
      k * ∫ u in Ioc 0 t, moving k (M.logBoundary p) y t u) x :=
    (analyticAt_const.add (analytic_euro k t x)).sub (analyticAt_const.mul ha)
  apply hb.congr
  filter_upwards with y
  dsimp only [k]
  rw [← (m.occ y t ht).2,cost,mul_div_cancel₀ _ hk.ne',sub_sub_cancel]

/-- Equality propagates first in time above the strike and then in space at
each maturity. The continuation condition is recovered from contact. -/
theorem agreement_all (hq : p.dividend = 0) {U : ℝ} (hU : 0 < U) {ν : Measure ℝ}
    (h : MatchesAboveStrike (ratio p) U (M.value p) ν) {x t : ℝ} (ht : 0 < t)
    (hx : payoff x < M.value p x t) :
    Integrable (realKernel (ratio p) x t) ν ∧ price ν (ratio p) x t = M.value p x t := by
  have hi := all_prices_finite M p hq hU h
  have hx' : x < M.logBoundary p t := by
    by_contra! he
    rw [(M.model p hq).contact x t ht he] at hx
    exact (not_lt_of_ge (le_max_left _ _)) hx
  have ha : AnalyticOnNhd ℝ (fun y => price ν (ratio p) y t) (Iio (M.logBoundary p t)) :=
    fun y _ => hi.space ht y
  refine ⟨hi x t ht,ha.eqOn_of_preconnected_of_eventuallyEq (M.space_analytic p hq ht)
    isPreconnected_Iio (show (-1:ℝ) ∈ Iio (M.logBoundary p t) from
      lt_trans (by norm_num : (-1:ℝ) < 0) (M.log_pos p t ht)) ?_ hx'⟩
  filter_upwards [Iio_mem_nhds (by norm_num : (-1:ℝ) < 0)] with y hy
  exact agreement_left M p hU h hi hy ht

lemma ratio_eq : ratio p = 2*p.rate / p.volatility^2 := by
  unfold ratio speed AmericanPut.Dividends.diffusionTimeScale
  ring

/-- The positive-measure assertion of Theorem 1. The horizon T is in the
original time units and the candidate is in normalized log coordinates. -/
theorem no_measure (hq : p.dividend = 0) {T : ℝ} (hT : 0 < T)
    (hsize : Real.exp (10^12) ≤ Real.log (1 / (2*p.rate / p.volatility^2))) :
    ¬ ∃ ν, Represents (ratio p) (speed p*T) (M.value p) ν := by
  rintro ⟨ν,h⟩
  rw [← ratio_eq p] at hsize
  let L := Real.log (1 / ratio p)
  have hk : ratio p = Real.exp (-L) := by
    rw [Real.exp_neg,Real.exp_log (one_div_pos.mpr (ratio_pos p)),one_div,inv_inv]
  have hU := mul_pos (speed_pos p) hT
  have hm := matches_of_representation M p hq h
  have hi := all_prices_finite M p hq hU hm
  have := kernel_local hU (hi 0 _ hU)
  have he := expiry_dominance M p hq hU h
  apply finite_window M p hq hk hsize ν he
  obtain ⟨H,A,ε,hs⟩ := scale_exists hsize hk
  intro t ht
  obtain ⟨s,hs',ht'⟩ := window_param ((Real.exp_pos _).trans_le hsize) ht
  obtain ⟨htp,_,hstrict,_⟩ := (M.model p hq).estimate hs hs' ht'
  exact agreement_all M p hq hU hm htp hstrict

theorem no_function (hq : p.dividend = 0) {T : ℝ} (hT : 0 < T)
    (hsize : Real.exp (10^12) ≤ Real.log (1 / (2*p.rate / p.volatility^2))) :
    ¬ ∃ f, RepresentsFunction (ratio p) (speed p*T) (M.value p) f := by
  rintro ⟨f,h⟩
  exact no_measure M p hq hT hsize ⟨_,h.as_measure⟩

end PutVerification
