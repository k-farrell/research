import PutVerification.Stopping
import AmericanPut.Stochastic.MainTheorem

noncomputable section
open AmericanPut AmericanPut.Stochastic MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Real Topology
namespace PutVerification
abbrev BS := Dividends.Parameters
abbrev speed := Dividends.diffusionTimeScale
def ratio (p : BS) := p.rate / speed p
def spot (p : BS) (x : ℝ) := p.strike * Real.exp (-x)
def level (p : BS) (B : ℝ → ℝ) (t : ℝ) :=
  Real.log p.strike - Real.log (B (t / speed p))
def euro (k x t : ℝ) :=
  Real.exp (-k*t)*normalCDF (-lowerArg k t x) - Real.exp (-x)*normalCDF (-upperArg k t x)

lemma speed_pos (p : BS) : 0 < speed p := Dividends.diffusionTimeScale_pos p
lemma ratio_pos (p : BS) : 0 < ratio p := div_pos p.rate_pos (speed_pos p)
lemma spot_pos (p : BS) (x : ℝ) : 0 < spot p x := mul_pos p.strike_pos (Real.exp_pos _)

lemma lower_eq {t : ℝ} (ht : 0 < t) (k x : ℝ) :
    lowerArg k t x = ((k-1)*t-x)/√(2*t) := by
  unfold lowerArg upperArg
  rw [div_sub' (by positivity : √(2*t) ≠ 0),← sq,Real.sq_sqrt (by positivity)]
  congr 1; ring

lemma euro_parity {L k : ℝ} (hk : k = Real.exp (-L)) (t y : ℝ) :
    k*callCost k L t y = 1 - Real.exp (-k*t) + euro k (L+y) t - (1 - Real.exp (-(L+y))) := by
  have he : k * Real.exp (-y) = Real.exp (-(L+y)) := by
    rw [hk,← Real.exp_add]; congr 1;ring
  have he' : Real.exp (-(L+y))*Real.exp (L+y-k*t) = Real.exp (-k*t) := by
    rw [← Real.exp_add];congr 1;ring
  unfold callCost euro
  rw [← mul_assoc,he,mul_sub,← mul_assoc,he']
  linear_combination Real.exp (-(L+y)) * cdf_symm (upperArg k t (L+y)) -
    Real.exp (-k*t) * cdf_symm (lowerArg k t (L+y))

lemma d2_norm {p : BS} (hq : p.dividend = 0) {u D : ℝ} (hu : 0 < u) (hD : 0 < D) (x : ℝ) :
    Dividends.d₂ p (spot p x) D (u/speed p) =
      (Real.log p.strike - Real.log D - x - (1-ratio p)*u)/√(2*u) := by
  have hs := speed_pos p
  have hσ := p.volatility_pos
  have hroot : p.volatility * √(u/speed p) = √(2*u) := by
    rw [← Real.sqrt_sq hσ.le, ← Real.sqrt_mul (sq_nonneg _)]
    congr 1
    unfold speed Dividends.diffusionTimeScale
    field_simp
  rw [Dividends.d₂,hroot,Real.log_div (spot_pos p x).ne' hD.ne',spot,
    Real.log_mul p.strike_pos.ne' (Real.exp_pos _).ne',Real.log_exp,Dividends.drift,hq]
  unfold ratio speed
  congr 1
  field_simp
  ring

lemma european_eq {p : BS} (hq : p.dividend = 0) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Dividends.europeanPut p (spot p x) (t/speed p) = p.strike * euro (ratio p) x t := by
  have hd : Dividends.d₂ p (spot p x) p.strike (t/speed p) = lowerArg (ratio p) t x := by
    rw [d2_norm hq ht p.strike_pos,lower_eq ht]; ring
  have hσ := p.volatility_pos
  have hroot : p.volatility * √(t/speed p) = √(2*t) := by
    rw [← Real.sqrt_sq hσ.le,← Real.sqrt_mul (sq_nonneg _)]
    congr 1; unfold speed Dividends.diffusionTimeScale; field_simp
  rw [Dividends.europeanPut,Dividends.d₁,hd,hroot,lowerArg,sub_add_cancel,hq,
    neg_zero,zero_mul,Real.exp_zero,one_mul,
    show -p.rate*(t/speed p) = -ratio p*t by unfold ratio; ring]
  unfold spot euro lowerArg;ring

lemma moving_integrable {k t : ℝ} {b : ℝ → ℝ} (hk : 0 < k)
    (hb : MonotoneOn b (Ici 0)) (x : ℝ) :
    IntegrableOn (moving k b x t) (Ioc 0 t) := by
  let c := fun u => b (max u 0)
  have hc : Monotone c :=
    fun u v h => hb (mem_Ici.mpr (le_max_right u 0)) (mem_Ici.mpr (le_max_right v 0)) (max_le_max h le_rfl)
  have he : EqOn (moving k b x t) (moving k c x t) (Ioc 0 t) := by
    intro u hu
    simp [moving,c,max_eq_left (sub_nonneg.mpr hu.2)]
  rw [integrableOn_congr_fun he measurableSet_Ioc]
  have hm := hc.measurable
  have hn := cdf_mono.measurable
  apply (integrableOn_const (C := (1:ℝ)) measure_Ioc_lt_top.ne).mono'
  · exact (show Measurable (moving k c x t) by unfold moving flat; fun_prop).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [moving,Real.norm_of_nonneg (flat_pos _ _ _)]
    exact (mul_le_of_le_one_left (cdf_pos _).le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) hu.1.le))).trans (normal_real.le_one _)

lemma normalized_premium {p : BS} (hq : p.dividend = 0) {B : ℝ → ℝ}
    (hB : Dividends.IsExerciseBoundary p B) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    Dividends.premiumPut p B (spot p x) (t/speed p) / p.strike =
      euro (ratio p) x t + ratio p * ∫ u in Ioc 0 t,
        (Real.exp (-ratio p*u) - moving (ratio p) (level p B) x t u) := by
  let f := fun v => Dividends.exercisePremiumDensity p (spot p x) (B (t/speed p-v)) v
  have hs := speed_pos p
  have hK := p.strike_pos
  have hi : (∫ u in (0:ℝ)..t, f (u/speed p)) =
      p.rate*p.strike * ∫ u in Ioc 0 t,
        (Real.exp (-ratio p*u) - moving (ratio p) (level p B) x t u) := by
    rw [← intervalIntegral.integral_of_le ht.le, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_Ioo_of_le ht.le
    intro u hu
    have hD := (hB.interior _ (div_pos (sub_pos.mpr hu.2) hs)).1
    dsimp [f]
    rw [← sub_div,Dividends.exercisePremiumDensity,d2_norm hq hu.1 hD,hq,
      zero_mul,zero_mul,sub_zero,show -p.rate*(u/speed p) = -ratio p*u by unfold ratio;ring]
    unfold moving flat level
    generalize (Real.log p.strike - _ - x - _)/√(2*u) = z
    linear_combination p.rate * p.strike * Real.exp (-ratio p*u) * cdf_symm z
  rw [intervalIntegral.integral_comp_div f hs.ne',zero_div,smul_eq_mul] at hi
  rw [Dividends.premiumPut,ite_eq_left (div_pos ht hs),european_eq hq ht]
  rw [div_eq_iff hK.ne']
  apply (mul_left_cancel₀ hs.ne')
  rw [mul_add,hi,add_mul,mul_add,mul_assoc (ratio p),← mul_assoc (speed p) (ratio p),
    show speed p * ratio p = p.rate by unfold ratio; exact mul_div_cancel₀ _ hs.ne']
  ring

lemma cost_integral {k t : ℝ} {V P : ℝ → ℝ} {b : ℝ → ℝ}
    (hk : 0 < k) (ht : 0 < t) (hb : MonotoneOn b (Ici 0)) (x : ℝ)
    (h : V t = P t + k * ∫ u in Ioc 0 t, (Real.exp (-k*u) - moving k b x t u)) :
    cost k V P t = ∫ u in Ioc 0 t, moving k b x t u := by
  have hi : IntegrableOn (fun u => Real.exp (-k*u)) (Ioc 0 t) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hk) 0).mono_set Ioc_subset_Ioi_self
  rw [integral_sub hi (moving_integrable hk hb x),← intervalIntegral.integral_of_le ht.le,
    intervalIntegral.integral_comp_mul_left Real.exp (neg_ne_zero.mpr hk.ne'),
    integral_exp,mul_zero,Real.exp_zero,smul_eq_mul] at h
  rw [cost,h];field_simp;ring

end PutVerification
