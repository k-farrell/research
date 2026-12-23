import PutVerification.Normal

/-! Expected discounted occupation below a fixed log level. The full integral
is sandwiched using its spatial resolvent. The tail estimate is uniform in d. -/
noncomputable section
open Metric Set Filter ProbabilityTheory MeasureTheory AmericanPut
open scoped Real Topology

namespace PutVerification

def flat (k d u : ℝ) := Real.exp (-k*u) * normalCDF ((d-(1-k)*u)/√(2*u))
def resolvent (k x : ℝ) := Real.exp (-((1+k)/2 * |x|) - (1-k)*x/2) / (1+k)

lemma splitIoi {a b : ℝ} (hab : a ≤ b) : Ioi a = Ioc a b ∪ Ioi b := by
  ext x
  simp only [mem_Ioi,mem_union,mem_Ioc]
  grind

lemma splitIntegral {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (ha : IntegrableOn f (Ioc a b)) (hb : IntegrableOn f (Ioi b)) :
    (∫ x in Ioi a, f x) = (∫ x in Ioc a b, f x) + ∫ x in Ioi b, f x := by
  rw [splitIoi hab]
  exact setIntegral_union (disjoint_left.mpr fun _ hx hy => (not_lt.mpr hx.2) hy)
    measurableSet_Ioi ha hb

lemma resolvent_bounds {k d : ℝ} (hk : 0 < k) (hd : 0 ≤ d) :
    IntegrableOn (resolvent k) (Ioi (-d)) ∧
    1+d - k*(1+d)^2 ≤ (∫ x in Ioi (-d), resolvent k x) ∧
    (∫ x in Ioi (-d), resolvent k x) ≤ 1+d := by
  have hkp : 0 < 1+k := by linarith
  have hleft : IntegrableOn (resolvent k) (Ioc (-d) 0) :=
    (show Continuous (resolvent k) by unfold resolvent; fun_prop).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have he : EqOn (resolvent k) (fun x => Real.exp (-1*x)/(1+k)) (Ioi 0) := by
    intro x hx
    unfold resolvent
    rw [abs_of_pos (show 0 < x from hx)]
    congr 2; ring
  have hr : IntegrableOn (resolvent k) (Ioi 0) :=
    (integrableOn_congr_fun he measurableSet_Ioi).mpr
      ((integrableOn_exp_mul_Ioi (by norm_num : (-1:ℝ) < 0) 0).div_const _)
  have hr' : (∫ x in Ioi 0, resolvent k x) = 1/(1+k) := by
    rw [setIntegral_congr_fun measurableSet_Ioi he,integral_div,
      integral_exp_mul_Ioi (by norm_num : (-1:ℝ) < 0)]
    simp
  have hlo : -d ≤ 0 := by linarith
  refine ⟨by rw [splitIoi hlo,integrableOn_union]; exact ⟨hleft,hr⟩,?_⟩
  rw [splitIntegral hlo hleft hr,hr']
  have hl := setIntegral_mono_on (f := fun _ => (1-k*d)/(1+k))
    (integrableOn_const measure_Ioc_lt_top.ne) hleft measurableSet_Ioc (by
      intro x hx
      unfold resolvent
      rw [abs_of_nonpos hx.2]
      apply div_le_div_of_nonneg_right _ hkp.le
      refine le_trans ?_ (Real.add_one_le_exp _)
      nlinarith [hx.1])
  have hu := setIntegral_mono_on (g := fun _ => (1:ℝ))
    hleft (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc (by
      intro x hx
      unfold resolvent
      rw [abs_of_nonpos hx.2,div_le_iff₀ hkp]
      exact le_trans (Real.exp_le_one_iff.mpr (by nlinarith [hx.2])) (by linarith))
  rw [setIntegral_const, Real.volume_real_Ioc_of_le hlo, smul_eq_mul] at hl hu
  constructor
  · refine le_trans ?_ (add_le_add_left hl _)
    field_simp
    nlinarith [sq_nonneg (k*(1+d)),mul_nonneg hk.le hd]
  · linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) (show 1 ≤ 1+k by linarith)]

lemma flat_resolvent {k d : ℝ} (hk : 0 < k) (hd : 0 ≤ d) :
    IntegrableOn (flat k d) (Ioi 0) ∧
    (∫ u in Ioi 0, flat k d u) = ∫ x in Ioi (-d), resolvent k x := by
  let F := fun x u => Real.exp (-(gamma k)*u) * heatGaussian u x * Real.exp (-(1-k)*x/2)
  have hg : 0 < gamma k := by unfold gamma; positivity
  have hs : √(gamma k) = (1+k)/2 := by
    rw [show gamma k = ((1+k)/2)^2 by unfold gamma; ring,Real.sqrt_sq (by positivity)]
  have hF (x : ℝ) : (∫ u in Ioi 0, F x u) = resolvent k x := by
    unfold F resolvent
    rw [integral_mul_const,integral_laplace_heatGaussian hg,hs,div_mul_eq_mul_div,
      ← Real.exp_add]
    congr 2 <;> ring
  have hm : Measurable (Function.uncurry F) := by
    unfold Function.uncurry F heatGaussian
    fun_prop
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict (Ioi (-d))).prod (volume.restrict (Ioi 0))) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).2
    refine ⟨Eventually.of_forall fun x =>
      (integrableOn_laplace_heatGaussian hg x).mul_const (Real.exp (-(1-k)*x/2)),?_⟩
    have hp (x u : ℝ) : 0 ≤ F x u :=
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (heatGaussian_nonneg _ _)) (Real.exp_pos _).le
    simp_rw [Function.uncurry,Real.norm_of_nonneg (hp _ _),hF]
    exact (resolvent_bounds hk hd).1
  have he : (fun u => ∫ x in Ioi (-d), F x u) =ᵐ[volume.restrict (Ioi 0)] flat k d := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : 0 < u := hu
    have e (x : ℝ) : F x u = Real.exp (-k*u) * heatGaussian u (x - (-(1-k)*u)) := by
      unfold F heatGaussian gamma
      rw [mul_left_comm (Real.exp (-((1+k)^2/4)*u)),mul_assoc,
        mul_left_comm (Real.exp (-k*u)),← Real.exp_add,← Real.exp_add,← Real.exp_add]
      congr 2
      field_simp
      ring
    simp_rw [e,integral_const_mul,← integral_Ici_eq_integral_Ioi,integral_heatGaussian_Ici hu']
    unfold flat
    rw [show -(1-k)*u - -d = d-(1-k)*u by ring]
  refine ⟨hi.integral_prod_right.congr he,?_⟩
  rw [← integral_congr_ae he,← integral_integral_swap hi]
  simp_rw [hF]

lemma flat_pos (k d u : ℝ) : 0 ≤ flat k d u :=
  mul_nonneg (Real.exp_pos _).le (cdf_pos _).le

lemma flat_mono {d e : ℝ} (h : d ≤ e) (k u : ℝ) : flat k d u ≤ flat k e u :=
  mul_le_mul_of_nonneg_left (cdf_mono (div_le_div_of_nonneg_right
    (sub_le_sub_right h _) (Real.sqrt_nonneg _))) (Real.exp_pos _).le

lemma flat_tail {d k u : ℝ} (hd : d ≤ 100000001) (hk : 0 < k) (hk' : k ≤ 1/4)
    (hu : 10^10 ≤ u) : flat k d u ≤ Real.exp (-(1/16)*u) := by
  have hu' : 0 < u := by linarith
  have hsq := Real.sq_sqrt (show 0 ≤ 2*u by positivity)
  have hden : 0 < √(2*u) := by positivity
  let x := (d-(1-k)*u)/√(2*u)
  have hl : d-(1-k)*u ≤ -u/2 := by nlinarith
  have hx : x ≤ -1 := by unfold x; rw [div_le_iff₀ hden]; nlinarith
  have hx2 : u/8 ≤ x^2 := by
    unfold x
    rw [div_pow,hsq,le_div_iff₀ (by positivity : 0 < 2*u)]
    nlinarith [sq_nonneg (d-(1-k)*u+u/2),mul_le_mul_of_nonneg_right hl hu'.le]
  have he : Real.exp (-k*u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  refine (mul_le_of_le_one_left (cdf_pos x).le he).trans ((mills (by linarith : x < 0)).trans ?_)
  exact (div_le_self (Real.exp_pos _).le (by linarith : 1 ≤ -x)).trans
    (Real.exp_le_exp.mpr (by linarith))

end PutVerification
