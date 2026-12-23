import PutVerification.Strip

noncomputable section
open MeasureTheory Filter Set Metric AmericanPut
open scoped Real Topology
namespace PutVerification

def arg (a u : ℝ) (z : ℂ) := ((a : ℂ) - z) * ↑((√(2*u))⁻¹ : ℝ)

lemma arg_bound {A : ℝ → ℝ} (ha : ContinuousAt A 0) (hp : 0 < A 0) :
    ∃ R C : ℝ, 0 < R ∧ 0 ≤ C ∧ ∀ z : ℂ, ‖z‖ < R → ∀ u : ℝ, 0 < u →
      ‖gaussian (arg (A u) u z)‖ ≤ C := by
  let R := A 0 / 8
  have hr : 0 < R := by unfold R; positivity
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp
    (ha.eventually (eventually_gt_nhds (show 5*R < A 0 by unfold R;linarith)))
  let D := R / √(2*δ)
  refine ⟨R,max 2 (1+Real.exp (D^2/2)*D),hr,le_trans (by norm_num) (le_max_left _ _),?_⟩
  intro z hz u hu
  have hn := (Complex.abs_im_le_norm z).trans hz.le
  have hv : 0 < √(2*u) := by positivity
  have hi : |(arg (A u) u z).im| = |z.im| / √(2*u) := by
    simp only [arg, Complex.mul_im,Complex.sub_im,Complex.ofReal_im,Complex.ofReal_re,
      mul_zero,zero_add,zero_sub,abs_mul,abs_neg,abs_inv,abs_of_pos hv,div_eq_mul_inv]
  by_cases hu' : u < δ
  · refine (cdf_cone _ ?_).trans (le_max_left _ _)
    have h' : 5*R < A u := h (by rwa [dist_zero_right,Real.norm_of_nonneg hu.le])
    rw [hi,show (arg (A u) u z).re = (A u - z.re) / √(2*u) by
      simp only [arg, Complex.mul_re,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_im,
        mul_zero,sub_zero,div_eq_mul_inv],← mul_div_assoc,div_le_div_iff_of_pos_right hv]
    linarith [Complex.re_le_norm z]
  · refine (cdf_strip _ (D := D) ?_).trans (le_max_right _ _)
    rw [hi]
    exact div_le_div₀ hr.le hn (by positivity)
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (le_of_not_gt hu') (by norm_num)))

def extension (k t : ℝ) (A : ℝ → ℝ) (z : ℂ) (u : ℝ) : ℂ :=
  if u ∈ Ioc 0 t then ↑(Real.exp (-k*u)) * gaussian (arg (A u) u z) else 0

lemma extension_analytic {k t : ℝ} {A : ℝ → ℝ} (hk : 0 < k) (hm : Measurable A)
    (ha : ContinuousAt A 0) (hp : 0 < A 0) :
    AnalyticAt ℂ (fun z => ∫ u in Ioc 0 t, extension k t A z u) 0 := by
  obtain ⟨R,C,hR,hC,h⟩ := arg_bound ha hp
  have hi : Integrable (fun _ : ℝ => C) (volume.restrict (Ioc 0 t)) :=
    integrableOn_const measure_Ioc_lt_top.ne
  suffices DifferentiableOn ℂ (fun z => ∫ u in Ioc 0 t, extension k t A z u) (ball 0 R) from
    this.analyticAt (ball_mem_nhds _ hR)
  apply differentiable_integral_disk (F := extension k t A) _ hi
  · intro z hz u
    unfold extension
    split_ifs with hu
    · rw [norm_mul,Complex.norm_of_nonneg (Real.exp_pos _).le]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le) hu.1.le))).trans (h z hz u hu.1)
    · rwa [norm_zero]
  · intro z _ u
    by_cases hu : u ∈ Ioc 0 t
    · simp only [extension,ite_eq_left hu]
      exact (differentiableAt_const _).mul ((gaussian_diff _).comp z
        (show DifferentiableAt ℂ (arg (A u) u) z by unfold arg;fun_prop))
    · simp only [extension,ite_eq_right hu]
      exact differentiableAt_const _
  · intro z
    have hg := gaussian_diff.continuous.measurable
    apply Measurable.aestronglyMeasurable
    unfold extension arg
    exact Measurable.ite measurableSet_Ioc (by fun_prop) measurable_const

lemma moving_analytic {k t x : ℝ} {b : ℝ → ℝ} (hk : 0 < k) (ht : 0 < t)
    (hm : MonotoneOn b (Ici 0)) (hc : ContinuousAt b t) (hx : x < b t) :
    AnalyticAt ℝ (fun y => ∫ u in Ioc 0 t, moving k b y t u) x := by
  let c := fun u => b (max u 0)
  have hm' : Monotone c := fun _ _ h => hm (mem_Ici.mpr (le_max_right _ _)) (mem_Ici.mpr (le_max_right _ _)) (max_le_max h le_rfl)
  let A := fun u => c (t-u) - x - (1-k)*u
  have hcm := hm'.measurable
  have hcc : ContinuousAt c t := hc.congr (by
    filter_upwards [Ioi_mem_nhds ht] with y hy
    exact congrArg b (max_eq_left (show 0 < y from hy).le).symm)
  have hct : ContinuousAt (fun u => c (t-u)) 0 :=
    (show ContinuousAt c (t - 0) by simpa).comp (f := fun u => t-u) (by fun_prop)
  have ha : ContinuousAt A 0 := (hct.sub continuousAt_const).sub (by fun_prop)
  have hp : 0 < A 0 := by simpa [A,c,max_eq_left ht.le] using sub_pos.mpr hx
  let G := fun z => ∫ u in Ioc 0 t, extension k t A z u
  have hg : AnalyticAt ℂ G (↑(x-x) : ℂ) := by
    rw [sub_self,Complex.ofReal_zero]
    exact extension_analytic hk (by unfold A;fun_prop) ha hp
  apply (hg.re_ofReal.comp (f := fun y => y-x) (analyticAt_id.sub analyticAt_const)).congr
  filter_upwards with y
  have he : G ↑(y-x) = ↑(∫ u in Ioc 0 t, moving k b y t u) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [extension,ite_eq_left hu,moving,flat,Complex.ofReal_mul,← normal_real.agrees]
    congr 2
    unfold arg A c
    rw [max_eq_left (sub_nonneg.mpr hu.2),← Complex.ofReal_sub,← Complex.ofReal_mul,
      div_eq_mul_inv]
    congr 2
    ring
  exact congrArg Complex.re he

end PutVerification
