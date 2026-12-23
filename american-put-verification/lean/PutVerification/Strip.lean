import PutVerification.Propagation

/-! A uniform bound for the entire normal CDF on a horizontal strip
together with a cone about the positive real axis. -/
noncomputable section
open AmericanPut Set Metric Filter
open scoped Real Topology
namespace PutVerification

lemma density_upper (w : ℂ) :
    ‖density w‖ ≤ Real.exp ((w.im^2 - w.re^2)/2) := by
  have h : 1 ≤ √(2*π) := Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_three])
  rw [density_norm,show (-(w^2)/2 : ℂ).re = (w.im^2-w.re^2)/2 by
    simp [sq,Complex.div_ofNat_re]]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (inv_le_one_of_one_le₀ h)

lemma gaussian_shift (a v : ℂ) :
    HasDerivAt (fun u : ℂ => gaussian (a+u)) (density (a+v)) v := by
  simpa only [mul_one,Function.comp_def] using
    (gaussian_deriv (a+v)).comp v ((hasDerivAt_id' v).const_add a)

lemma gaussian_increment (a z : ℂ) (C : ℝ)
    (hb : ∀ v : ℂ, ‖v‖ ≤ ‖z‖ → ‖density (a+v)‖ ≤ C) :
    ‖gaussian (a+z) - gaussian a‖ ≤ C*‖z‖ := by
  have he := bound_from_deriv (f := fun v => gaussian (a+v))
    (g := fun v => density (a+v)) (norm_nonneg z) (fun v _ => gaussian_shift a v)
    hb (le_refl ‖z‖)
  rwa [add_zero] at he

lemma gaussian_on_real (x : ℝ) : ‖gaussian ↑x‖ ≤ 1 := by
  rw [normal_real.agrees,Complex.norm_of_nonneg (cdf_pos _).le]
  exact normal_real.le_one _

lemma cdf_offset_bound (w : ℂ) (C : ℝ)
    (hb : ∀ v : ℂ, ‖v‖ ≤ |w.im| → ‖density (↑w.re+v)‖ ≤ C) :
    ‖gaussian w‖ ≤ 1 + C*|w.im| := by
  have hv : ‖(w.im : ℂ)*Complex.I‖ = |w.im| := by simp
  have h : ‖gaussian w - gaussian ↑w.re‖ ≤ C*|w.im| := by
    have h' := gaussian_increment (↑w.re) (↑w.im*Complex.I) C (by rwa [hv])
    rwa [Complex.re_add_im,hv] at h'
  exact (norm_le_norm_sub_add (gaussian w) (gaussian ↑w.re)).trans
    ((add_le_add h (gaussian_on_real w.re)).trans_eq (add_comm _ _))

lemma cdf_cone (w : ℂ) (hw : 4*|w.im| ≤ w.re) : ‖gaussian w‖ ≤ 2 := by
  refine (cdf_offset_bound w (Real.exp (-(|w.im|^2))) ?_).trans ?_
  · intro v hv
    apply (density_upper _).trans
    apply Real.exp_le_exp.mpr
    simp only [Complex.add_im, Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,zero_add]
    have h₁ := (abs_le.mp ((Complex.abs_re_le_norm v).trans hv)).1
    have h₂ := sq_le_sq.mpr (by simpa using (Complex.abs_im_le_norm v).trans hv :
        |v.im| ≤ |(|w.im|)|)
    have h₃ : 3*|w.im| ≤ w.re+v.re := by linarith
    nlinarith [pow_le_pow_left₀ (by positivity) h₃ 2,sq_nonneg |w.im|]
  · rw [Real.exp_neg,inv_mul_eq_div]
    have h : |w.im| / Real.exp (|w.im|^2) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.add_one_le_exp (|w.im|^2),sq_nonneg (|w.im|-1/2)]
    linarith

lemma cdf_strip (w : ℂ) {D : ℝ} (hw : |w.im| ≤ D) :
    ‖gaussian w‖ ≤ 1 + Real.exp (D^2/2)*D := by
  refine (cdf_offset_bound w (Real.exp (D^2/2)) ?_).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left hw (Real.exp_pos _).le) _)
  intro v hv
  apply (density_upper _).trans
  apply Real.exp_le_exp.mpr
  simp only [Complex.add_im, Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,zero_add]
  have h := pow_le_pow_left₀ (abs_nonneg _) (((Complex.abs_im_le_norm v).trans hv).trans hw) 2
  rw [sq_abs] at h
  linarith [sq_nonneg (w.re+v.re)]

lemma analytic_cdf (x : ℝ) : AnalyticAt ℝ normalCDF x := by
  apply (gaussian_diff.analyticAt (x : ℂ)).re_ofReal.congr
  filter_upwards with y
  simp [normal_real.agrees]

lemma analytic_euro (k t x : ℝ) : AnalyticAt ℝ (fun y => euro k y t) x := by
  have hu : AnalyticAt ℝ (upperArg k t) x := (analyticAt_const.sub analyticAt_id).div_const
  have hl : AnalyticAt ℝ (lowerArg k t) x := hu.sub analyticAt_const
  have he : AnalyticAt ℝ (fun y => Real.exp (-y)) x :=
    analyticAt_rexp.comp (f := fun y => -y) analyticAt_id.neg
  exact (analyticAt_const.mul ((analytic_cdf _).comp (f := fun y => -lowerArg k t y) hl.neg)).sub
    (he.mul ((analytic_cdf _).comp (f := fun y => -upperArg k t y) hu.neg))

end PutVerification
