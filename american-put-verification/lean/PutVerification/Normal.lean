import PutVerification.Contradiction
import AmericanPut.Analysis.HeatGaussianTail
import AmericanPut.Analysis.HeatGaussianLaplace

noncomputable section
open Metric Set Filter ProbabilityTheory MeasureTheory AmericanPut
open scoped Real Topology

namespace PutVerification

lemma cdf_symm (x : ℝ) : normalCDF x + normalCDF (-x) = 1 := by
  have h := integral_add_compl (s := Iic x) measurableSet_Iic (integrable_gaussianPDFReal 0 1)
  rw [compl_Iic,integral_gaussianPDFReal_eq_one 0 one_ne_zero] at h
  have he := integral_comp_neg_Iic (-x) (gaussianPDFReal 0 1)
  have hev (y : ℝ) : gaussianPDFReal 0 1 (-y) = gaussianPDFReal 0 1 y := by
    simp [gaussianPDFReal_def]
  simp only [hev,neg_neg] at he
  rw [normalCDF_eq_integral,normalCDF_eq_integral,he]
  exact h

lemma density_pdf (x : ℝ) : density x = ↑(gaussianPDFReal 0 1 x) := by
  rw [phi_real]; simp [gaussianPDFReal_def]

lemma cdf_pos (x : ℝ) : 0 < normalCDF x := by
  rw [normalCDF_eq_integral]
  have hs : Function.support (gaussianPDFReal 0 1) = univ :=
    eq_univ_of_forall fun y => (gaussianPDFReal_pos 0 1 y one_ne_zero).ne'
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall (gaussianPDFReal_nonneg 0 1))
    (integrable_gaussianPDFReal 0 1).integrableOn).mpr
  rw [hs,univ_inter,Real.volume_Iic]
  exact ENNReal.zero_lt_top

theorem normal_real : NormalReal normalCDF := by
  refine ⟨?_,cdf_pos,fun x => cdf_le_one _ _⟩
  have hg (x : ℝ) : HasDerivAt (fun z : ℝ => gaussian z)
      (↑(gaussianPDFReal 0 1 x) : ℂ) x := density_pdf x ▸
        (gaussian_deriv (x : ℂ)).comp_ofReal
  have hh (x : ℝ) := (hasDerivAt_normalCDF x).ofReal_comp
  have h0 : normalCDF 0 = 1/2 := by
    have he := cdf_symm 0
    rw [neg_zero] at he
    linarith
  have he := isOpen_univ.eqOn_of_deriv_eq (𝕜 := ℝ) isPreconnected_univ
    (f := fun x : ℝ => gaussian x) (g := fun x => (↑(normalCDF x) : ℂ))
    (fun x _ => (hg x).differentiableAt.differentiableWithinAt)
    (fun x _ => (hh x).differentiableAt.differentiableWithinAt)
    (fun x _ => (hg x).deriv.trans (hh x).deriv.symm)
    (mem_univ (0 : ℝ)) (by simp [h0])
  exact fun x => he (mem_univ x)

lemma cdf_mono : Monotone normalCDF := monotone_cdf _

lemma cdf_lipschitz (x y : ℝ) : |normalCDF x - normalCDF y| ≤ |x-y| := by
  have h := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f := normalCDF) (C := 1) (fun z _ => (hasDerivAt_normalCDF z).differentiableAt)
    (fun z _ => by
      rw [(hasDerivAt_normalCDF z).deriv,← Complex.norm_real,← density_pdf]
      exact phi_small z) (mem_univ y) (mem_univ x)
  simpa [Real.norm_eq_abs] using h

lemma cdf_lower {s : ℝ} (hs : |s| ≤ 8192) :
    Real.exp (-50000000) ≤ normalCDF s := by
  let a : ℝ := -8193
  let b : ℝ := -8192
  have h := integrable_gaussianPDFReal 0 1
  have hsub : Icc a b ⊆ Iic s := fun y hy => hy.2.trans (abs_le.mp hs).1
  rw [normalCDF_eq_integral]
  refine le_trans ?_ (setIntegral_mono_set h.integrableOn
    (Eventually.of_forall (gaussianPDFReal_nonneg 0 1)) (Eventually.of_forall hsub))
  have hb : ∀ y ∈ Icc a b, Real.exp (-50000000) ≤ gaussianPDFReal 0 1 y := by
    intro y hy
    have hu := (density_bounds (y : ℂ)).1
    rw [density_pdf,Complex.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _),
      Complex.norm_real,Real.norm_eq_abs,sq_abs] at hu
    apply le_trans _ hu
    rw [Real.exp_le_exp]
    change -8193 ≤ y ∧ y ≤ -8192 at hy
    nlinarith [hy.1,hy.2]
  have hm := setIntegral_mono_on (integrableOn_const (measure_Icc_lt_top.ne))
    h.integrableOn measurableSet_Icc hb
  rw [setIntegral_const, Real.volume_real_Icc_of_le (show a ≤ b by unfold a b; norm_num),
    show b-a = 1 by unfold a b; norm_num,one_smul] at hm
  exact hm

lemma mills {x : ℝ} (hx : x < 0) :
    normalCDF x ≤ Real.exp (-(x^2)/2) / (-x) := by
  have ha := neg_pos.mpr hx
  rw [normalCDF_eq_integral]
  let C := Real.exp (x^2/2)
  have hi := (integrableOn_exp_mul_Iic ha x).const_mul C
  have hb : ∀ y ∈ Iic x, gaussianPDFReal 0 1 y ≤ C * Real.exp (-x*y) := by
    intro y _
    simp only [gaussianPDFReal_def,NNReal.coe_one,mul_one,sub_zero,C,← Real.exp_add]
    have hh : 1 ≤ √(2 * π) := Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_three])
    exact (mul_le_of_le_one_left (Real.exp_pos _).le (inv_le_one_of_one_le₀ hh)).trans
      (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (x-y)]))
  refine (setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn hi
    measurableSet_Iic hb).trans_eq ?_
  rw [integral_const_mul,integral_exp_mul_Iic ha,← mul_div_assoc]
  unfold C
  rw [← Real.exp_add]; congr 2; ring

theorem no_normal_approximation {L : ℝ} (hsize : Real.exp (10^12) ≤ L) :
    ¬ ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 5200) ∧
      (∀ s : ℂ, ‖s‖ ≤ 5120 → ‖F s‖ ≤ L * Real.exp (2 * 10^8)) ∧
      (∀ s : ℝ, |s| ≤ 4096 → ‖F s - ↑(Real.log (normalCDF s))‖ ≤ L ^ (-(1 / 8 : ℝ))) := by
  rintro ⟨F,hd,hb,hr⟩
  exact no_approximation normal_real hsize F hd hb hr

end PutVerification
