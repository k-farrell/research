module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic

/-! Section 3 of the American put draft (v0.2.0).
The real kernel uses the original drifted Gaussian. The complex kernel uses the
expanded exponent and the principal square root, encoded by complex power 1/2.
All measures below are positive. No density or finiteness of total mass is assumed. -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Real

namespace PutVerification

def gamma (k : ℝ) : ℝ := (1 + k) ^ 2 / 4

def realKernel (k x t y : ℝ) : ℝ :=
  Real.exp (-k * t - (y - x - (1 - k) * t) ^ 2 / (4 * t)) / √(4 * π * t)

def complexKernel (k x : ℝ) (w : ℂ) (y : ℝ) : ℂ :=
  Complex.exp (-↑((y - x) ^ 2 / 4 : ℝ) * w⁻¹ + ↑((1 - k) * (y - x) / 2 : ℝ)
    - ↑(gamma k) * w) / ((↑(4 * π : ℝ) * w) ^ (↑(1 / 2 : ℝ) : ℂ))

def comparisonTime (w : ℂ) : ℝ := w.re + w.im ^ 2 / w.re

def factor (k : ℝ) (w : ℂ) : ℝ :=
  √(comparisonTime w / ‖w‖) * Real.exp (gamma k * (w.im ^ 2 / w.re))

lemma comparisonTime_pos {w : ℂ} (hw : 0 < w.re) : 0 < comparisonTime w := by
  unfold comparisonTime
  positivity

lemma comparisonTime_eq {w : ℂ} (hw : 0 < w.re) :
    comparisonTime w = ‖w‖ ^ 2 / w.re := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  unfold comparisonTime
  field_simp

lemma re_inv_eq {w : ℂ} (hw : 0 < w.re) : (w⁻¹).re = (comparisonTime w)⁻¹ := by
  rw [comparisonTime_eq hw, Complex.inv_re, Complex.normSq_eq_norm_sq, inv_div]

lemma expand_exponent (k x y : ℝ) {t : ℝ} (ht : 0 < t) :
    -k * t - (y - x - (1 - k) * t) ^ 2 / (4 * t) =
    -((y - x) ^ 2 / 4) * t⁻¹ + (1 - k) * (y - x) / 2 - gamma k * t := by
  unfold gamma
  field_simp
  ring

/-- The complex formula agrees with the real transition density at positive times. -/
theorem kernel_on_real (k x y : ℝ) {t : ℝ} (ht : 0 < t) :
    complexKernel k x (t : ℂ) y = ↑(realKernel k x t y) := by
  unfold realKernel complexKernel
  rw [expand_exponent k x y ht, Real.sqrt_eq_rpow, Complex.ofReal_div (Real.exp _) _,
      Complex.ofReal_exp, Complex.ofReal_cpow (by positivity)]
  push_cast
  rfl

/-- Equation (10). The factor is uniform in the terminal log price y. -/
theorem kernel_norm (k x y : ℝ) {w : ℂ} (hw : 0 < w.re) :
    ‖complexKernel k x w y‖ = factor k w * realKernel k x (comparisonTime w) y := by
  have ht := comparisonTime_pos hw
  have hn : 0 < ‖w‖ := lt_of_lt_of_le hw (Complex.re_le_norm w)
  have hp : 0 < (4 * π : ℝ) := by positivity
  unfold complexKernel factor realKernel
  rw [norm_div, Complex.norm_exp, Complex.norm_cpow_real, norm_mul,
      Complex.norm_of_nonneg hp.le, ← Real.sqrt_eq_rpow, expand_exponent k x y ht]
  have he :
      (-↑((y - x) ^ 2 / 4 : ℝ) * w⁻¹ + ↑((1 - k) * (y - x) / 2 : ℝ)
        - ↑(gamma k) * w : ℂ).re =
      gamma k * (w.im ^ 2 / w.re) +
        (-((y - x) ^ 2 / 4) * (comparisonTime w)⁻¹ + (1 - k) * (y - x) / 2
          - gamma k * comparisonTime w) := by
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.neg_re,
      Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, re_inv_eq hw]
    unfold comparisonTime
    ring
  rw [he, Real.exp_add, Real.sqrt_div ht.le, Real.sqrt_mul hp.le, Real.sqrt_mul hp.le]
  have hs : 0 < √(comparisonTime w) := Real.sqrt_pos.2 ht
  have hs' : 0 < √‖w‖ := Real.sqrt_pos.2 hn
  have hs'' : 0 < √(4 * π) := Real.sqrt_pos.2 hp
  field_simp

/-- The complex integral exists whenever the price at the comparison time is finite.
The explicit integrability conclusion avoids relying on the value assigned to
a nonintegrable function by the total Bochner integral. -/
theorem price_comparison (η : Measure ℝ) (k x : ℝ) {w : ℂ} (hw : 0 < w.re)
    (h : Integrable (realKernel k x (comparisonTime w)) η) :
    Integrable (complexKernel k x w) η ∧
    ‖∫ y, complexKernel k x w y ∂η‖ ≤
      factor k w * ∫ y, realKernel k x (comparisonTime w) y ∂η := by
  have he : (fun y => ‖complexKernel k x w y‖) =
      (fun y => factor k w * realKernel k x (comparisonTime w) y) :=
    funext fun y => kernel_norm k x y hw
  constructor
  · have hc : Continuous (complexKernel k x w) := by
      unfold complexKernel
      apply Continuous.div_const
      fun_prop
    apply (integrable_norm_iff hc.aestronglyMeasurable).mp
    rw [he]
    exact h.const_mul _
  · refine (norm_integral_le_integral_norm _).trans ?_
    rw [he, integral_const_mul]

end PutVerification
