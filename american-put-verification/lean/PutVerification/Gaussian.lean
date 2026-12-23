module
public import PutVerification.Approximation
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.BorelCaratheodory
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
noncomputable section
open Metric Filter Set
open scoped Real Topology

namespace PutVerification

def density (z : ℂ) := (↑(√(2 * π)) : ℂ)⁻¹ * Complex.exp (-(z^2) / 2)

lemma density_deriv (z : ℂ) : HasDerivAt density (-z * density z) z := by
  unfold density
  convert (((((hasDerivAt_id' z).pow 2).neg.div_const 2).cexp).const_mul
    (↑(√(2 * π)) : ℂ)⁻¹) using 1
  simp only [Pi.neg_apply, Pi.pow_apply]
  ring

lemma primitive_exists : ∃ N : ℂ → ℂ, N 0 = 1/2 ∧ ∀ z, HasDerivAt N (density z) z := by
  have hd : Differentiable ℂ density := fun z => (density_deriv z).differentiableAt
  obtain ⟨N,h0,h⟩ := hd.isExactOn_univ.with_val_at 0 (1/2)
  exact ⟨N,h0,fun z => h z trivial⟩

def gaussian : ℂ → ℂ := Classical.choose primitive_exists
@[simp] theorem gaussian_zero : gaussian 0 = 1/2 := (Classical.choose_spec primitive_exists).1
theorem gaussian_deriv (z : ℂ) : HasDerivAt gaussian (density z) z :=
  (Classical.choose_spec primitive_exists).2 z
theorem gaussian_diff : Differentiable ℂ gaussian :=
  fun z => (gaussian_deriv z).differentiableAt

lemma density_norm (z : ℂ) : ‖density z‖ =
    (√(2 * π))⁻¹ * Real.exp ((-(z^2) / 2 : ℂ).re) := by
  rw [density,norm_mul,norm_inv,Complex.norm_of_nonneg (by positivity),Complex.norm_exp]

lemma density_bounds (z : ℂ) :
    Real.exp (-2 - ‖z‖^2/2) ≤ ‖density z‖ ∧ ‖density z‖ ≤ Real.exp (‖z‖^2/2) := by
  have hre := Complex.abs_re_le_norm (-z^2 / 2)
  rw [norm_div,norm_neg,norm_pow,Complex.norm_ofNat] at hre
  have h1 : 1 ≤ √(2 * π) := by
    apply Real.le_sqrt_of_sq_le
    linarith [Real.pi_gt_three]
  have h2 : √(2 * π) ≤ Real.exp 2 := by
    have h : √(2 * π) ≤ 3 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
    linarith [Real.add_one_le_exp 2]
  rw [density_norm, sub_eq_add_neg, Real.exp_add, Real.exp_neg 2]
  have hi : (Real.exp 2)⁻¹ ≤ (√(2 * π))⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity) h2
  exact ⟨mul_le_mul hi (Real.exp_le_exp.mpr (abs_le.mp hre).1) (by positivity) (by positivity),
    (mul_le_of_le_one_left (Real.exp_pos _).le (inv_le_one_of_one_le₀ h1)).trans
      (Real.exp_le_exp.mpr (abs_le.mp hre).2)⟩

lemma bound_from_deriv {f g : ℂ → ℂ} {R C : ℝ} (hR : 0 ≤ R)
    (hd : ∀ z, ‖z‖ ≤ R → HasDerivAt f (g z) z)
    (hb : ∀ z, ‖z‖ ≤ R → ‖g z‖ ≤ C) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖f z - f 0‖ ≤ C * ‖z‖ := by
  have h := (convex_closedBall (0 : ℂ) R).norm_image_sub_le_of_norm_deriv_le
    (f := f) (C := C)
    (fun w hw => (hd w (mem_closedBall_zero_iff.mp hw)).differentiableAt)
    (fun w hw => by
      have h' := mem_closedBall_zero_iff.mp hw
      rw [(hd w h').deriv]
      exact hb w h') (mem_closedBall_self hR) (mem_closedBall_zero_iff.mpr hz)
  simpa using h

lemma gaussian_bound {R : ℝ} (hR : 0 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖gaussian z‖ ≤ (1 + R) * Real.exp (R^2/2) := by
  have hh := bound_from_deriv (f := gaussian) (g := density) (C := Real.exp (R^2/2))
    hR (fun w _ => gaussian_deriv w)
    (fun w hw => (density_bounds w).2.trans (Real.exp_le_exp.mpr (by gcongr))) hz
  have h0 : ‖gaussian 0‖ ≤ 1 := by rw [gaussian_zero,norm_div,norm_one,Complex.norm_ofNat]; norm_num
  have he : 1 ≤ Real.exp (R^2/2) := Real.one_le_exp_iff.mpr (by positivity)
  linarith [norm_le_norm_sub_add (gaussian z) (gaussian 0),mul_le_mul_of_nonneg_left hz
    (Real.exp_pos (R^2/2)).le]

end PutVerification
