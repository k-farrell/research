module

public import PutVerification.Window
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Integration of the complex kernel in Section 3. A bound on prices by itself
does not supply a pointwise majorant. We use the Gaussian at the right endpoint
of the real window for domination, and a local Cauchy estimate for the derivative. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Metric
open scoped Real Topology

namespace PutVerification

/-- A dominated family of holomorphic functions has a holomorphic integral.
The parameter y can have any distribution, including atoms. -/
theorem differentiable_integral_disk {η : Measure ℝ} {R : ℝ} {F : ℂ → ℝ → ℂ}
    {B : ℝ → ℝ} (hm : ∀ z, AEStronglyMeasurable (F z) η)
    (hB : Integrable B η) (hb : ∀ z, ‖z‖ < R → ∀ y, ‖F z y‖ ≤ B y)
    (hd : ∀ z, ‖z‖ < R → ∀ y, DifferentiableAt ℂ (fun u => F u y) z) :
    DifferentiableOn ℂ (fun z => ∫ y, F z y ∂η) (ball 0 R) := by
  intro z hz
  have hz' : ‖z‖ < R := by simpa [mem_ball] using hz
  let r := (R - ‖z‖) / 3
  have hr : 0 < r := by dsimp [r]; linarith
  have hsub : ∀ x ∈ ball z r, ∀ u ∈ closedBall x r, ‖u‖ < R := by
    intro x hx u hu
    have hx' := mem_ball.mp hx
    have hu' := mem_closedBall.mp hu
    have he := dist_triangle u x z
    have he' := dist_triangle u z (0 : ℂ)
    rw [dist_zero_right, dist_zero_right] at he'
    dsimp [r] at hx' hu'
    linarith
  have hzsub (x : ℂ) (hx : x ∈ ball z r) : ‖x‖ < R :=
    hsub x hx x (mem_closedBall_self hr.le)
  let D (x : ℂ) (y : ℝ) := deriv (fun u => F u y) x
  have hmD : AEStronglyMeasurable (D z) η := by
    refine aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0 : ℂ))
      (f := fun t y => t⁻¹ • (F (z + t) y - F z y)) (fun t => ?_) ?_
    · exact ((hm (z + t)).sub (hm z)).const_smul t⁻¹
    · exact Eventually.of_forall fun y => (hd z hz' y).hasDerivAt.tendsto_slope_zero
  have hbound : ∀ᵐ y ∂η, ∀ x ∈ ball z r, ‖D x y‖ ≤ B y / r := by
    refine Eventually.of_forall fun y x hx => ?_
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (f := fun u => F u y) hr
    · apply DifferentiableOn.diffContOnCl
      intro u hu
      have hu' := closure_ball_subset_closedBall hu
      exact (hd u (hsub x hx u hu') y).differentiableWithinAt
    · intro u hu
      exact hb u (hsub x hx u (sphere_subset_closedBall hu)) y
  have hint : Integrable (F z) η :=
    hB.mono' (hm z) (Eventually.of_forall (hb z hz'))
  have hdiff : ∀ᵐ y ∂η, ∀ x ∈ ball z r, HasDerivAt (fun u => F u y) (D x y) x :=
    Eventually.of_forall fun y x hx => (hd x (hzsub x hx) y).hasDerivAt
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (ball_mem_nhds z hr) (Eventually.of_forall hm) hint hmD hbound (hB.div_const r) hdiff
  exact h.2.differentiableAt.differentiableWithinAt

/-- A single later Gaussian dominates all the earlier kernels on [a,T]. -/
theorem later_kernel_majorant (k x y : ℝ) {a t T : ℝ}
    (ha : 0 < a) (hat : a ≤ t) (htT : t ≤ T) :
    realKernel k x t y ≤
      (Real.exp (gamma k * T) * √(4 * π * T) / √(4 * π * a)) *
        realKernel k x T y := by
  have ht := ha.trans_le hat
  have hT := ht.trans_le htT
  have hg : 0 ≤ gamma k := by unfold gamma; positivity
  have hquad := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le ht htT)
    (show 0 ≤ (y - x) ^ 2 / 4 by positivity)
  simp only [one_div] at hquad
  have hexp :
      Real.exp (-k * t - (y - x - (1 - k) * t) ^ 2 / (4 * t)) ≤
      Real.exp (gamma k * T) *
        Real.exp (-k * T - (y - x - (1 - k) * T) ^ 2 / (4 * T)) := by
    rw [← Real.exp_add, Real.exp_le_exp, expand_exponent k x y ht, expand_exponent k x y hT]
    linarith [mul_nonneg hg ht.le]
  have hden := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hat
    (show 0 ≤ 4 * π by positivity))
  have hdenT : 0 < √(4 * π * T) := by positivity
  have hdena : 0 < √(4 * π * a) := by positivity
  unfold realKernel
  refine (div_le_div₀ (by positivity) hexp hdena hden).trans_eq ?_
  field_simp

lemma kernel_differentiable (k x y L : ℝ) {s : ℂ} (hw : 0 < (timeAt L s).re) :
    DifferentiableAt ℂ (fun z => complexKernel k x (timeAt L z) y) s := by
  have ht : DifferentiableAt ℂ (timeAt L) s := by unfold timeAt; fun_prop
  have hne : timeAt L s ≠ 0 := fun h => by simp [h] at hw
  have hp : 0 < (4 * π : ℝ) := by positivity
  have hsl : ↑(4 * π : ℝ) * timeAt L s ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] using mul_pos hp hw
  unfold complexKernel
  apply DifferentiableAt.div
  · have := ht.inv hne
    fun_prop
  · exact (ht.const_mul _).cpow_const hsl
  · exact Complex.cpow_ne_zero_iff.mpr
      (Or.inl (mul_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne') hne))


/-- Holomorphy on the open disk needs only integrability at the right endpoint. -/
theorem price_holomorphic {η : Measure ℝ} {k x L : ℝ}
    (hk : 0 ≤ k) (hk' : k ≤ 1) (hL : 10^12 ≤ L)
    (hint : Integrable (realKernel k x (L + 8192 * √(2 * L))) η) :
    DifferentiableOn ℂ (fun s => ∫ y, complexKernel k x (timeAt L s) y ∂η)
      (ball 0 5200) := by
  let T := L + 8192 * √(2 * L)
  let C := Real.exp (gamma k * T) * √(4 * π * T) / √(4 * π * (L / 2))
  have ha : 0 < L / 2 := by linarith
  have hw (s : ℂ) (hs : ‖s‖ < 5200) : 0 < (timeAt L s).re :=
    ha.trans_le (disk_geometry hL hs.le).1
  apply differentiable_integral_disk
    (B := fun y => 2 * Real.exp (4 * 5200 ^ 2) * (C * realKernel k x T y))
  · intro z
    have hc : Continuous (complexKernel k x (timeAt L z)) := by
      unfold complexKernel
      apply Continuous.div_const
      fun_prop
    exact hc.aestronglyMeasurable
  · exact (hint.const_mul C).const_mul _
  · intro z hz y
    rw [kernel_norm k x y (hw z hz)]
    have ht := (disk_geometry hL hz.le).2.2.2
    have htT : comparisonTime (timeAt L z) ≤ T := by
      dsimp [T]
      linarith [(abs_le.mp ht).2]
    exact mul_le_mul (factor_bounds hk hk' hL hz.le).2
      (later_kernel_majorant k x y ha (time_bounds hL ht).1 htT)
      (by unfold realKernel; positivity) (by positivity)
  · exact fun z hz y => kernel_differentiable k x y L (hw z hz)

end PutVerification
