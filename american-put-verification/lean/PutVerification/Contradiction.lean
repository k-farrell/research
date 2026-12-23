module
public import PutVerification.Obstruction

@[expose] public section
noncomputable section
open Metric Filter Set
open scoped Real Topology

namespace PutVerification

/-- For the standard normal CDF the two bounds in (11) are incompatible. -/
theorem no_approximation {Φ : ℝ → ℝ} (hΦ : NormalReal Φ) {L : ℝ}
    (hsize : Real.exp (10^12) ≤ L)
    (F : ℂ → ℂ) (hd : DifferentiableOn ℂ F (ball 0 5200))
    (hb : ∀ s : ℂ, ‖s‖ ≤ 5120 → ‖F s‖ ≤ L * Real.exp (2 * 10^8))
    (hr : ∀ s : ℝ, |s| ≤ 4096 → ‖F s - ↑(Real.log (Φ s))‖ ≤ L ^ (-(1 / 8 : ℝ))) :
    False := by
  have hp := (Real.exp_pos _).trans_le hsize
  let l := Real.log L
  have hl : 10^12 ≤ l := by
    rw [← Real.exp_le_exp]
    simpa only [l,Real.exp_log hp]
  have hi : DifferentiableOn ℂ (integrand F) (ball 0 5200) :=
    (show Differentiable ℂ density from fun z => (density_deriv z).differentiableAt).differentiableOn.mul
      (hd.add_const 1)
  obtain ⟨G,h0,hg⟩ := hi.isExactOn_ball.with_val_at 0 0
  let J := residual F G
  have hJ (z : ℂ) (hz : z ∈ ball (0 : ℂ) 5200) :
      HasDerivAt J (gaussian z * deriv F z - density z) z :=
    residual_deriv (hd.differentiableAt (isOpen_ball.mem_nhds hz)) (hg z hz)
  have hJd : DifferentiableOn ℂ J (ball 0 5200) := fun z hz =>
    (hJ z hz).differentiableAt.differentiableWithinAt
  have hJr (x : ℝ) (hx : |x| ≤ 4096) : ‖J x‖ ≤ Real.exp (-l/9) := by
    refine (residual_real hΦ hg h0 (by positivity) hr hx).trans ?_
    rw [Real.rpow_def_of_pos hp]
    have hm : 4098 ≤ Real.exp (l/72) := by linarith [Real.add_one_le_exp (l/72)]
    refine (mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]; unfold l; congr 1; ring
  have hJb (z : ℂ) (hz : ‖z‖ ≤ 4096) : ‖J z‖ ≤ Real.exp (2*l) := by
    refine residual_disk hl ?_ hg h0 hz
    intro w hw
    rw [Real.exp_add,show Real.exp l = L from Real.exp_log hp]
    exact hb w hw
  obtain ⟨z,hz,hn⟩ := gaussian_zero_exists
  have hsub : closedBall z 1 ⊆ ball (0 : ℂ) 5200 := by
    intro w hw
    rw [mem_ball_zero_iff]
    linarith [norm_le_norm_sub_add w z,mem_closedBall_iff_norm.mp hw]
  have hdc : DiffContOnCl ℂ J (ball z 1) :=
    (hJd.mono (closure_ball_subset_closedBall.trans hsub)).diffContOnCl
  have hsmall (w : ℂ) (hw : w ∈ sphere z 1) : ‖J w‖ ≤ Real.exp (-l/180) :=
    half_disk_interpolation (by linarith : 0 ≤ l) hJd hJr hJb
      (by linarith [mem_sphere_iff_norm.mp hw,norm_le_norm_sub_add w z])
  have hu := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one hdc hsmall
  rw [(hJ z (hsub (mem_closedBall_self zero_le_one))).deriv,hn,zero_mul,
    zero_sub,norm_neg,div_one] at hu
  have hbad := Real.exp_le_exp.mp ((density_bounds z).1.trans hu)
  nlinarith [norm_nonneg z]

/-- The positive excess measure sought in (9) cannot exist given the two
real estimates of Section 2. No complex hypotheses remain. -/
theorem no_premium {Φ A P : ℝ → ℝ} {L k x : ℝ} (hΦ : NormalReal Φ)
    (hk : k = Real.exp (-L)) (hsize : Real.exp (10^12) ≤ L)
    (hcost : ∀ t, InWindow L t → 0 ≤ cost k A P t)
    (hreal : ∀ s : ℝ, |s| ≤ 8192 →
      |cost k A P (L + √(2 * L) * s) - 1 - 10^8 - Real.log (Φ s)| ≤
        L ^ (-(1 / 8 : ℝ))) :
    ¬ ∃ η : MeasureTheory.Measure ℝ, PricesPremium η k x L A P := by
  rintro ⟨η,he⟩
  obtain ⟨F,hd,hb,hr⟩ := approximation_from_premium hk hsize he hcost hreal
  exact no_approximation hΦ hsize F hd hb hr

end PutVerification
