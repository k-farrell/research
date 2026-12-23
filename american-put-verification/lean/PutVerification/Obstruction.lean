module
public import PutVerification.Barrier

/-! From the two approximation bounds to the contradiction in Proposition 3. -/
@[expose] public section
noncomputable section
open Metric Filter Set
open scoped Real Topology

namespace PutVerification

def residual (F G : ℂ → ℂ) (z : ℂ) := gaussian z * F z - gaussian 0 * F 0 - G z
def integrand (F : ℂ → ℂ) (z : ℂ) := density z * (F z + 1)

lemma residual_deriv {F G : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ F z)
    (hg : HasDerivAt G (integrand F z) z) :
    HasDerivAt (residual F G) (gaussian z * deriv F z - density z) z := by
  convert (((gaussian_deriv z).mul hf.hasDerivAt).sub_const (gaussian 0 * F 0)).sub hg using 1
  all_goals first | rfl | (unfold integrand; ring)

lemma phi_real (x : ℝ) : density x =
    ↑((√(2*π))⁻¹ * Real.exp (-(x^2)/2) : ℝ) := by
  simp [density, Complex.ofReal_exp]

lemma phi_small (x : ℝ) : ‖density x‖ ≤ 1 := by
  rw [phi_real, Complex.norm_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_left (Real.exp_pos _).le (inv_le_one_of_one_le₀
    (Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_three])))).trans
      (Real.exp_le_one_iff.mpr (by nlinarith))

structure NormalReal (Φ : ℝ → ℝ) : Prop where
  agrees : ∀ x : ℝ, gaussian x = ↑(Φ x)
  pos : ∀ x, 0 < Φ x
  le_one : ∀ x, Φ x ≤ 1

lemma log_deriv {Φ : ℝ → ℝ} (hΦ : NormalReal Φ) (x : ℝ) :
    HasDerivAt (fun y => (↑(Real.log (Φ y)) : ℂ)) (density x / gaussian x) x := by
  have h := (gaussian_deriv (x : ℂ)).real_of_complex
  simp only [hΦ.agrees,phi_real,Complex.ofReal_re] at h
  rw [phi_real,hΦ.agrees,← Complex.ofReal_div]
  exact (h.log (hΦ.pos x).ne').ofReal_comp

lemma residual_real {F G : ℂ → ℂ} {Φ : ℝ → ℝ} (hΦ : NormalReal Φ)
    (hg : ∀ z ∈ ball (0 : ℂ) 5200, HasDerivAt G (integrand F z) z) (hg0 : G 0 = 0)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hr : ∀ x : ℝ, |x| ≤ 4096 → ‖F x - ↑(Real.log (Φ x))‖ ≤ ε)
    {x : ℝ} (hx : |x| ≤ 4096) : ‖residual F G x‖ ≤ 4098 * ε := by
  let H := fun y : ℝ => G y - gaussian y * ↑(Real.log (Φ y))
  let E := fun y : ℝ => F y - ↑(Real.log (Φ y))
  have hd (y : ℝ) (hy : |y| ≤ 4096) : HasDerivAt H (density y * E y) y := by
    have hy' : (y : ℂ) ∈ ball (0 : ℂ) 5200 := by
      rw [mem_ball_zero_iff,Complex.norm_real,Real.norm_eq_abs]; linarith
    have hn : gaussian y ≠ 0 := by rw [hΦ.agrees]; exact Complex.ofReal_ne_zero.mpr (hΦ.pos y).ne'
    convert (hg y hy').comp_ofReal.sub
      ((gaussian_deriv (y : ℂ)).comp_ofReal.mul (log_deriv hΦ y)) using 1
    unfold integrand E
    field_simp
    ring
  have hΔ := (convex_closedBall (0 : ℝ) 4096).norm_image_sub_le_of_norm_deriv_le
    (f := H) (C := ε) (fun y hy => (hd y (by simpa [mem_closedBall,Real.norm_eq_abs] using hy)).differentiableAt)
    (fun y hy => by
      have hy' : |y| ≤ 4096 := by simpa [mem_closedBall,Real.norm_eq_abs] using hy
      rw [(hd y hy').deriv,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (phi_small y)).trans (hr y hy'))
    (mem_closedBall_self (by norm_num)) (y := x) (by simpa [mem_closedBall,Real.norm_eq_abs] using hx)
  rw [sub_zero,Real.norm_eq_abs] at hΔ
  have herr (y : ℝ) (hy : |y| ≤ 4096) : ‖gaussian y * E y‖ ≤ ε := by
    rw [norm_mul,hΦ.agrees,Complex.norm_of_nonneg (hΦ.pos y).le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hΦ.le_one y)).trans (hr y hy)
  have he : residual F G x =
      gaussian x * E x - gaussian (0 : ℝ) * E 0 - (H x - H 0) := by
    simp only [residual,H,E,Complex.ofReal_zero,hg0]
    ring
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  linarith [norm_sub_le (gaussian x * E x) (gaussian (0 : ℝ) * E 0),
    herr x hx,herr 0 (by norm_num),mul_le_mul_of_nonneg_left hx hε]

lemma residual_disk {F G : ℂ → ℂ} {l : ℝ} (hl : 10^12 ≤ l)
    (hb : ∀ z : ℂ, ‖z‖ ≤ 5120 → ‖F z‖ ≤ Real.exp (l + 2 * 10^8))
    (hg : ∀ z ∈ ball (0 : ℂ) 5200, HasDerivAt G (integrand F z) z) (hg0 : G 0 = 0)
    {z : ℂ} (hz : ‖z‖ ≤ 4096) : ‖residual F G z‖ ≤ Real.exp (2*l) := by
  let b := Real.exp ((4096:ℝ)^2/2)
  let d := Real.exp (l + 2 * 10^8)
  have hd : 1 ≤ d := Real.one_le_exp_iff.mpr (by linarith)
  have hb0 : 0 ≤ b := (Real.exp_pos _).le
  have hd0 : 0 ≤ d := by linarith
  have hprod (w : ℂ) (hw : ‖w‖ ≤ 4096) : ‖gaussian w * F w‖ ≤ 4097 * b * d := by
    rw [norm_mul]
    apply mul_le_mul _ (hb w (by linarith)) (norm_nonneg _) (by positivity)
    simpa [b, show (1 : ℝ) + 4096 = 4097 by norm_num] using gaussian_bound (by norm_num : (0:ℝ) ≤ 4096) hw
  have hint (w : ℂ) (hw : ‖w‖ ≤ 4096) : ‖integrand F w‖ ≤ b * (2 * d) := by
    have h : ‖F w‖ ≤ d := hb w (by linarith)
    rw [integrand,norm_mul]
    exact mul_le_mul ((density_bounds w).2.trans (Real.exp_le_exp.mpr (by gcongr)))
      ((norm_add_le _ _).trans (by rw [norm_one];linarith)) (norm_nonneg _) hb0
  have hG := bound_from_deriv (f := G) (g := integrand F) (by norm_num : (0:ℝ) ≤ 4096)
    (fun w hw => hg w (mem_ball_zero_iff.mpr (by linarith))) hint hz
  rw [hg0,sub_zero] at hG
  have hbig : 20000 * b * d ≤ Real.exp (2*l) := by
    let q := 2*l - (4096:ℝ)^2/2 - (l+2*10^8)
    have hq : 20000 ≤ Real.exp q := by
      have := Real.add_one_le_exp q
      dsimp [q] at *
      linarith
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq hb0) hd0).trans_eq ?_
    unfold b d q
    rw [← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  unfold residual
  refine (norm_sub_le _ _).trans ?_
  linarith only [norm_sub_le (gaussian z * F z) (gaussian 0 * F 0),hbig,
    hprod z hz,hprod 0 (by norm_num),hG,mul_le_mul_of_nonneg_left hz
      (show 0 ≤ b * (2 * d) by positivity),mul_nonneg hb0 hd0]

end PutVerification
