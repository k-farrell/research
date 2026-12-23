module
public import PutVerification.Zero
public import Mathlib.Analysis.Complex.AbsMax

/-! A half-disk maximum principle replaces the ellipse interpolation.
On the upper half-disk use Re(z²/R² - 2iz/R), and reflect for the lower half. -/
@[expose] public section
noncomputable section
open Metric Set Filter
open scoped Real

namespace PutVerification

def barrier (a : ℝ) (z : ℂ) : ℂ :=
  (↑((4096:ℝ)⁻¹)^2 : ℂ)*z^2 - ↑(2*a/4096 : ℝ) * Complex.I * z

lemma barrier_re (a : ℝ) (z : ℂ) :
    (barrier a z).re = (z.re^2 - z.im^2)/4096^2 + 2*(a*z.im)/4096 := by
  simp only [barrier, pow_two, Complex.sub_re, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  ring

lemma norm_parts (z : ℂ) : z.re^2 + z.im^2 = ‖z‖^2 := by
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,sq,sq]

lemma barrier_edge (a : ℝ) (ha : |a| = 1) (z : ℂ) (hz : ‖z‖ = 4096)
    (hs : 0 ≤ a * z.im) : 1 ≤ (barrier a z).re := by
  have he : a * z.im = |z.im| := by rw [← abs_of_nonneg hs, abs_mul,ha,one_mul]
  have h := norm_parts z
  rw [hz] at h
  rw [barrier_re, he]
  have hi := Complex.abs_im_le_norm z
  rw [hz] at hi
  nlinarith [mul_nonneg (abs_nonneg z.im) (sub_nonneg.mpr hi),sq_abs z.im]

lemma barrier_center (a : ℝ) (ha : |a| = 1) (z : ℂ) (hz : ‖z‖ ≤ 101) :
    (barrier a z).re ≤ 1/20 := by
  have hi : a * z.im ≤ 101 := by
    apply (le_abs_self _).trans
    rw [abs_mul, ha, one_mul]
    exact (Complex.abs_im_le_norm z).trans hz
  rw [barrier_re]
  nlinarith [norm_parts z, sq_nonneg z.im, norm_nonneg z]

/-- Quantitative propagation of a small real bound into a complex neighborhood. -/
theorem half_disk_interpolation {J : ℂ → ℂ} {l : ℝ} (hl : 0 ≤ l)
    (hd : DifferentiableOn ℂ J (ball 0 5200))
    (hr : ∀ u : ℝ, |u| ≤ 4096 → ‖J u‖ ≤ Real.exp (-l/9))
    (hb : ∀ u : ℂ, ‖u‖ ≤ 4096 → ‖J u‖ ≤ Real.exp (2*l))
    {z : ℂ} (hz : ‖z‖ ≤ 101) : ‖J z‖ ≤ Real.exp (-l/180) := by
  obtain ⟨a,ha,haz⟩ : ∃ a : ℝ, |a| = 1 ∧ 0 ≤ a*z.im := by
    rcases le_total 0 z.im with h|h
    · exact ⟨1,by norm_num,by simpa⟩
    · exact ⟨-1,by norm_num,by simpa⟩
  let U := closedBall (0 : ℂ) 4096 ∩ {w : ℂ | 0 ≤ a*w.im}
  have hc : IsClosed U := isClosed_closedBall.inter (isClosed_le continuous_const
    (continuous_const.mul Complex.continuous_im))
  have hu : Bornology.IsBounded U := isBounded_closedBall.subset inter_subset_left
  have hcl : closure U ⊆ ball (0 : ℂ) 5200 := by
    rw [hc.closure_eq]
    exact inter_subset_left.trans (closedBall_subset_ball (by norm_num))
  let E := fun w : ℂ => (↑(l/9 : ℝ) : ℂ) - ↑(19*l/9 : ℝ)*barrier a w
  have he (w : ℂ) : (E w).re = l/9 - 19*l/9*(barrier a w).re := by
    simp [E,Complex.mul_re]
  have hed : Differentiable ℂ E := by unfold E barrier; fun_prop
  have hdiff : DiffContOnCl ℂ (fun w => J w * Complex.exp (E w)) U :=
    ((hd.mono hcl).mul hed.cexp.differentiableOn).diffContOnCl
  have hfront : ∀ w ∈ frontier U, ‖J w * Complex.exp (E w)‖ ≤ 1 := by
    intro w hw
    have hw' : w ∈ U := hc.closure_eq ▸ (frontier_subset_closure hw)
    have hwR := mem_closedBall_zero_iff.mp hw'.1
    have hwI : 0 ≤ a*w.im := hw'.2
    rw [norm_mul,Complex.norm_exp,he]
    rcases hwR.eq_or_lt with h|h
    · have hp := barrier_edge a ha w h hwI
      refine (mul_le_mul_of_nonneg_right (hb w hwR) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add,Real.exp_le_one_iff]
      nlinarith
    · have hi : w.im = 0 := by
        by_contra hi
        have ha' : a ≠ 0 := by intro h'; simp [h'] at ha
        have hwpos := lt_of_le_of_ne hwI (mul_ne_zero ha' hi).symm
        apply hw.2
        apply mem_interior_iff_mem_nhds.mpr
        exact inter_mem (closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr h))
          (mem_of_superset ((isOpen_lt continuous_const (continuous_const.mul Complex.continuous_im)).mem_nhds
            hwpos) (fun _ h' => le_of_lt h'))
      have hwreal : (w.re : ℂ) = w := Complex.ext rfl (by simp [hi])
      have hh := hr w.re ((Complex.abs_re_le_norm w).trans hwR)
      rw [hwreal] at hh
      refine (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add,Real.exp_le_one_iff,barrier_re,hi]
      nlinarith [mul_nonneg hl (sq_nonneg w.re)]
  have hzU : z ∈ U := ⟨mem_closedBall_zero_iff.mpr (by linarith),haz⟩
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le hu hdiff hfront (subset_closure hzU)
  rw [norm_mul,Complex.norm_exp,he] at h
  refine (le_div_iff₀ (Real.exp_pos _)).mpr h |>.trans ?_
  rw [one_div,← Real.exp_neg,Real.exp_le_exp]
  nlinarith [barrier_center a ha z hz]

end PutVerification
