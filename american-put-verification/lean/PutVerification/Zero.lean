module
public import PutVerification.Gaussian

/-! Lemma 4. We use the fourth derivative and Borel–Carathéodory in place
of the third Fourier coefficient in the manuscript. -/
@[expose] public section
noncomputable section
open Metric Set Filter
open scoped Real Topology

namespace PutVerification

def hazard (z : ℂ) := density z / gaussian z
def h₁ (z : ℂ) := -z * hazard z - hazard z ^ 2
def h₂ (z : ℂ) := -hazard z - z * h₁ z - 2 * hazard z * h₁ z
def h₃ (z : ℂ) := -2 * h₁ z - z * h₂ z - 2 * (h₁ z ^ 2 + hazard z * h₂ z)

lemma hazard_deriv {z : ℂ} (hz : gaussian z ≠ 0) : HasDerivAt hazard (h₁ z) z := by
  unfold hazard
  convert (density_deriv z).div (gaussian_deriv z) hz using 1
  unfold h₁ hazard
  field_simp

lemma h₁_deriv {z : ℂ} (hz : gaussian z ≠ 0) : HasDerivAt h₁ (h₂ z) z := by
  have h := hazard_deriv hz
  convert (((hasDerivAt_id' z).neg.mul h).sub (h.pow 2)) using 1
  all_goals first | rfl | (unfold h₂; dsimp only [Pi.neg_apply]; ring)

lemma h₂_deriv {z : ℂ} (hz : gaussian z ≠ 0) : HasDerivAt h₂ (h₃ z) z := by
  have h := hazard_deriv hz
  have h' := h₁_deriv hz
  convert ((h.neg.sub ((hasDerivAt_id' z).mul h')).sub ((h.const_mul 2).mul h')) using 1
  all_goals first | rfl | (unfold h₃; ring)

lemma fourth_large : 1/20 < ‖h₃ 0‖ := by
  let c := 2 / √(2 * π)
  have hc : c ^ 2 = 2 / π := by
    unfold c
    rw [div_pow,Real.sq_sqrt (by positivity)]
    ring
  have hlo : 1/2 ≤ c^2 := by
    rw [hc,le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_lt_four]
  have hhi : c^2 ≤ 16/25 := by
    rw [hc,div_le_iff₀ Real.pi_pos]
    linarith [Real.pi_gt_d2]
  have hv : hazard 0 = (c : ℂ) := by
    simp [hazard,density,c]
    ring
  have he : h₃ 0 = ↑(c^2 * (4 - 6*c^2) : ℝ) := by
    simp only [h₃,h₂,h₁,hv]
    push_cast
    ring
  rw [he, Complex.norm_real,Real.norm_eq_abs]
  apply lt_of_lt_of_le _ (le_abs_self _)
  nlinarith [mul_nonneg (sub_nonneg.mpr hlo) (show 0 ≤ 16/25 - c^2 by linarith)]

lemma log_fourth {f : ℂ → ℂ}
    (hf : ∀ z ∈ ball (0 : ℂ) 100, HasDerivAt f (hazard z) z)
    (hn : ∀ z ∈ ball (0 : ℂ) 100, gaussian z ≠ 0) :
    iteratedDeriv 4 f 0 = h₃ 0 := by
  have he : ∀ z ∈ ball (0 : ℂ) 100, HasDerivAt (deriv f) (h₁ z) z := by
    intro z hz
    exact (hazard_deriv (hn z hz)).congr_of_eventuallyEq
      ((isOpen_ball.eventually_mem hz).mono fun w hw => (hf w hw).deriv)
  have he' : ∀ z ∈ ball (0 : ℂ) 100, HasDerivAt (deriv (deriv f)) (h₂ z) z := by
    intro z hz
    exact (h₁_deriv (hn z hz)).congr_of_eventuallyEq
      ((isOpen_ball.eventually_mem hz).mono fun w hw => (he w hw).deriv)
  have hz : (0 : ℂ) ∈ ball 0 100 := mem_ball_self (by norm_num)
  have hlast : HasDerivAt (deriv (deriv (deriv f))) (h₃ 0) 0 :=
    (h₂_deriv (hn 0 hz)).congr_of_eventuallyEq
      ((isOpen_ball.eventually_mem hz).mono fun w hw => (he' w hw).deriv)
  simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using hlast.deriv

lemma log_bound {f : ℂ → ℂ} (hf0 : f 0 = 0)
    (hf : ∀ z ∈ ball (0 : ℂ) 100, HasDerivAt f (hazard z) z)
    (hn : ∀ z ∈ ball (0 : ℂ) 100, gaussian z ≠ 0) :
    MapsTo f (ball 0 100) {z | z.re ≤ 10000} := by
  let g := fun z => gaussian z * Complex.exp (-f z)
  have hg (z : ℂ) (hz : z ∈ ball (0 : ℂ) 100) : HasDerivAt g 0 z := by
    convert (gaussian_deriv z).mul (hf z hz).neg.cexp using 1
    simp only [Pi.neg_apply, hazard]
    field_simp [hn z hz]
    ring
  have h0 : (0 : ℂ) ∈ ball 0 100 := mem_ball_self (by norm_num)
  intro z hz
  have he : g z = g 0 := isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0 : ℂ) 100).isPreconnected
    (fun w hw => (hg w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => (hg w hw).deriv) hz h0
  have he' : Complex.exp (f z) = 2 * gaussian z := by
    simp only [g,hf0,gaussian_zero,Complex.exp_zero,Complex.exp_neg] at he
    field_simp [Complex.exp_ne_zero] at he
    linear_combination -he
  change (f z).re ≤ 10000
  rw [← Real.exp_le_exp, ← Complex.norm_exp, he', norm_mul, Complex.norm_ofNat]
  have h := gaussian_bound (by norm_num : (0 : ℝ) ≤ 100) (mem_ball_zero_iff.mp hz).le
  have h' : 202 ≤ Real.exp 5000 := by linarith [Real.add_one_le_exp 5000]
  calc
    _ ≤ 202 * Real.exp 5000 := by norm_num at h; linarith
    _ ≤ Real.exp 5000 * Real.exp 5000 := mul_le_mul_of_nonneg_right h' (by positivity)
    _ = _ := by rw [← Real.exp_add]; norm_num

/-- The entire standard normal CDF has a zero strictly inside the disk of radius 100. -/
theorem gaussian_zero_exists : ∃ z : ℂ, ‖z‖ < 100 ∧ gaussian z = 0 := by
  by_contra! h
  have hn : ∀ z ∈ ball (0 : ℂ) 100, gaussian z ≠ 0 :=
    fun z hz => h z (mem_ball_zero_iff.mp hz)
  have hd : DifferentiableOn ℂ hazard (ball 0 100) :=
    fun z hz => (hazard_deriv (hn z hz)).differentiableAt.differentiableWithinAt
  obtain ⟨f,h0,hf⟩ := hd.isExactOn_ball.with_val_at 0 0
  have hfd : DifferentiableOn ℂ f (ball 0 100) :=
    fun z hz => (hf z hz).differentiableAt.differentiableWithinAt
  have hdiff : DiffContOnCl ℂ f (ball 0 75) :=
    (hfd.mono (closure_ball_subset_closedBall.trans
      (closedBall_subset_ball (by norm_num)))).diffContOnCl
  have hb : ∀ z ∈ sphere (0 : ℂ) 75, ‖f z‖ ≤ 60000 := by
    intro z hz
    have hnz : ‖z‖ = 75 := by simpa [mem_sphere] using hz
    have hu := Complex.borelCaratheodory_zero (by norm_num : (0 : ℝ) < 10000)
      hfd (log_bound h0 hf hn) (by norm_num) (z := z)
      (mem_ball_zero_iff.mpr (by linarith)) h0
    rw [hnz] at hu
    norm_num at hu
    exact hu
  have hu := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 4
    (by norm_num : (0 : ℝ) < 75) hdiff hb
  rw [log_fourth hf hn] at hu
  norm_num [Nat.factorial] at hu
  linarith [fourth_large]

end PutVerification
