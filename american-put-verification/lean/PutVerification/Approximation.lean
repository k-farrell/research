module

public import PutVerification.Holomorphic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The implication leading to (11). Fix x and regard the real prices A, P as
functions of normalized time. The probabilistic inputs and existence of the
positive excess measure are explicit hypotheses of the final theorem. -/

@[expose] public section
noncomputable section
open MeasureTheory Metric
open scoped Real

namespace PutVerification

def cost (k : ℝ) (A P : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 - Real.exp (-k * t) + P t - A t) / k

/-- At the chosen spot, the positive excess measure prices the premium,
with the factor k removed. Integrability is part of the hypothesis. -/
def PricesPremium (η : Measure ℝ) (k x L : ℝ) (A P : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, InWindow L t → Integrable (realKernel k x t) η ∧
    k * (∫ y, realKernel k x t y ∂η) = A t - P t

lemma premium_identity {η : Measure ℝ} {k x L t : ℝ} {A P : ℝ → ℝ}
    (hk : 0 < k) (he : PricesPremium η k x L A P) (ht : InWindow L t) :
    (1 - Real.exp (-k * t)) / k - (∫ y, realKernel k x t y ∂η) = cost k A P t := by
  unfold cost
  field_simp
  linarith [(he t ht).2]

lemma window_bound {η : Measure ℝ} {k x L : ℝ} {A P : ℝ → ℝ}
    (hk : 0 < k) (hL : 10^12 ≤ L) (he : PricesPremium η k x L A P)
    (hcost : ∀ t, InWindow L t → 0 ≤ cost k A P t) :
    WindowBound η k x L := by
  intro t ht
  refine ⟨(he t ht).1, ?_⟩
  have h : (1 - Real.exp (-k * t)) / k ≤ t := by
    rw [div_le_iff₀ hk]
    linarith [Real.add_one_le_exp (-k * t)]
  linarith [premium_identity hk he ht, hcost t ht, (time_bounds hL ht).2]

/-- The exponential has derivative of norm at most one on the left half-plane. -/
lemma discount_bound {k : ℝ} (hk : 0 < k) {w : ℂ} (hw : 0 ≤ w.re) :
    ‖(1 - Complex.exp (-↑k * w)) / (k : ℂ)‖ ≤ ‖w‖ := by
  have hc : Convex ℝ {z : ℂ | z.re ≤ 0} := convex_halfSpace_le Complex.reLm.isLinear 0
  have hz : -↑k * w ∈ {z : ℂ | z.re ≤ 0} := by
    change (-↑k * w : ℂ).re ≤ 0
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im,
      Complex.ofReal_im, neg_zero, zero_mul, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le) hw
  have hh : ‖Complex.exp 0 - Complex.exp (-↑k * w)‖ ≤ 1 * ‖0 - (-↑k * w)‖ :=
    hc.norm_image_sub_le_of_norm_deriv_le (f := Complex.exp)
      (fun _ _ => Complex.differentiableAt_exp)
      (fun z h => by rw [Complex.deriv_exp, Complex.norm_exp]; exact Real.exp_le_one_iff.mpr h)
      hz (by simp)
  rw [norm_div, Complex.norm_of_nonneg hk.le, div_le_iff₀ hk, mul_comm ‖w‖ k]
  simpa only [Complex.exp_zero, zero_sub, norm_neg, norm_mul,
    Complex.norm_of_nonneg hk.le, one_mul] using hh

def approx (η : Measure ℝ) (k x L : ℝ) (s : ℂ) : ℂ :=
  (1 - Complex.exp (-↑k * timeAt L s)) / (k : ℂ) -
    (∫ y, complexKernel k x (timeAt L s) y ∂η) - ↑(1 + 10^8 : ℝ)

lemma approx_holomorphic {η : Measure ℝ} {k x L : ℝ}
    (hk : 0 < k) (hk' : k ≤ 1) (hL : 10^12 ≤ L) (hb : WindowBound η k x L) :
    DifferentiableOn ℂ (approx η k x L) (ball 0 5200) := by
  have ht : InWindow L (L + 8192 * √(2 * L)) := by
    unfold InWindow
    rw [add_sub_cancel_left, abs_of_nonneg (by positivity)]
  have hp := price_holomorphic hk.le hk' hL (hb _ ht).1
  unfold approx
  exact ((show DifferentiableOn ℂ
    (fun s => (1 - Complex.exp (-↑k * timeAt L s)) / (k : ℂ)) (ball 0 5200) by
      unfold timeAt
      fun_prop).sub hp).sub_const _

lemma approx_disk_bound {η : Measure ℝ} {k x L : ℝ}
    (hk : 0 < k) (hk' : k ≤ 1) (hL : 10^12 ≤ L) (hb : WindowBound η k x L)
    {s : ℂ} (hs : ‖s‖ ≤ 5200) :
    ‖approx η k x L s‖ ≤ L * Real.exp (2 * 10^8) := by
  obtain ⟨hx, hw, _, _⟩ := disk_geometry hL hs
  have hd := (discount_bound hk (w := timeAt L s) (by linarith)).trans hw
  have hp := (disk_price_bound hk.le hk' hL hb hs).2
  have hl : 0 ≤ L := by linarith
  have h1 : 1 ≤ Real.exp (4 * 5200 ^ 2) :=
    Real.one_le_exp_iff.mpr (by positivity)
  have h7 : 7 * Real.exp (4 * 5200 ^ 2) ≤ Real.exp (2 * 10^8) := by
    have he : 7 ≤ Real.exp (2 * 10^8 - 4 * 5200 ^ 2) := by
      linarith [Real.add_one_le_exp (2 * 10^8 - 4 * 5200 ^ 2)]
    have h := mul_le_mul_of_nonneg_right he (Real.exp_pos (4 * 5200 ^ 2)).le
    rwa [← Real.exp_add, sub_add_cancel] at h
  unfold approx
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + 10^8)]
  refine (add_le_add_left (norm_sub_le _ _) _).trans ?_
  have hconst : 1 + 10^8 ≤ L := by linarith only [hL]
  have hmul : L ≤ L * Real.exp (4 * 5200 ^ 2) := le_mul_of_one_le_right hl h1
  calc
    _ ≤ 2 * L + 4 * L * Real.exp (4 * 5200 ^ 2) + L :=
      add_le_add (add_le_add hd hp) hconst
    _ ≤ L * (7 * Real.exp (4 * 5200 ^ 2)) := by linarith only [hmul]
    _ ≤ _ := mul_le_mul_of_nonneg_left h7 hl


/-- Real restriction of the complex approximation. -/
lemma approx_on_real {η : Measure ℝ} {k x L : ℝ} {A P : ℝ → ℝ}
    (hk : 0 < k) (hL : 10^12 ≤ L) (he : PricesPremium η k x L A P)
    {s : ℝ} (hs : |s| ≤ 8192) :
    approx η k x L (s : ℂ) =
      ↑(cost k A P (L + √(2 * L) * s) - 1 - 10^8 : ℝ) := by
  let t := L + √(2 * L) * s
  have ht : InWindow L t := by
    unfold InWindow
    dsimp [t]
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
      mul_comm (√(2 * L))]
    exact mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)
  have ht' : 0 < t := (show 0 < L / 2 by linarith).trans_le (time_bounds hL ht).1
  have htime : timeAt L ↑s = ↑t := by simp [timeAt, t]
  have hprice : (∫ y, complexKernel k x (t : ℂ) y ∂η) =
      ↑(∫ y, realKernel k x t y ∂η) := by
    simp_rw [fun y => kernel_on_real k x y ht']
    exact integral_complex_ofReal
  unfold approx
  rw [htime, hprice, ← premium_identity hk he ht]
  simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_exp,
    Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_add]
  ring

/-- Section 3, conclusion (11). A, P are the two real prices at x and Φ is the
real target CDF. Only its appearance in the real approximation is used here.
This is a conditional step, not the non-representation theorem. -/
theorem approximation_from_premium {η : Measure ℝ} {k x L : ℝ} {A P Φ : ℝ → ℝ}
    (hk : k = Real.exp (-L)) (hsize : Real.exp (10^12) ≤ L)
    (he : PricesPremium η k x L A P)
    (hcost : ∀ t, InWindow L t → 0 ≤ cost k A P t)
    (hreal : ∀ s : ℝ, |s| ≤ 8192 →
      |cost k A P (L + √(2 * L) * s) - 1 - 10^8 - Real.log (Φ s)| ≤
        L ^ (-(1 / 8 : ℝ))) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 5200) ∧
      (∀ s : ℂ, ‖s‖ ≤ 5120 → ‖F s‖ ≤ L * Real.exp (2 * 10^8)) ∧
      (∀ s : ℝ, |s| ≤ 4096 → ‖F s - ↑(Real.log (Φ s))‖ ≤ L ^ (-(1 / 8 : ℝ))) := by
  have hL : 10^12 ≤ L := by linarith [Real.add_one_le_exp (10^12)]
  have hk0 : 0 < k := hk.symm ▸ Real.exp_pos _
  have hk1 : k ≤ 1 := by rw [hk, Real.exp_le_one_iff]; linarith
  have hb := window_bound hk0 hL he hcost
  refine ⟨approx η k x L, approx_holomorphic hk0 hk1 hL hb,
    fun s hs => approx_disk_bound hk0 hk1 hL hb (s := s) (by linarith), ?_⟩
  intro s hs
  have hs' : |s| ≤ 8192 := by linarith
  rw [approx_on_real hk0 hL he hs', ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact hreal s hs'

end PutVerification
