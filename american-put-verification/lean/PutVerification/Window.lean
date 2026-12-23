module

public import PutVerification.Kernel

/-! The real time window and the closed disk used between (9) and (11).
We use L ≥ 10^12, a weaker condition than the manuscript's L ≥ exp(10^12). -/

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Real

namespace PutVerification

def timeAt (L : ℝ) (s : ℂ) : ℂ := ↑L + ↑(√(2 * L)) * s

def InWindow (L t : ℝ) : Prop := |t - L| ≤ 8192 * √(2 * L)

lemma scale_bounds {L : ℝ} (hL : 10^12 ≤ L) :
    100000 ≤ √(2 * L) ∧ 8192 * √(2 * L) ≤ L / 2 := by
  have h0 : 0 < L := by linarith
  have hsq := Real.sq_sqrt (show 0 ≤ 2 * L by positivity)
  have hpos := Real.sqrt_nonneg (2 * L)
  have hlo : 100000 ≤ √(2 * L) := by nlinarith
  exact ⟨hlo, by nlinarith⟩

lemma time_bounds {L t : ℝ} (hL : 10^12 ≤ L) (ht : InWindow L t) :
    L / 2 ≤ t ∧ t ≤ 2 * L := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp ht
  have := (scale_bounds hL).2
  constructor <;> linarith

/-- Each comparison time lies in the original real window. -/
theorem disk_geometry {L : ℝ} (hL : 10^12 ≤ L) {s : ℂ} (hs : ‖s‖ ≤ 5200) :
    let w := timeAt L s
    L / 2 ≤ w.re ∧ ‖w‖ ≤ 2 * L ∧ w.im ^ 2 / w.re ≤ 4 * 5200 ^ 2 ∧
      InWindow L (comparisonTime w) := by
  let w := timeAt L s
  have h0 : 0 < L := by linarith
  have hr := Real.sqrt_nonneg (2 * L)
  obtain ⟨hlo,hhi⟩ := scale_bounds hL
  have hd : ‖w - ↑L‖ ≤ 5200 * √(2 * L) := by
    dsimp [w, timeAt]
    rw [add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg hr, mul_comm]
    exact mul_le_mul_of_nonneg_right hs hr
  have hr' : |w.re - L| ≤ 5200 * √(2 * L) := by
    simpa using (Complex.abs_re_le_norm (w - ↑L)).trans hd
  have hi' : |w.im| ≤ 5200 * √(2 * L) := by
    simpa using (Complex.abs_im_le_norm (w - ↑L)).trans hd
  obtain ⟨ha,hb⟩ := abs_le.mp hr'
  have hx : L / 2 ≤ w.re := by linarith
  have hx' : 0 < w.re := by linarith
  have hn : ‖w‖ ≤ 2 * L := by
    have hu := norm_sub_le (w - ↑L) (-(↑L : ℂ))
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg, Complex.norm_of_nonneg h0.le] at hu
    linarith
  have hshift : w.im ^ 2 / w.re ≤ 4 * 5200 ^ 2 := by
    apply (div_le_iff₀ hx').2
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hi' 2
    rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)] at hsq
    linarith
  have hp : 0 ≤ w.im ^ 2 / w.re := by positivity
  refine ⟨hx, hn, hshift, ?_⟩
  change |w.re + w.im ^ 2 / w.re - L| ≤ 8192 * √(2 * L)
  rw [abs_le]
  constructor <;> linarith

lemma factor_bounds {k L : ℝ} (hk : 0 ≤ k) (hk' : k ≤ 1) (hL : 10^12 ≤ L)
    {s : ℂ} (hs : ‖s‖ ≤ 5200) :
    0 ≤ factor k (timeAt L s) ∧
    factor k (timeAt L s) ≤ 2 * Real.exp (4 * 5200 ^ 2) := by
  let w := timeAt L s
  obtain ⟨hx, _, hshift, ht⟩ := disk_geometry hL hs
  have hw : 0 < w.re := by change 0 < (timeAt L s).re; linarith
  have hnorm := Complex.re_le_norm w
  have hn : 0 < ‖w‖ := hw.trans_le hnorm
  have ht' : comparisonTime w ≤ 2 * L := (time_bounds hL ht).2
  have hroot : √(comparisonTime w / ‖w‖) ≤ 2 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, (div_le_iff₀ hn).mpr ?_⟩
    change L / 2 ≤ w.re at hx
    linarith
  have hg : gamma k ≤ 1 := by unfold gamma; nlinarith
  have hpow : gamma k * (w.im ^ 2 / w.re) ≤ 4 * 5200 ^ 2 :=
    (mul_le_of_le_one_left (by positivity) hg).trans hshift
  unfold factor
  exact ⟨by positivity, mul_le_mul hroot (Real.exp_le_exp.mpr hpow)
    (Real.exp_pos _).le (by norm_num)⟩

/-- Equation (9)'s upper bound, with explicit real integrability. -/
def WindowBound (η : Measure ℝ) (k x L : ℝ) : Prop :=
  ∀ t : ℝ, InWindow L t →
    Integrable (realKernel k x t) η ∧ (∫ y, realKernel k x t y ∂η) ≤ 2 * L

/-- The Section 3 estimate on the *whole* complex disk, from the real price bound. -/
theorem disk_price_bound {η : Measure ℝ} {k x L : ℝ}
    (hk : 0 ≤ k) (hk' : k ≤ 1) (hL : 10^12 ≤ L) (hb : WindowBound η k x L)
    {s : ℂ} (hs : ‖s‖ ≤ 5200) :
    Integrable (complexKernel k x (timeAt L s)) η ∧
    ‖∫ y, complexKernel k x (timeAt L s) y ∂η‖ ≤ 4 * L * Real.exp (4 * 5200 ^ 2) := by
  obtain ⟨hx, _, _, ht⟩ := disk_geometry hL hs
  obtain ⟨hi, hp⟩ := hb _ ht
  obtain ⟨hfac, hfac'⟩ := factor_bounds hk hk' hL hs
  obtain ⟨hint, hnorm⟩ := price_comparison η k x (w := timeAt L s) (by linarith) hi
  refine ⟨hint, hnorm.trans ?_⟩
  calc
    _ ≤ factor k (timeAt L s) * (2 * L) := mul_le_mul_of_nonneg_left hp hfac
    _ ≤ (2 * Real.exp (4 * 5200 ^ 2)) * (2 * L) :=
      mul_le_mul_of_nonneg_right hfac' (by linarith)
    _ = _ := by ring

end PutVerification
