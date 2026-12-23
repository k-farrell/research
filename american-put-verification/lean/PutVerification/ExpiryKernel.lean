import PutVerification.Finite

noncomputable section
open MeasureTheory AmericanPut Filter Set Metric
open scoped Real Topology ENNReal
namespace PutVerification

def envelope (k T x : ℝ) :=
  Real.exp (x^2/(2*T) - (1-k)*x/2 + gamma k*T)

lemma kernel_far {k T x y t δ : ℝ} (ht : 0 < t) (htT : 4*t ≤ T) (hδ : 0 < δ)
    (hxy : δ ≤ |y-x|) :
    realKernel k x t y ≤
      (8*√T/δ^2) * √t * envelope k T x * realKernel k 0 T y := by
  have hT : 0 < T := by linarith
  let E := fun a u => -k*u - (y-a-(1-k)*u)^2/(4*u)
  let r := δ^2/(8*t)
  have hr : 0 < r := by unfold r;positivity
  have hd : y^2/(4*T) ≤ (y-x)^2/(8*t) + x^2/(2*T) := by
    field_simp
    nlinarith [mul_nonneg ht.le (sq_nonneg (y-2*x)),mul_nonneg
      (sub_nonneg.mpr htT) (sq_nonneg (y-x))]
  have he : E x t + r ≤ x^2/(2*T) - (1-k)*x/2 + gamma k*T + E 0 T := by
    dsimp [E,r]
    rw [expand_exponent _ _ _ ht,expand_exponent _ _ _ hT]
    have h₁ := div_le_div_of_nonneg_right (show δ^2 ≤ (y-x)^2 by
      simpa only [sq_abs] using pow_le_pow_left₀ hδ.le hxy 2) (by positivity : 0 ≤ 8*t)
    have hg : 0 ≤ gamma k := by unfold gamma; positivity
    simp only [div_eq_mul_inv,mul_inv_rev] at hd h₁ ⊢
    linarith [mul_nonneg hg ht.le]
  have hmul : Real.exp (E x t)*r ≤ envelope k T x * Real.exp (E 0 T) := by
    refine (mul_le_mul_of_nonneg_left (show r ≤ Real.exp r by
      linarith [Real.add_one_le_exp r]) (Real.exp_pos _).le).trans ?_
    rw [envelope,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    exact he
  have hp : 0 < (4*π : ℝ) := by positivity
  change Real.exp (E x t) / √(4*π*t) ≤ _ * √t * _ * (Real.exp (E 0 T) / √(4*π*T))
  rw [Real.sqrt_mul hp.le,Real.sqrt_mul hp.le]
  refine (div_le_div_of_nonneg_right ((le_div_iff₀ hr).mpr hmul) (by positivity : 0 ≤ √(4*π)*√t)).trans_eq ?_
  have hroot := Real.sq_sqrt ht.le
  unfold r
  field_simp
  rw [hroot]

lemma adjoint_mass (k y : ℝ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun x => realKernel k x t y) ∧
    (∫ x, realKernel k x t y) = Real.exp (-k*t) := by
  let a := y - (1-k)*t
  have he (x : ℝ) : realKernel k x t y = Real.exp (-k*t) * heatGaussian t (x-a) := by
    rw [kernel_heat,show y - (x + (1-k)*t) = -(x-a) by unfold a;ring, heatGaussian_neg]
  have hi := integrable_exp_mul_heatGaussian ht 0 a
  simp only [zero_mul,Real.exp_zero,one_mul] at hi
  simp_rw [he,integral_const_mul,integral_heatGaussian ht,mul_one]
  exact ⟨hi.const_mul _,trivial⟩

lemma adjoint_estimate (k : ℝ) (hk : 0 < k) {T : ℝ} (hT : 0 < T)
    {K U : Set ℝ} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → 4*t ≤ T → ∀ y : ℝ,
      (∫ x in K, realKernel k x t y) ≤ U.indicator (fun _ => (1:ℝ)) y +
        C * √t * realKernel k 0 T y := by
  obtain ⟨δ,hδ,hsub⟩ := hK.exists_thickening_subset_open hU hKU
  have hc : Continuous (envelope k T) := by unfold envelope;fun_prop
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨volume.real K * (8*√T/δ^2) * |B|,by positivity,?_⟩
  intro t ht htT y
  have hi := (adjoint_mass k y ht).1
  by_cases hy : y ∈ U
  · rw [indicator_of_mem hy]
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg (by positivity)
      (kernel_pos _ _ hT _).le))
    have h := setIntegral_le_integral hi
      (Eventually.of_forall fun x => (kernel_pos k x ht y).le) (s := K)
    rw [(adjoint_mass k y ht).2] at h
    exact h.trans (Real.exp_le_one_iff.mpr (by nlinarith))
  · rw [indicator_of_notMem hy,zero_add]
    let D := 8*√T/δ^2 * √t * |B| * realKernel k 0 T y
    have hh (x : ℝ) (hx : x ∈ K) : realKernel k x t y ≤ D := by
      have hxy : δ ≤ |y-x| := by
        rw [← Real.dist_eq]
        exact le_of_not_gt fun h => hy (hsub (mem_thickening_iff.mpr ⟨x,hx,h⟩))
      refine (kernel_far (k := k) ht htT hδ hxy).trans ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans ((hB x hx).trans (le_abs_self B))) (by positivity))
        (kernel_pos _ _ hT _).le
    refine (setIntegral_mono_on hi.integrableOn
      (integrableOn_const hK.measure_lt_top.ne) hK.measurableSet hh).trans_eq ?_
    rw [setIntegral_const,smul_eq_mul];unfold D; ring

end PutVerification
