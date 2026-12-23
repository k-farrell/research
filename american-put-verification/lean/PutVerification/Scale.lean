import PutVerification.Occupation
noncomputable section
open Metric Set Filter ProbabilityTheory MeasureTheory AmericanPut
open scoped Real Topology
namespace PutVerification

/-- The analytic estimates use H = 64 log L, A = L^(1/4) and ε = L^(-1/6). -/
structure Scale (L k H A ε : ℝ) : Prop where
  size : Real.exp (10^12) ≤ L
  rate : k = Real.exp (-L)
  large : 10^12 ≤ L
  kp : 0 < k
  ks : k ≤ 1/4
  kt : 2*k*L ≤ 1
  big : 10^12 ≤ H
  aux : 1000*H ≤ A
  root : A^2 ≤ √(2*L)
  ep : 0 < ε
  es : ε ≤ 1/100
  small : k * (100000002:ℝ)^2 ≤ ε
  tail : 16 * Real.exp (-(1/16)*H) ≤ ε
  rel : 10 / A ≤ ε * Real.exp (-50000000)
  final : 20*ε ≤ L ^ (-(1/8 : ℝ))

theorem scale_exists {L k : ℝ} (h : Real.exp (10^12) ≤ L) (hk : k = Real.exp (-L)) :
    ∃ H A ε, Scale L k H A ε := by
  let l := Real.log L
  have hL := (Real.exp_pos _).trans_le h
  have hlog : Real.exp l = L := Real.exp_log hL
  have hl : 10^12 ≤ l := by rw [← Real.exp_le_exp,hlog]; exact h
  have hbig : 10^12 ≤ L := by linarith [Real.add_one_le_exp (10^12)]
  have hex (x : ℝ) (hx : 0 ≤ x) : (x/2)^2 ≤ Real.exp x := by
    calc
      _ ≤ (Real.exp (x/2))^2 := by gcongr; linarith [Real.add_one_le_exp (x/2)]
      _ = _ := by rw [sq,← Real.exp_add,add_halves]
  have hkt : 2*k*L ≤ 1 := by
    rw [hk,Real.exp_neg, mul_comm 2, inv_mul_eq_div,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith [hex L hL.le]
  have hkp : 0 < k := hk.symm ▸ Real.exp_pos _
  have he : Real.exp (l/4)^2 = Real.exp (l/2) := by rw [sq,← Real.exp_add]; congr 1;ring
  have he' : Real.exp (l/2)^2 = L := by rw [sq, ← Real.exp_add,add_halves,hlog]
  refine ⟨64*l,Real.exp (l/4),Real.exp (-l/6),h,hk,hbig,hkp,by nlinarith,
    hkt,by linarith,?_,?_,Real.exp_pos _,?_,?_,?_,?_,?_⟩
  · nlinarith [hex (l/4) (by linarith)]
  · rw [he]; exact Real.le_sqrt_of_sq_le (by linarith)
  · rw [show -l/6 = -(l/6) by ring, Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (l/6)])
  · rw [hk,← mul_le_mul_iff_right₀ (Real.exp_pos L),← mul_assoc,← Real.exp_add,
      add_neg_cancel,Real.exp_zero,one_mul,← Real.exp_add]
    have hh : l ≤ L := by linarith [Real.add_one_le_exp l]
    nlinarith [hex (L + -l/6) (by linarith)]
  · rw [← le_div_iff₀ (Real.exp_pos _),← Real.exp_sub]
    linarith [Real.add_one_le_exp (-l/6 - -(1/16)*(64*l))]
  · rw [div_le_iff₀ (Real.exp_pos _),← Real.exp_add,← Real.exp_add]
    linarith [Real.add_one_le_exp (-l/6 + -50000000 + l/4)]
  · rw [Real.rpow_def_of_pos hL,← le_div_iff₀ (Real.exp_pos _),← Real.exp_sub]
    change 20 ≤ Real.exp (l * -(1/8) - -l/6)
    linarith [Real.add_one_le_exp (l * -(1/8) - -l/6)]

variable {L k H A ε : ℝ}

lemma Scale.mid (p : Scale L k H A ε) {s v : ℝ} (hs : |s| ≤ 8192) (hv : |v| ≤ H) :
    L/2 ≤ L + √(2*L)*s + v ∧ L + √(2*L)*s + v ≤ 2*L := by
  have h := p.large
  have h0 : 0 < L := by linarith
  have hsq := Real.sq_sqrt (show 0 ≤ 2*L by positivity)
  have hlo := (scale_bounds h).1
  have ha := p.aux
  have hb := p.big
  have hc := p.root
  have hr : H ≤ √(2*L) := by nlinarith
  have ht := mul_le_mul_of_nonneg_left (abs_le.mp hs).2 (Real.sqrt_nonneg (2*L))
  have hu := mul_le_mul_of_nonneg_left (abs_le.mp hs).1 (Real.sqrt_nonneg (2*L))
  obtain ⟨h₁,h₂⟩ := abs_le.mp hv
  constructor <;> nlinarith

lemma Scale.trunc (p : Scale L k H A ε) {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 100000001) :
    1+d-2*ε ≤ ∫ u in Ioc 0 H, flat k d u := by
  have hh := p.big
  obtain ⟨hi,he⟩ := flat_resolvent p.kp hd
  have hlo := (resolvent_bounds p.kp hd).2.1
  have ht := hi.mono_set (Ioi_subset_Ioi (by linarith : 0 ≤ H))
  have htail : (∫ u in Ioi H, flat k d u) ≤ ε := by
    refine (setIntegral_mono_on ht (integrableOn_exp_mul_Ioi (by norm_num : -(1/16:ℝ) < 0) H)
      measurableSet_Ioi (fun u hu => flat_tail hd' p.kp p.ks (by linarith [show H < u from hu]))).trans ?_
    rw [integral_exp_mul_Ioi (by norm_num : -(1/16:ℝ) < 0)]
    linarith [p.tail]
  have hs := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith : 0 ≤ 1+d) (by linarith : 1+d ≤ 100000002) 2) p.kp.le).trans p.small
  rw [splitIntegral (by linarith : 0 ≤ H) (hi.mono_set Ioc_subset_Ioi_self) ht] at he
  linarith
end PutVerification
