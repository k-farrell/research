import PutVerification.Call

/-! A deterministic proof of the real estimate. Monotonicity of the exercise
threshold and the premium formula allow two fixed-level comparisons. -/
noncomputable section
open AmericanPut MeasureTheory Set Filter
open scoped Real
namespace PutVerification

def payoff (x : ℝ) := max (1-Real.exp (-x)) 0
def moving (k : ℝ) (b : ℝ → ℝ) (x t u : ℝ) := flat k (b (t-u)-x) u

structure Model (k : ℝ) (V P : ℝ → ℝ → ℝ) (b : ℝ → ℝ) : Prop where
  mono : MonotoneOn b (Ici 0)
  nonneg : ∀ t, 0 < t → 0 < b t
  contact : ∀ x t, 0 < t → b t ≤ x → V x t = 1 - Real.exp (-x)
  strict : ∀ x t, 0 < t → x < b t → payoff x < V x t
  occ : ∀ x t, 0 < t → IntegrableOn (moving k b x t) (Ioc 0 t) ∧
    cost k (V x) (P x) t = ∫ u in Ioc 0 t, moving k b x t u
  parity : ∀ L y t, k = Real.exp (-L) → 0 < t →
    k*callCost k L t y = 1 - Real.exp (-k*t) + P (L+y) t - (1 - Real.exp (-(L+y)))

variable {L k H A ε t s x d : ℝ} {V P : ℝ → ℝ → ℝ} {b : ℝ → ℝ}

lemma Model.nonneg_cost (m : Model k V P b) (x : ℝ) (ht : 0 < t) :
    0 ≤ cost k (V x) (P x) t := by
  rw [(m.occ x t ht).2]
  exact integral_nonneg (fun _ => flat_pos _ _ _)

lemma Model.upper (m : Model k V P b) (hk : 0 < k) (ht : 0 < t)
    (hd : 0 ≤ d) (hb : b t ≤ x+d) :
    cost k (V x) (P x) t ≤ 1+d := by
  obtain ⟨hi,he⟩ := flat_resolvent hk hd
  rw [(m.occ x t ht).2]
  have hi' : IntegrableOn (flat k d) (Ioc 0 t) := hi.mono_set Ioc_subset_Ioi_self
  refine (setIntegral_mono_on (m.occ x t ht).1 hi' measurableSet_Ioc ?_).trans ?_
  · intro u hu
    have h := m.mono (show t-u ∈ Ici 0 from sub_nonneg.mpr hu.2) ht.le
      (sub_le_self t hu.1.le)
    exact flat_mono (by linarith : b (t-u)-x ≤ d) k u
  · refine (setIntegral_mono_set hi (Eventually.of_forall (flat_pos k d))
      (Eventually.of_forall Ioc_subset_Ioi_self)).trans ?_
    rw [he]
    exact (resolvent_bounds hk hd).2.2

lemma Model.lower (m : Model k V P b) (p : Scale L k H A ε)
    (ht : H ≤ t) (hd : 0 ≤ d) (hd' : d ≤ 100000001) (hb : x+d ≤ b (t-H)) :
    1+d-2*ε ≤ cost k (V x) (P x) t := by
  have htp : 0 < t := by linarith [p.big]
  obtain ⟨hi,he⟩ := m.occ x t htp
  have hsub : Ioc 0 H ⊆ Ioc 0 t := Ioc_subset_Ioc_right ht
  rw [he]
  refine (p.trunc hd hd').trans ((setIntegral_mono_on
    ((flat_resolvent p.kp hd).1.mono_set Ioc_subset_Ioi_self)
    (hi.mono_set hsub) measurableSet_Ioc ?_).trans
    (setIntegral_mono_set hi (Eventually.of_forall (fun _ => flat_pos _ _ _)) (Eventually.of_forall hsub)))
  intro u hu
  have h := m.mono (show t-H ∈ Ici 0 from sub_nonneg.mpr ht)
    (show t-u ∈ Ici 0 from sub_nonneg.mpr (hu.2.trans ht)) (by linarith [hu.2])
  exact flat_mono (by linarith : d ≤ b (t-u)-x) k u

lemma Model.gap (m : Model k V P b) (p : Scale L k H A ε) (ht : 0 < t) (y : ℝ) :
    k*(callCost k L t y - cost k (V (L+y)) (P (L+y)) t) =
      V (L+y) t - (1-Real.exp (-(L+y))) := by
  rw [mul_sub,m.parity L y t p.rate ht,cost,mul_div_cancel₀ _ p.kp.ne']
  ring

lemma Model.bracket (m : Model k V P b) (p : Scale L k H A ε) (hs : |s| ≤ 8192)
    (ht : t = L+√(2*L)*s) :
    L+Real.log (normalCDF s)-10*ε < b (t-H) ∧
    b t < L+Real.log (normalCDF s)+10*ε := by
  let a := Real.log (normalCDF s)
  have ha : -50000000 ≤ a := by
    rw [← Real.exp_le_exp,show Real.exp a = normalCDF s from Real.exp_log (cdf_pos s)]
    exact cdf_lower hs
  have ha' : a ≤ 0 := Real.log_nonpos (cdf_pos s).le (normal_real.le_one _)
  have hp := p.ep
  have he := p.es
  have hH := p.big
  have hmin : 0 < t-H := by
    have h := p.mid hs (v := -H) (by rw [abs_neg,abs_of_pos (by linarith)])
    linarith [h.1,p.large]
  have hmax : 0 < t+H := by linarith
  constructor
  · let y := a-10*ε
    have hc := (p.call hs (v := -H) (by rw [abs_neg,abs_of_pos (by linarith)])
      (t := t-H) (by linarith) (y := y) (by dsimp [y]; rw [abs_le]; constructor <;> linarith)).1
    rw [show Real.log (normalCDF s)-y = 10*ε by unfold y a; ring] at hc
    have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (10*ε))
      (show 0 ≤ 1-ε by linarith)
    by_contra! h
    have hb : b (t-H) ≤ L+y := by unfold y a; linarith
    have hu := m.upper p.kp hmin (d := 0) (x := L+y) le_rfl (by linarith)
    have hg := m.gap p hmin y
    rw [m.contact _ _ hmin hb,sub_self] at hg
    have heq := sub_eq_zero.mp ((mul_eq_zero.mp hg).resolve_left p.kp.ne')
    nlinarith
  · let y := a+10*ε
    have hc := (p.call hs (v := H) (abs_of_pos (by linarith : 0 < H)).le
      (t := t+H) (by linarith) (y := y) (by dsimp [y]; rw [abs_le]; constructor <;> linarith)).2
    rw [show Real.log (normalCDF s)-y = -(10*ε) by unfold y a; ring,Real.exp_neg,
      ← div_eq_mul_inv] at hc
    have hu : (1+ε)/Real.exp (10*ε) < 1-2*ε := by
      rw [div_lt_iff₀ (Real.exp_pos _)]
      have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (10*ε))
        (show 0 ≤ 1-2*ε by linarith)
      nlinarith
    by_contra! h
    have hb : L+y ≤ b t := by unfold y a; linarith
    have hl := m.lower p (x := L+y) (t := t+H) (d := 0) (by linarith)
      le_rfl (by norm_num) (by simpa)
    have hg := m.gap p hmax y
    have hg' : 1-Real.exp (-(L+y)) ≤ V (L+y) (t+H) := by
      rcases le_or_gt (b (t+H)) (L+y) with hv|hv
      · exact (m.contact _ _ hmax hv).ge
      · exact (le_max_left _ _).trans (m.strict _ _ hmax hv).le
    have hk := p.kp
    nlinarith [mul_neg_of_pos_of_neg hk
      (show callCost k L (t+H) y - cost k (V (L+y)) (P (L+y)) (t+H) < 0 by linarith)]

/-- Lemma 2 in normalized variables, proved from the premium representation. -/
theorem Model.estimate (m : Model k V P b) (p : Scale L k H A ε)
    (hs : |s| ≤ 8192) (ht : t = L+√(2*L)*s) :
    0 < t ∧ t < 2*L ∧ payoff (L-10^8) < V (L-10^8) t ∧
    |cost k (V (L-10^8)) (P (L-10^8)) t - 1 - 10^8 - Real.log (normalCDF s)| ≤
      L ^ (-(1/8:ℝ)) := by
  have hh := p.big
  have ht₁ : H < t := by
    have h := p.mid hs (v := -H) (by rw [abs_neg,abs_of_pos (by linarith)])
    linarith [h.1,p.large]
  have ht₂ : t < 2*L := by
    have h := p.mid hs (v := H) (abs_of_pos (by linarith : 0 < H)).le
    linarith [h.2]
  have htp : 0 < t := by linarith
  have ha : -50000000 ≤ Real.log (normalCDF s) := by
    rw [← Real.exp_le_exp, Real.exp_log (cdf_pos s)]
    exact cdf_lower hs
  have ha' := Real.log_nonpos (cdf_pos s).le (normal_real.le_one _)
  obtain ⟨hl,hu⟩ := m.bracket p hs ht
  have hmono := m.mono (show t-H ∈ Ici 0 from sub_nonneg.mpr ht₁.le)
      htp.le (by linarith : t-H ≤ t)
  have he := p.es
  have hep := p.ep
  have hd := m.lower p (x := L-10^8) (d := 10^8+Real.log (normalCDF s)-10*ε)
    ht₁.le (by linarith) (by linarith) (by linarith)
  have hd' := m.upper p.kp htp (x := L-10^8) (d := 10^8+Real.log (normalCDF s)+10*ε)
    (by linarith) (by linarith)
  exact ⟨htp,ht₂,m.strict _ _ htp (by linarith),le_trans (abs_le.mpr
    ⟨by linarith only [hd,hep],by linarith only [hd',hep]⟩) p.final⟩

end PutVerification
