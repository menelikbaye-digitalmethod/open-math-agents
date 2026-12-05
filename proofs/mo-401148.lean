import OMAStatements.S_mo_401148
import Mathlib

namespace OMA.P_mo_401148

open Real intervalIntegral Set MeasureTheory

noncomputable section

def dl (c : ℝ) : ℝ := 1 / (2 * (1 + c ^ 2))
def g (c x : ℝ) : ℝ := arctan (c * x) / (2 * c) + (3 * x - x ^ 3) / 2 - dl c * x ^ 3 / 3
def g1 (c x : ℝ) : ℝ := 1 / (2 * (1 + (c * x) ^ 2)) + (3 - 3 * x ^ 2) / 2 - dl c * x ^ 2
def k (c x : ℝ) : ℝ := c ^ 2 / (1 + (c * x) ^ 2) ^ 2 + 3 + 2 * dl c
def g2 (c x : ℝ) : ℝ := -(x * k c x)
def q0 (c x : ℝ) : ℝ := x * k c x / g c x

lemma arctan_le (y : ℝ) (hy : 0 ≤ y) : arctan y ≤ y := by
  have h := Real.le_tan (arctan_nonneg.mpr hy) (arctan_lt_pi_div_two y)
  rwa [tan_arctan] at h

lemma dl_pos (c : ℝ) : 0 < dl c := by unfold dl; positivity

lemma dl_le (c : ℝ) : dl c ≤ 1 / 2 := by
  unfold dl
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg c]

lemma hg (c : ℝ) (hc : 0 < c) (x : ℝ) : HasDerivAt (g c) (g1 c x) x := by
  have h1 : HasDerivAt (fun y : ℝ => c * y) c x := by
    simpa using (hasDerivAt_id x).const_mul c
  have h2 := (h1.arctan).div_const (2 * c)
  have h3 : HasDerivAt (fun y : ℝ => (3 * y - y ^ 3) / 2) ((3 - 3 * x ^ 2) / 2) x :=
    ((((hasDerivAt_id x).const_mul 3).sub (hasDerivAt_pow 3 x)).div_const 2).congr_deriv
      (by simp)
  have h4 : HasDerivAt (fun y : ℝ => dl c * y ^ 3 / 3) (dl c * x ^ 2) x :=
    (((hasDerivAt_pow 3 x).const_mul (dl c)).div_const 3).congr_deriv (by simp; ring)
  have h5 : HasDerivAt (g c) _ x := (h2.add h3).sub h4
  refine h5.congr_deriv ?_
  unfold g1
  field_simp

lemma hg1 (c : ℝ) (x : ℝ) : HasDerivAt (g1 c) (g2 c x) x := by
  have h1 : HasDerivAt (fun y : ℝ => 2 * (1 + (c * y) ^ 2)) (4 * c ^ 2 * x) x :=
    (((((hasDerivAt_id x).const_mul c).pow 2).const_add 1).const_mul 2).congr_deriv
      (by simp; ring)
  have hne : (2 * (1 + (c * x) ^ 2)) ≠ 0 := by positivity
  have h2 := (hasDerivAt_const x (1 : ℝ)).div h1 hne
  have h3 : HasDerivAt (fun y : ℝ => (3 - 3 * y ^ 2) / 2) (-(3 * x)) x :=
    ((((hasDerivAt_pow 2 x).const_mul 3).const_sub 3).div_const 2).congr_deriv
      (by simp; ring)
  have h4 : HasDerivAt (fun y : ℝ => dl c * y ^ 2) (2 * dl c * x) x :=
    ((hasDerivAt_pow 2 x).const_mul (dl c)).congr_deriv (by simp; ring)
  have h5 : HasDerivAt (g1 c) _ x := (h2.add h3).sub h4
  refine h5.congr_deriv ?_
  unfold g2 k
  field_simp
  ring

lemma g_zero (c : ℝ) : g c 0 = 0 := by simp [g]

lemma g1_one (c : ℝ) : g1 c 1 = 0 := by
  unfold g1 dl
  simp

lemma g1_zero (c : ℝ) : g1 c 0 = 2 := by
  unfold g1
  norm_num

lemma g_bounds (c : ℝ) (hc : 0 < c) (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    5 / 6 * x ≤ g c x ∧ g c x ≤ 2 * x := by
  have ha0 : 0 ≤ arctan (c * x) / (2 * c) :=
    div_nonneg (arctan_nonneg.mpr (by positivity)) (by positivity)
  have ha1 : arctan (c * x) / (2 * c) ≤ x / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have := arctan_le (c * x) (by positivity)
    linarith
  have hx3 : x ^ 3 ≤ x := by nlinarith [mul_nonneg h0 h0, mul_nonneg h0 (sub_nonneg.mpr h1)]
  have hx30 : 0 ≤ x ^ 3 := by positivity
  have hd := dl_pos c
  have hd' := dl_le c
  have e1 : dl c * x ^ 3 ≤ 1 / 2 * x := by
    calc dl c * x ^ 3 ≤ 1 / 2 * x ^ 3 := by nlinarith
      _ ≤ 1 / 2 * x := by linarith
  have e2 : 0 ≤ dl c * x ^ 3 := by positivity
  unfold g
  constructor <;> linarith

lemma k_ge (c x : ℝ) : 3 ≤ k c x := by
  unfold k
  have := dl_pos c
  have : 0 ≤ c ^ 2 / (1 + (c * x) ^ 2) ^ 2 := by positivity
  linarith

lemma k_ge' (c x : ℝ) (hc : 0 < c) (h0 : 0 ≤ x) :
    c ^ 2 / (1 + c * x) ^ 4 ≤ k c x := by
  unfold k
  have := dl_pos c
  have h : c ^ 2 / (1 + c * x) ^ 4 ≤ c ^ 2 / (1 + (c * x) ^ 2) ^ 2 := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have : 0 ≤ c * x := by positivity
    nlinarith [sq_nonneg (c * x), mul_nonneg this (sq_nonneg (c * x)), mul_nonneg this this]
  linarith

lemma k_le (c x : ℝ) : k c x ≤ c ^ 2 + 4 := by
  unfold k
  have := dl_le c
  have h : c ^ 2 / (1 + (c * x) ^ 2) ^ 2 ≤ c ^ 2 := by
    apply div_le_self (by positivity)
    nlinarith [sq_nonneg (c * x)]
  linarith

lemma q0_mul_g (c : ℝ) (hc : 0 < c) (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    q0 c x * g c x = x * k c x := by
  rcases eq_or_lt_of_le h0 with h | h
  · subst h; simp [g_zero]
  · have := (g_bounds c hc x h0 h1).1
    have hg0 : g c x ≠ 0 := by intro h'; rw [h'] at this; linarith
    unfold q0; field_simp

lemma cont_g (c : ℝ) (hc : 0 < c) : Continuous (g c) :=
  continuous_iff_continuousAt.mpr fun x => (hg c hc x).continuousAt

lemma cont_k (c : ℝ) : Continuous (k c) := by
  show Continuous (fun x => c ^ 2 / (1 + (c * x) ^ 2) ^ 2 + 3 + 2 * dl c)
  exact ((continuous_const.div (by fun_prop) (fun x => by positivity)).add
    continuous_const).add continuous_const

theorem aux (C : ℝ) (hC : ∀ (q f f' f'' : ℝ → ℝ) (lam : ℝ),
    (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ q x) →
    IntervalIntegrable q MeasureTheory.volume 0 1 →
    (∫ x in (0 : ℝ)..1, q x) = 1 →
    0 < lam →
    (∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f (f' x) (Set.Icc 0 1) x) →
    (∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f' (f'' x) (Set.Icc 0 1) x) →
    (∀ x ∈ Set.Icc (0 : ℝ) 1, lam * f'' x + q x * f x = 0) →
    f 0 = 0 →
    (∫ x in (0 : ℝ)..1, x * f x * q x) = lam * f 1 →
    (∫ x in (0 : ℝ)..1, f x ^ 2 * q x) = 1 →
    ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ C) : False := by
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = 100 * (C ^ 2 + 1) := ⟨_, rfl⟩
  have hc1 : 1 ≤ c := by nlinarith [sq_nonneg C]
  have hc : 0 < c := by linarith
  have hq0nn : ∀ x ∈ Icc (0:ℝ) 1, 0 ≤ q0 c x := by
    intro x hx
    unfold q0
    exact div_nonneg (mul_nonneg hx.1 (by linarith [k_ge c x]))
      (by linarith [(g_bounds c hc x hx.1 hx.2).1, hx.1])
  have hq0le : ∀ x ∈ Ioc (0:ℝ) 1, q0 c x ≤ 6 / 5 * (c ^ 2 + 4) := by
    intro x hx
    have hb := (g_bounds c hc x hx.1.le hx.2).1
    unfold q0
    rw [div_le_iff₀ (by linarith [hx.1])]
    nlinarith [mul_le_mul_of_nonneg_left (k_le c x) hx.1.le,
      mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ c ^ 2 + 4)]
  have hq0lb : ∀ x ∈ Ioo (0:ℝ) 1, c ^ 2 / (2 * (1 + c * x) ^ 4) ≤ q0 c x := by
    intro x hx
    have hb := (g_bounds c hc x hx.1.le hx.2.le)
    have hk := k_ge' c x hc hx.1.le
    unfold q0
    rw [le_div_iff₀ (by linarith [hx.1])]
    have hpos : 0 ≤ c ^ 2 / (1 + c * x) ^ 4 := by
      have : 0 < 1 + c * x := by nlinarith [hx.1]
      positivity
    have e : c ^ 2 / (2 * (1 + c * x) ^ 4) = c ^ 2 / (1 + c * x) ^ 4 / 2 := by
      rw [div_div, mul_comm]
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hb.2 hpos, mul_le_mul_of_nonneg_left hk hx.1.le]
  have hmeas : Measurable (q0 c) := by
    show Measurable (fun x => x * k c x / g c x)
    exact (measurable_id.mul (cont_k c).measurable).div (cont_g c hc).measurable
  have hq0int : IntervalIntegrable (q0 c) volume 0 1 := by
    refine (intervalIntegrable_const (c := 6 / 5 * (c ^ 2 + 4)) :
      IntervalIntegrable (fun _ => _) volume 0 1).mono_fun' hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_uIoc).mpr (Filter.Eventually.of_forall fun x hx => ?_)
    rw [uIoc_of_le zero_le_one] at hx
    show ‖q0 c x‖ ≤ 6 / 5 * (c ^ 2 + 4)
    rw [Real.norm_eq_abs, abs_of_nonneg (hq0nn x ⟨hx.1.le, hx.2⟩)]
    exact hq0le x hx
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ∫ x in (0:ℝ)..1, q0 c x := ⟨_, rfl⟩
  have hIlb : c / 12 ≤ I := by
    have hF : ∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt (fun y : ℝ => -c / (6 * (1 + c * y) ^ 3))
        (c ^ 2 / (2 * (1 + c * x) ^ 4)) x := by
      intro x hx
      rw [uIcc_of_le zero_le_one] at hx
      have hp : 0 < 1 + c * x := by nlinarith [hx.1]
      have h1 : HasDerivAt (fun y : ℝ => 6 * (1 + c * y) ^ 3) (18 * c * (1 + c * x) ^ 2) x :=
        (((((hasDerivAt_id x).const_mul c).const_add 1).pow 3).const_mul 6).congr_deriv
          (by simp; ring)
      have h2 := (hasDerivAt_const x (-c)).div h1 (by positivity)
      refine h2.congr_deriv ?_
      field_simp
      ring
    have hint2 : IntervalIntegrable (fun x : ℝ => c ^ 2 / (2 * (1 + c * x) ^ 4)) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      refine ContinuousOn.div continuousOn_const (by fun_prop) (fun x hx => ?_)
      rw [uIcc_of_le zero_le_one] at hx
      have hp : 0 < 1 + c * x := by nlinarith [hx.1]
      positivity
    have h1 := integral_mono_on_of_le_Ioo zero_le_one hint2 hq0int hq0lb
    rw [integral_eq_sub_of_hasDerivAt hF hint2, ← hI] at h1
    have e : -c / (6 * (1 + c * 1) ^ 3) - -c / (6 * (1 + c * 0) ^ 3)
        = c / 6 * (1 - 1 / (1 + c) ^ 3) := by
      field_simp
      ring
    rw [e] at h1
    have ht : 1 / (1 + c) ^ 3 ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by linarith : (2:ℝ) ≤ 1 + c) 3]
    nlinarith [mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ c / 6)]
  have hIpos : 0 < I := by linarith
  have hcN : Continuous (fun x => g c x * (x * k c x)) :=
    (cont_g c hc).mul (continuous_id.mul (cont_k c))
  obtain ⟨N0, hN0⟩ : ∃ N0 : ℝ, N0 = ∫ x in (0:ℝ)..1, g c x * (x * k c x) := ⟨_, rfl⟩
  have hN0pos : 0 < N0 := by
    rw [hN0]
    apply intervalIntegral_pos_of_pos_on (hcN.intervalIntegrable 0 1) _ zero_lt_one
    intro x hx
    have h1 := (g_bounds c hc x hx.1.le hx.2.le).1
    have h2 := k_ge c x
    have h3 : 0 < g c x := by linarith [hx.1]
    have h4 : 0 < x * k c x := mul_pos hx.1 (by linarith)
    positivity
  have hN0le : N0 ≤ 4 := by
    have hd : ∀ x ∈ uIcc (0:ℝ) 1, HasDerivAt (fun y => -2 * g1 c y) (2 * (x * k c x)) x := by
      intro x _
      exact ((hg1 c x).const_mul (-2)).congr_deriv (by unfold g2; ring)
    have hi : IntervalIntegrable (fun x => 2 * (x * k c x)) volume 0 1 :=
      (continuous_const.mul (continuous_id.mul (cont_k c))).intervalIntegrable 0 1
    have hle : ∀ x ∈ Icc (0:ℝ) 1, g c x * (x * k c x) ≤ 2 * (x * k c x) := by
      intro x hx
      have h1 := (g_bounds c hc x hx.1 hx.2).2
      have h2 : 0 ≤ x * k c x := mul_nonneg hx.1 (by linarith [k_ge c x])
      exact mul_le_mul_of_nonneg_right (by linarith [hx.2]) h2
    have h1 := integral_mono_on zero_le_one (hcN.intervalIntegrable 0 1) hi hle
    rw [integral_eq_sub_of_hasDerivAt hd hi, g1_one, g1_zero, ← hN0] at h1
    linarith
  have hg1v : 5 / 6 ≤ g c 1 := by
    have := (g_bounds c hc 1 zero_le_one le_rfl).1
    linarith
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = N0 / I := ⟨_, rfl⟩
  have hNpos : 0 < N := by rw [hN]; exact div_pos hN0pos hIpos
  have hNI : N * I = N0 := by rw [hN]; exact div_mul_cancel₀ _ hIpos.ne'
  have hs : 0 < √N := Real.sqrt_pos.mpr hNpos
  have hint1 : (∫ x in (0:ℝ)..1, x * (g c x / √N) * (q0 c x / I)) = 1 / I * (g c 1 / √N) := by
    have e : EqOn (fun x => x * (g c x / √N) * (q0 c x / I))
        (fun x => x * (x * k c x) / (√N * I)) (uIcc 0 1) := by
      intro x hx
      rw [uIcc_of_le zero_le_one] at hx
      have := q0_mul_g c hc x hx.1 hx.2
      show x * (g c x / √N) * (q0 c x / I) = x * (x * k c x) / (√N * I)
      rw [← this]
      field_simp
    rw [integral_congr e, intervalIntegral.integral_div]
    have hd : ∀ x ∈ uIcc (0:ℝ) 1,
        HasDerivAt (fun y => g c y - y * g1 c y) (x * (x * k c x)) x := by
      intro x _
      exact ((hg c hc x).sub ((hasDerivAt_id x).mul (hg1 c x))).congr_deriv
        (by unfold g2; simp)
    rw [integral_eq_sub_of_hasDerivAt hd
      ((continuous_id.mul (continuous_id.mul (cont_k c))).intervalIntegrable 0 1),
      g1_one, g_zero]
    field_simp
    ring
  have hint2 : (∫ x in (0:ℝ)..1, (g c x / √N) ^ 2 * (q0 c x / I)) = 1 := by
    have e : EqOn (fun x => (g c x / √N) ^ 2 * (q0 c x / I))
        (fun x => g c x * (x * k c x) / N0) (uIcc 0 1) := by
      intro x hx
      rw [uIcc_of_le zero_le_one] at hx
      have := q0_mul_g c hc x hx.1 hx.2
      show (g c x / √N) ^ 2 * (q0 c x / I) = g c x * (x * k c x) / N0
      rw [div_pow, Real.sq_sqrt hNpos.le, ← this, ← hNI]
      field_simp
    rw [integral_congr e, intervalIntegral.integral_div, ← hN0, div_self hN0pos.ne']
  have key := hC (fun x => q0 c x / I) (fun x => g c x / √N) (fun x => g1 c x / √N)
    (fun x => g2 c x / √N) (1 / I)
    (fun x hx => div_nonneg (hq0nn x hx) hIpos.le)
    (hq0int.div_const I)
    (by rw [intervalIntegral.integral_div, ← hI, div_self hIpos.ne'])
    (by positivity)
    (fun x _ => ((hg c hc x).div_const _).hasDerivWithinAt)
    (fun x _ => ((hg1 c x).div_const _).hasDerivWithinAt)
    (fun x hx => by
      have := q0_mul_g c hc x hx.1 hx.2
      show 1 / I * (g2 c x / √N) + q0 c x / I * (g c x / √N) = 0
      unfold g2
      field_simp
      linarith)
    (by simp [g_zero])
    hint1 hint2 1 ⟨zero_le_one, le_rfl⟩
  have h1 : (g c 1) ^ 2 ≤ C ^ 2 * N := by
    have h2 := sq_le_sq' (abs_le.mp key).1 (abs_le.mp key).2
    rw [div_pow, Real.sq_sqrt hNpos.le, div_le_iff₀ hNpos] at h2
    exact h2
  have h4 : (g c 1) ^ 2 * I ≤ C ^ 2 * N0 := by
    rw [← hNI]
    nlinarith [mul_le_mul_of_nonneg_right h1 hIpos.le]
  have h5 : 25 / 36 ≤ (g c 1) ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h5 hIpos.le,
    mul_le_mul_of_nonneg_left hN0le (sq_nonneg C), sq_nonneg C]

end

end OMA.P_mo_401148

theorem OMA.solution : type_of% @OMA.S_mo_401148.main :=
  fun ⟨C, hC⟩ => OMA.P_mo_401148.aux C hC
