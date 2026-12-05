import OMAStatements.S_mo_109975
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
open Finset Nat Real

open OMA.S_mo_109975

private lemma alt_choose_div_eq_harmonic (m : ℕ) :
    ∑ j ∈ range m,
      (-1 : ℝ) ^ j * (m.choose (j + 1) : ℝ) / ((j + 1 : ℕ) : ℝ) =
      harmonic m := by
  induction m with
  | zero => simp [harmonic]
  | succ m ih =>
    have hpow : (0 : ℝ) = ((-1 : ℝ) + 1) ^ (m + 1) := by ring
    rw [add_pow] at hpow
    simp only [one_pow, mul_one] at hpow
    rw [sum_range_succ'] at hpow
    simp only [pow_zero, choose_zero_right, cast_one, mul_one] at hpow
    have hsum_choose :
        ∑ j ∈ range (m + 1), (-1 : ℝ) ^ j * ((m + 1).choose (j + 1) : ℝ) = 1 := by
      have hneg :
          ∑ j ∈ range (m + 1), (-1 : ℝ) ^ (j + 1) * ((m + 1).choose (j + 1) : ℝ) =
            - ∑ j ∈ range (m + 1), (-1 : ℝ) ^ j * ((m + 1).choose (j + 1) : ℝ) := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun j _ => ?_
        rw [pow_succ]
        ring
      linarith
    have hpiece :
        ∑ j ∈ range (m + 1),
          (-1 : ℝ) ^ j * (m.choose j : ℝ) / ((j + 1 : ℕ) : ℝ) =
          1 / ((m + 1 : ℕ) : ℝ) := by
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      apply mul_left_cancel₀ hm1
      rw [mul_sum]
      have hcongr :
          ∑ j ∈ range (m + 1),
            ((m + 1 : ℕ) : ℝ) * ((-1 : ℝ) ^ j * (m.choose j : ℝ) / ((j + 1 : ℕ) : ℝ)) =
            ∑ j ∈ range (m + 1), (-1 : ℝ) ^ j * ((m + 1).choose (j + 1) : ℝ) := by
        refine sum_congr rfl fun j _ => ?_
        have hnat : ((m + 1 : ℕ) : ℝ) * (m.choose j : ℝ) =
            ((m + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) := by
          exact_mod_cast add_one_mul_choose_eq m j
        have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp
        rw [hnat, mul_comm]
      rw [hcongr, hsum_choose]
      field_simp
    have hsplit :
        ∑ j ∈ range (m + 1),
          (-1 : ℝ) ^ j * ((m + 1).choose (j + 1) : ℝ) / ((j + 1 : ℕ) : ℝ) =
          (∑ j ∈ range (m + 1),
            (-1 : ℝ) ^ j * (m.choose j : ℝ) / ((j + 1 : ℕ) : ℝ)) +
          ∑ j ∈ range (m + 1),
            (-1 : ℝ) ^ j * (m.choose (j + 1) : ℝ) / ((j + 1 : ℕ) : ℝ) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [choose_succ_succ]
      push_cast
      ring
    have htail :
        ∑ j ∈ range (m + 1),
          (-1 : ℝ) ^ j * (m.choose (j + 1) : ℝ) / ((j + 1 : ℕ) : ℝ) = harmonic m := by
      rw [sum_range_succ, ih, choose_eq_zero_of_lt (lt_succ_self m)]
      simp
    have hharm : harmonic (m + 1) = harmonic m + 1 / ((m + 1 : ℕ) : ℝ) := by
      unfold harmonic
      rw [sum_range_succ]
    rw [hsplit, hpiece, htail, hharm]
    ring

private lemma neg_alt_choose_div_eq_neg_harmonic (m : ℕ) :
    ∑ j ∈ range m,
      (-1 : ℝ) ^ (j + 1) * (m.choose (j + 1) : ℝ) / ((j + 1 : ℕ) : ℝ) =
      - harmonic m := by
  rw [← alt_choose_div_eq_harmonic m, ← sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [pow_succ]
  ring

private lemma alt_choose_recip_shifted (m : ℕ) :
    ∀ (a x : ℝ), (∀ k ∈ range (m + 1), a - (k : ℝ) * x ≠ 0) →
      ∑ k ∈ range (m + 1),
        (-1 : ℝ) ^ k * (m.choose k : ℝ) / (a - (k : ℝ) * x) =
        (-1 : ℝ) ^ m * (m.factorial : ℝ) * x ^ m /
          ∏ k ∈ range (m + 1), (a - (k : ℝ) * x) := by
  induction m with
  | zero =>
    intro a x _
    simp
  | succ m ih =>
    intro a x hne
    have hne_a : ∀ k ∈ range (m + 1), a - (k : ℝ) * x ≠ 0 := by
      intro k hk
      exact hne k (mem_range.mpr (lt_trans (mem_range.mp hk) (lt_succ_self _)))
    have hne_ax : ∀ k ∈ range (m + 1), (a - x) - (k : ℝ) * x ≠ 0 := by
      intro k hk
      have hlt : k + 1 ∈ range (m + 2) :=
        mem_range.mpr (succ_lt_succ (mem_range.mp hk))
      have h0 := hne (k + 1) hlt
      push_cast at h0 ⊢
      convert h0 using 1
      ring
    have ha0 : a ≠ 0 := by
      have h0 := hne 0 (mem_range.mpr (zero_lt_succ _))
      simpa using h0
    have hax_last : a - ((m + 1 : ℕ) : ℝ) * x ≠ 0 :=
      hne (m + 1) (mem_range.mpr (lt_succ_self _))
    rw [sum_range_succ']
    have hsplit :
        ∑ k ∈ range (m + 1),
          (-1 : ℝ) ^ (k + 1) * ((m + 1).choose (k + 1) : ℝ) /
            (a - ((k + 1 : ℕ) : ℝ) * x) =
          (∑ k ∈ range (m + 1),
            (-1 : ℝ) ^ (k + 1) * (m.choose k : ℝ) / (a - ((k + 1 : ℕ) : ℝ) * x)) +
          ∑ k ∈ range (m + 1),
            (-1 : ℝ) ^ (k + 1) * (m.choose (k + 1) : ℝ) / (a - ((k + 1 : ℕ) : ℝ) * x) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [choose_succ_succ]
      push_cast
      ring
    have hsum1 :
        ∑ k ∈ range (m + 1),
          (-1 : ℝ) ^ (k + 1) * (m.choose k : ℝ) / (a - ((k + 1 : ℕ) : ℝ) * x) =
          - ((-1 : ℝ) ^ m * (m.factorial : ℝ) * x ^ m /
            ∏ k ∈ range (m + 1), ((a - x) - (k : ℝ) * x)) := by
      rw [← ih (a - x) x hne_ax, ← sum_neg_distrib]
      refine sum_congr rfl fun k _ => ?_
      rw [pow_succ]
      push_cast
      ring_nf
    have hsum2 :
        (∑ k ∈ range (m + 1),
          (-1 : ℝ) ^ (k + 1) * (m.choose (k + 1) : ℝ) / (a - ((k + 1 : ℕ) : ℝ) * x)) +
          (-1 : ℝ) ^ 0 * ((m + 1).choose 0 : ℝ) / (a - ((0 : ℕ) : ℝ) * x) =
          (-1 : ℝ) ^ m * (m.factorial : ℝ) * x ^ m /
            ∏ k ∈ range (m + 1), (a - (k : ℝ) * x) := by
      rw [← ih a x hne_a]
      rw [sum_range_succ (fun k =>
        (-1 : ℝ) ^ (k + 1) * (m.choose (k + 1) : ℝ) / (a - ((k + 1 : ℕ) : ℝ) * x)) m]
      rw [choose_eq_zero_of_lt (lt_succ_self m)]
      simp only [cast_zero, mul_zero, zero_div, add_zero]
      rw [sum_range_succ' (fun k =>
        (-1 : ℝ) ^ k * (m.choose k : ℝ) / (a - (k : ℝ) * x)) m]
      simp
    rw [hsplit, add_assoc, hsum2, hsum1]
    set P : ℝ := ∏ j ∈ range m, (a - ((j + 1 : ℕ) : ℝ) * x)
    have hPa : ∏ k ∈ range (m + 1), (a - (k : ℝ) * x) = a * P := by
      rw [prod_range_succ']
      simp only [cast_zero, zero_mul, sub_zero]
      ring
    have hPax : ∏ k ∈ range (m + 1), ((a - x) - (k : ℝ) * x) =
        P * (a - ((m + 1 : ℕ) : ℝ) * x) := by
      have hcongr :
          ∏ k ∈ range (m + 1), ((a - x) - (k : ℝ) * x) =
            ∏ k ∈ range (m + 1), (a - ((k + 1 : ℕ) : ℝ) * x) := by
        refine prod_congr rfl fun k _ => ?_
        push_cast
        ring
      rw [hcongr, prod_range_succ]
    have hPfull : ∏ k ∈ range (m + 2), (a - (k : ℝ) * x) =
        a * P * (a - ((m + 1 : ℕ) : ℝ) * x) := by
      rw [prod_range_succ, hPa]
    have hPne : P ≠ 0 := by
      rw [prod_ne_zero_iff]
      intro j hj
      exact hne (j + 1) (mem_range.mpr
        (lt_trans (succ_lt_succ (mem_range.mp hj)) (lt_succ_self _)))
    have hax_last' : a - (↑m + 1) * x ≠ 0 := by
      push_cast at hax_last
      exact hax_last
    rw [hPa, hPax, hPfull, factorial_succ]
    push_cast
    field_simp [ha0, hPne, hax_last']
    ring

private lemma alt_choose_recip_one (m : ℕ) (x : ℝ)
    (hx : ∀ j ∈ range m, 1 - ((j + 1 : ℕ) : ℝ) * x ≠ 0) :
    ∑ k ∈ range (m + 1),
      (-1 : ℝ) ^ k * (m.choose k : ℝ) / (1 - (k : ℝ) * x) =
      (-1 : ℝ) ^ m * (m.factorial : ℝ) * x ^ m /
        ∏ j ∈ range m, (1 - ((j + 1 : ℕ) : ℝ) * x) := by
  have hne : ∀ k ∈ range (m + 1), (1 : ℝ) - (k : ℝ) * x ≠ 0 := by
    intro k hk
    cases k with
    | zero => norm_num
    | succ j =>
      exact hx j (mem_range.mpr (lt_of_succ_lt_succ (mem_range.mp hk)))
  have h := alt_choose_recip_shifted m 1 x hne
  have hprod : ∏ k ∈ range (m + 1), ((1 : ℝ) - (k : ℝ) * x) =
      ∏ j ∈ range m, (1 - ((j + 1 : ℕ) : ℝ) * x) := by
    rw [prod_range_succ']
    simp
  rwa [hprod] at h

private noncomputable def auxG (m : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ (m + 1) *
    ((∑ j ∈ range m,
      (-1 : ℝ) ^ (j + 1) * (m.choose (j + 1) : ℝ) *
        (log (1 - ((j + 1 : ℕ) : ℝ) * x) / ((j + 1 : ℕ) : ℝ))) - x)

private lemma auxG_zero (m : ℕ) : auxG m 0 = 0 := by
  simp [auxG]

private lemma auxG_inv_nat (m n : ℕ) (hmn : m < n) :
    auxG m (1 / (n : ℝ)) = error m n := by
  unfold auxG error alternatingLog
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_le_of_lt (zero_le m) hmn
  have hsum :
      ∑ j ∈ range m,
        (-1 : ℝ) ^ (j + 1) * (m.choose (j + 1) : ℝ) *
          (log (1 - ((j + 1 : ℕ) : ℝ) * (1 / (n : ℝ))) / ((j + 1 : ℕ) : ℝ)) =
        (∑ j ∈ range m,
          (-1 : ℝ) ^ (j + 1) * (m.choose (j + 1) : ℝ) *
            (log ((n : ℝ) - ((j + 1 : ℕ) : ℝ)) / ((j + 1 : ℕ) : ℝ))) +
          harmonic m * log (n : ℝ) := by
    have hrewrite :
        ∑ j ∈ range m,
          (-1 : ℝ) ^ (j + 1) * (m.choose (j + 1) : ℝ) *
            (log (1 - ((j + 1 : ℕ) : ℝ) * (1 / (n : ℝ))) / ((j + 1 : ℕ) : ℝ)) =
          ∑ j ∈ range m,
            ((-1 : ℝ) ^ (j + 1) * (m.choose (j + 1) : ℝ) *
              (log ((n : ℝ) - ((j + 1 : ℕ) : ℝ)) / ((j + 1 : ℕ) : ℝ)) -
              ((-1 : ℝ) ^ (j + 1) * (m.choose (j + 1) : ℝ) / ((j + 1 : ℕ) : ℝ)) *
                log (n : ℝ)) := by
      refine sum_congr rfl fun j hj => ?_
      have hj_lt : j + 1 < n := lt_of_le_of_lt (mem_range.mp hj) hmn
      have hdiff_pos : (0 : ℝ) < (n : ℝ) - ((j + 1 : ℕ) : ℝ) := by
        have : ((j + 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast hj_lt
        linarith
      have harg : 1 - ((j + 1 : ℕ) : ℝ) * (1 / (n : ℝ)) =
          ((n : ℝ) - ((j + 1 : ℕ) : ℝ)) / (n : ℝ) := by
        field_simp
      rw [harg, log_div hdiff_pos.ne' hn_pos.ne']
      ring
    rw [hrewrite, sum_sub_distrib, ← sum_mul, neg_alt_choose_div_eq_neg_harmonic]
    ring
  rw [hsum]

private lemma factor_pos_on_Icc (m n : ℕ) (hmn : m < n) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) (1 / (n : ℝ))) {j : ℕ} (hj : j ∈ range m) :
    0 < 1 - ((j + 1 : ℕ) : ℝ) * x := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_le_of_lt (zero_le m) hmn
  have hj_lt : ((j + 1 : ℕ) : ℝ) < (n : ℝ) := by
    exact_mod_cast lt_of_le_of_lt (mem_range.mp hj) hmn
  have hx_le : x ≤ 1 / (n : ℝ) := hx.2
  have hj_nonneg : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by positivity
  have hmul : ((j + 1 : ℕ) : ℝ) * x ≤ ((j + 1 : ℕ) : ℝ) * (1 / (n : ℝ)) :=
    mul_le_mul_of_nonneg_left hx_le hj_nonneg
  have hlt1 : ((j + 1 : ℕ) : ℝ) * (1 / (n : ℝ)) < 1 := by
    rw [mul_one_div, div_lt_one hn_pos]
    exact hj_lt
  linarith

private lemma hasDerivAt_auxG (m n : ℕ) (hmn : m < n) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) (1 / (n : ℝ))) :
    HasDerivAt (auxG m)
      ((m.factorial : ℝ) * x ^ m /
        ∏ j ∈ range m, (1 - ((j + 1 : ℕ) : ℝ) * x)) x := by
  have hterm :
      ∀ j ∈ range m,
        HasDerivAt
          (fun y => (-1 : ℝ) ^ (j + 1) * (m.choose (j + 1) : ℝ) *
            (log (1 - ((j + 1 : ℕ) : ℝ) * y) / ((j + 1 : ℕ) : ℝ)))
          (- ((-1 : ℝ) ^ (j + 1) * (m.choose (j + 1) : ℝ) /
            (1 - ((j + 1 : ℕ) : ℝ) * x))) x := by
    intro j hj
    have hpos : 0 < 1 - ((j + 1 : ℕ) : ℝ) * x := factor_pos_on_Icc m n hmn hx hj
    have hlin : HasDerivAt (fun y : ℝ => 1 - ((j + 1 : ℕ) : ℝ) * y)
        (- ((j + 1 : ℕ) : ℝ)) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub
        ((hasDerivAt_id x).const_mul ((j + 1 : ℕ) : ℝ))
    have hlog : HasDerivAt (fun y => log (1 - ((j + 1 : ℕ) : ℝ) * y))
        ((1 - ((j + 1 : ℕ) : ℝ) * x)⁻¹ * (- ((j + 1 : ℕ) : ℝ))) x := by
      simpa only [Function.comp_def] using (hasDerivAt_log hpos.ne').comp x hlin
    have hdiv : HasDerivAt (fun y => log (1 - ((j + 1 : ℕ) : ℝ) * y) / ((j + 1 : ℕ) : ℝ))
        (((1 - ((j + 1 : ℕ) : ℝ) * x)⁻¹ * (- ((j + 1 : ℕ) : ℝ))) / ((j + 1 : ℕ) : ℝ)) x :=
      hlog.div_const ((j + 1 : ℕ) : ℝ)
    have hmul := hdiv.const_mul ((-1 : ℝ) ^ (j + 1) * (m.choose (j + 1) : ℝ))
    have hj_ne : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hval :
        ((-1 : ℝ) ^ (j + 1) * (m.choose (j + 1) : ℝ)) *
          (((1 - ((j + 1 : ℕ) : ℝ) * x)⁻¹ * (- ((j + 1 : ℕ) : ℝ))) / ((j + 1 : ℕ) : ℝ)) =
          - ((-1 : ℝ) ^ (j + 1) * (m.choose (j + 1) : ℝ) /
            (1 - ((j + 1 : ℕ) : ℝ) * x)) := by
      have hpos_ne : 1 - ((j + 1 : ℕ) : ℝ) * x ≠ 0 := hpos.ne'
      field_simp [hpos_ne, hj_ne]
    rw [hval] at hmul
    exact hmul
  have hsum := HasDerivAt.fun_sum hterm
  have hsub := hsum.fun_sub (hasDerivAt_id x)
  have hfull := hsub.const_mul ((-1 : ℝ) ^ (m + 1))
  have hne : ∀ j ∈ range m, 1 - ((j + 1 : ℕ) : ℝ) * x ≠ 0 :=
    fun j hj => (factor_pos_on_Icc m n hmn hx hj).ne'
  have hrecip := alt_choose_recip_one m x hne
  have hderiv_eq :
      (-1 : ℝ) ^ (m + 1) *
        ((∑ j ∈ range m,
          - ((-1 : ℝ) ^ (j + 1) * (m.choose (j + 1) : ℝ) /
            (1 - ((j + 1 : ℕ) : ℝ) * x))) - 1) =
        (m.factorial : ℝ) * x ^ m /
          ∏ j ∈ range m, (1 - ((j + 1 : ℕ) : ℝ) * x) := by
    have hcombine :
        (∑ j ∈ range m,
          - ((-1 : ℝ) ^ (j + 1) * (m.choose (j + 1) : ℝ) /
            (1 - ((j + 1 : ℕ) : ℝ) * x))) - 1 =
          - ∑ k ∈ range (m + 1),
            (-1 : ℝ) ^ k * (m.choose k : ℝ) / (1 - (k : ℝ) * x) := by
      rw [sum_range_succ']
      simp only [pow_zero, choose_zero_right, cast_one, cast_zero,
        zero_mul, sub_zero, div_one, mul_one]
      rw [sum_neg_distrib]
      ring
    rw [hcombine, hrecip]
    have hsign : (-1 : ℝ) ^ (m + 1) * - ((-1 : ℝ) ^ m) = 1 := by
      rw [pow_succ]
      have hsq : ((-1 : ℝ) ^ m) * ((-1 : ℝ) ^ m) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]
        norm_num
      linarith
    calc
      (-1 : ℝ) ^ (m + 1) *
          - ((-1 : ℝ) ^ m * (m.factorial : ℝ) * x ^ m /
            ∏ j ∈ range m, (1 - ((j + 1 : ℕ) : ℝ) * x)) =
          ((-1 : ℝ) ^ (m + 1) * - ((-1 : ℝ) ^ m)) *
            ((m.factorial : ℝ) * x ^ m /
              ∏ j ∈ range m, (1 - ((j + 1 : ℕ) : ℝ) * x)) := by ring
      _ = (m.factorial : ℝ) * x ^ m /
            ∏ j ∈ range m, (1 - ((j + 1 : ℕ) : ℝ) * x) := by
        rw [hsign, one_mul]
  rw [hderiv_eq] at hfull
  exact hfull

theorem OMA.solution : type_of% @OMA.S_mo_109975.main := by
  intro m n hm hmn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_le_of_lt (zero_le m) hmn
  have hinv_nonneg : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / (n : ℝ)) := ⟨le_rfl, hinv_nonneg⟩
  have h1_mem : (1 / (n : ℝ)) ∈ Set.Icc (0 : ℝ) (1 / (n : ℝ)) := ⟨hinv_nonneg, le_rfl⟩
  have hg_cont : ContinuousOn (auxG m) (Set.Icc (0 : ℝ) (1 / (n : ℝ))) :=
    fun x hx => (hasDerivAt_auxG m n hmn hx).continuousAt.continuousWithinAt
  have hg_diff : DifferentiableOn ℝ (auxG m) (interior (Set.Icc (0 : ℝ) (1 / (n : ℝ)))) :=
    fun x hx => (hasDerivAt_auxG m n hmn (interior_subset hx)).differentiableAt.differentiableWithinAt
  have hg_nonneg_deriv :
      ∀ x ∈ interior (Set.Icc (0 : ℝ) (1 / (n : ℝ))), 0 ≤ deriv (auxG m) x := by
    intro x hx
    have hx_mem : x ∈ Set.Icc (0 : ℝ) (1 / (n : ℝ)) := interior_subset hx
    rw [(hasDerivAt_auxG m n hmn hx_mem).deriv]
    have hx0 : 0 ≤ x := hx_mem.1
    have hprod_pos : 0 < ∏ j ∈ range m, (1 - ((j + 1 : ℕ) : ℝ) * x) :=
      prod_pos fun j hj => factor_pos_on_Icc m n hmn hx_mem hj
    positivity
  have hg_mono : MonotoneOn (auxG m) (Set.Icc (0 : ℝ) (1 / (n : ℝ))) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / (n : ℝ))) hg_cont hg_diff hg_nonneg_deriv
  have h_lower : 0 ≤ error m n := by
    rw [← auxG_zero m, ← auxG_inv_nat m n hmn]
    exact hg_mono h0_mem h1_mem hinv_nonneg
  let Pend : ℝ := ∏ j ∈ range m, (1 - ((j + 1 : ℕ) : ℝ) * (1 / (n : ℝ)))
  have hPend_pos : 0 < Pend :=
    prod_pos fun j hj => factor_pos_on_Icc m n hmn h1_mem hj
  let M : ℝ := (m.factorial : ℝ) / Pend
  let auxH : ℝ → ℝ := fun x => M * (x ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) - auxG m x
  have hH_deriv :
      ∀ x ∈ Set.Icc (0 : ℝ) (1 / (n : ℝ)),
        HasDerivAt auxH
          (M * x ^ m - (m.factorial : ℝ) * x ^ m /
            ∏ j ∈ range m, (1 - ((j + 1 : ℕ) : ℝ) * x)) x := by
    intro x hx
    have hpow := (hasDerivAt_pow (m + 1) x).div_const ((m + 1 : ℕ) : ℝ)
    have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hpow_val : (((m + 1 : ℕ) : ℝ) * x ^ (m + 1 - 1)) / ((m + 1 : ℕ) : ℝ) = x ^ m := by
      simp only [Nat.add_sub_cancel]
      field_simp [hm1_ne]
    rw [hpow_val] at hpow
    exact (hpow.const_mul M).fun_sub (hasDerivAt_auxG m n hmn hx)
  have hH_cont : ContinuousOn auxH (Set.Icc (0 : ℝ) (1 / (n : ℝ))) :=
    fun x hx => (hH_deriv x hx).continuousAt.continuousWithinAt
  have hH_diff : DifferentiableOn ℝ auxH (interior (Set.Icc (0 : ℝ) (1 / (n : ℝ)))) :=
    fun x hx => (hH_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
  have hH_nonneg_deriv :
      ∀ x ∈ interior (Set.Icc (0 : ℝ) (1 / (n : ℝ))), 0 ≤ deriv auxH x := by
    intro x hx
    have hx_mem : x ∈ Set.Icc (0 : ℝ) (1 / (n : ℝ)) := interior_subset hx
    rw [(hH_deriv x hx_mem).deriv]
    have hx0 : 0 ≤ x := hx_mem.1
    have hprod_le : Pend ≤ ∏ j ∈ range m, (1 - ((j + 1 : ℕ) : ℝ) * x) := by
      refine prod_le_prod ?_ ?_
      · intro j hj
        exact (factor_pos_on_Icc m n hmn h1_mem hj).le
      · intro j _
        have hj_nonneg : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by positivity
        linarith [mul_le_mul_of_nonneg_left hx_mem.2 hj_nonneg]
    have hfrac_le :
        (m.factorial : ℝ) / (∏ j ∈ range m, (1 - ((j + 1 : ℕ) : ℝ) * x)) ≤ M := by
      dsimp [M]
      exact div_le_div_of_nonneg_left (by positivity) hPend_pos hprod_le
    have hxpow : 0 ≤ x ^ m := pow_nonneg hx0 m
    have hmul_le := mul_le_mul_of_nonneg_right hfrac_le hxpow
    linarith [show M * x ^ m - (m.factorial : ℝ) * x ^ m /
        ∏ j ∈ range m, (1 - ((j + 1 : ℕ) : ℝ) * x) =
      M * x ^ m - ((m.factorial : ℝ) /
        ∏ j ∈ range m, (1 - ((j + 1 : ℕ) : ℝ) * x)) * x ^ m by ring]
  have hH_mono : MonotoneOn auxH (Set.Icc (0 : ℝ) (1 / (n : ℝ))) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / (n : ℝ))) hH_cont hH_diff hH_nonneg_deriv
  have hH0 : auxH 0 = 0 := by
    dsimp [auxH]
    rw [auxG_zero, zero_pow (succ_ne_zero m)]
    simp
  have hH1 : 0 ≤ auxH (1 / (n : ℝ)) := by
    rw [← hH0]
    exact hH_mono h0_mem h1_mem hinv_nonneg
  have h_upper_aux : error m n ≤ M * ((1 / (n : ℝ)) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) := by
    dsimp [auxH] at hH1
    rw [auxG_inv_nat m n hmn] at hH1
    linarith
  have hPend_eq :
      Pend = (∏ j ∈ range m, ((n : ℝ) - ((j + 1 : ℕ) : ℝ))) / (n : ℝ) ^ m := by
    dsimp [Pend]
    have hcongr :
        ∏ j ∈ range m, (1 - ((j + 1 : ℕ) : ℝ) * (1 / (n : ℝ))) =
          ∏ j ∈ range m, (((n : ℝ) - ((j + 1 : ℕ) : ℝ)) / (n : ℝ)) := by
      refine prod_congr rfl fun j _ => ?_
      field_simp
    rw [hcongr, prod_div_distrib, prod_const, card_range]
  have hQ_pos : 0 < ∏ j ∈ range m, ((n : ℝ) - ((j + 1 : ℕ) : ℝ)) := by
    refine prod_pos fun j hj => ?_
    have hj_lt : ((j + 1 : ℕ) : ℝ) < (n : ℝ) := by
      exact_mod_cast lt_of_le_of_lt (mem_range.mp hj) hmn
    linarith
  have hM_eq :
      M * ((1 / (n : ℝ)) ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) =
        (m.factorial : ℝ) /
          (((m + 1 : ℕ) : ℝ) * (n : ℝ) *
            ∏ j ∈ range m, ((n : ℝ) - ((j + 1 : ℕ) : ℝ))) := by
    dsimp [M]
    rw [hPend_eq]
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hQ_ne : (∏ j ∈ range m, ((n : ℝ) - ((j + 1 : ℕ) : ℝ))) ≠ 0 := hQ_pos.ne'
    rw [one_div_pow, pow_succ]
    field_simp
  rw [← hM_eq]
  exact ⟨h_lower, h_upper_aux⟩
