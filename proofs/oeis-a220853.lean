import OMAStatements.S_oeis_a220853
import Mathlib

namespace A220853Proof

open OMA.S_oeis_a220853
open Finset

lemma count_one_eq_sum (l : List ℕ) (h : ∀ x ∈ l, x < 2) : l.count 1 = l.sum := by
  induction l with
  | nil => simp
  | cons x t ih =>
    have hx : x < 2 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    rw [List.count_cons, List.sum_cons, h2]
    interval_cases x <;> simp [add_comm]

lemma wt_eq_sum (n : ℕ) : wt n = (Nat.digits 2 n).sum :=
  count_one_eq_sum _ (fun _ hx => Nat.digits_lt_base (by norm_num) hx)

lemma wt_two_mul (n : ℕ) : wt (2 * n) = wt n := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · rfl
  · rw [wt_eq_sum, wt_eq_sum, Nat.digits_def' (by norm_num) (by omega)]
    simp

lemma wt_two_mul_add_one (n : ℕ) : wt (2 * n + 1) = wt n + 1 := by
  rw [wt_eq_sum, wt_eq_sum, Nat.digits_def' (by norm_num) (by omega)]
  have h1 : (2 * n + 1) % 2 = 1 := by omega
  have h2 : (2 * n + 1) / 2 = n := by omega
  rw [h1, h2, List.sum_cons, add_comm]

lemma v2_choose (n : ℕ) : padicValNat 2 (Nat.choose (2 * n) n) = wt n := by
  have h := @sub_one_mul_padicValNat_choose_eq_sub_sum_digits 2 n (2 * n) _ (by omega)
  have h2 : 2 * n - n = n := by omega
  rw [h2, ← wt_eq_sum, ← wt_eq_sum, wt_two_mul] at h
  omega

lemma choose_decomp (n : ℕ) : ∃ c : ℕ, Odd c ∧ Nat.choose (2 * n) n = 2 ^ wt n * c := by
  have hpos : Nat.choose (2 * n) n ≠ 0 := (Nat.choose_pos (by omega)).ne'
  obtain ⟨e, c, hc, he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hpos 2 (by norm_num)
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc
  have hv := v2_choose n
  rw [he, padicValNat.mul (by positivity) hc0, padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd hc, add_zero] at hv
  refine ⟨c, ?_, by rw [← hv]; exact he⟩
  exact Nat.odd_iff.2 (by omega)

lemma wt_le (n : ℕ) : wt n ≤ 2 * n := by
  obtain ⟨c, hc, he⟩ := choose_decomp n
  have h1 : 2 ^ wt n ≤ 2 ^ (2 * n) := by
    calc 2 ^ wt n ≤ 2 ^ wt n * c := Nat.le_mul_of_pos_right _ hc.pos
      _ = Nat.choose (2 * n) n := he.symm
      _ ≤ 2 ^ (2 * n) := Nat.choose_le_two_pow _ _
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h1

lemma den_odd_div (m : ℤ) (hm : Odd m) (e : ℕ) : ((m : ℚ) / 2 ^ e).den = 2 ^ e := by
  have hco : Nat.Coprime m.natAbs ((2 : ℤ) ^ e).natAbs := by
    rw [Int.natAbs_pow]
    apply Nat.Coprime.pow_right
    exact Nat.coprime_two_right.2 (Int.natAbs_odd.2 hm)
  have h := Rat.den_div_eq_of_coprime (a := m) (b := 2 ^ e) (by positivity) hco
  push_cast at h
  exact_mod_cast h

lemma sum_range_two_mul (f : ℕ → ℕ) (N : ℕ) :
    ∑ k ∈ range (2 * N), f k = ∑ j ∈ range N, (f (2 * j) + f (2 * j + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    ring

lemma choose_mod2 (n k : ℕ) :
    n.choose k % 2 = ((n % 2).choose (k % 2) * (n / 2).choose (k / 2)) % 2 :=
  Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2)

lemma odd_count (n : ℕ) : ∑ k ∈ range (n + 1), n.choose k % 2 = 2 ^ wt n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [wt]
      · have e : ∑ k ∈ range (2 * m + 1), (2 * m).choose k % 2
            = ∑ k ∈ range (2 * (m + 1)), (2 * m).choose k % 2 := by
          rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ _ (2 * m + 1)]
          simp
        rw [e, sum_range_two_mul, wt_two_mul, ← ih m (by omega)]
        apply sum_congr rfl
        intro j _
        rw [choose_mod2 (2 * m) (2 * j), choose_mod2 (2 * m) (2 * j + 1)]
        have h1 : (2 * m) % 2 = 0 := by omega
        have h2 : (2 * m) / 2 = m := by omega
        have h3 : (2 * j) % 2 = 0 := by omega
        have h4 : (2 * j) / 2 = j := by omega
        have h5 : (2 * j + 1) % 2 = 1 := by omega
        have h6 : (2 * j + 1) / 2 = j := by omega
        rw [h1, h2, h3, h4, h5, h6]
        simp
    · rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, sum_range_two_mul, wt_two_mul_add_one,
        pow_succ, ← ih m (by omega), sum_mul]
      apply sum_congr rfl
      intro j _
      rw [choose_mod2 (2 * m + 1) (2 * j), choose_mod2 (2 * m + 1) (2 * j + 1)]
      have h1 : (2 * m + 1) % 2 = 1 := by omega
      have h2 : (2 * m + 1) / 2 = m := by omega
      have h3 : (2 * j) % 2 = 0 := by omega
      have h4 : (2 * j) / 2 = j := by omega
      have h5 : (2 * j + 1) % 2 = 1 := by omega
      have h6 : (2 * j + 1) / 2 = j := by omega
      rw [h1, h2, h3, h4, h5, h6]
      simp
      ring

lemma bracket (n : ℕ) :
    (n : ℝ) / 2 + 1 / 2 + ∑ k ∈ range (n + 1), (-(-1 : ℝ) ^ Nat.choose n k) / 2
      = (2 : ℝ) ^ wt n := by
  have key : ∀ c : ℕ, (-(-1 : ℝ) ^ c) / 2 = ((c % 2 : ℕ) : ℝ) - 1 / 2 := by
    intro c
    rcases Nat.even_or_odd c with h | h
    · rw [h.neg_one_pow, Nat.even_iff.1 h]; norm_num
    · rw [h.neg_one_pow, Nat.odd_iff.1 h]; norm_num
  simp_rw [key]
  rw [sum_sub_distrib, ← Nat.cast_sum, odd_count]
  simp
  ring

open Polynomial in
lemma prob_eq (n : ℕ) : prob n = (Nat.choose (2 * (2 * n)) (2 * n) : ℚ) / 16 ^ n := by
  have hP : (∑ j : Fin 3, C (if j = 1 then (1 / 2 : ℚ) else 1 / 4) * X ^ (j : ℕ) : ℚ[X])
      = C (1 / 4) * (1 + X) ^ 2 := by
    have h2 : (C (1 / 2) : ℚ[X]) = C (1 / 4) * 2 := by
      rw [show (2 : ℚ[X]) = C 2 from rfl, ← C_mul]; norm_num
    rw [Fin.sum_univ_three]
    simp only [Fin.isValue, Fin.reduceEq, if_false, if_true, Fin.val_zero, Fin.val_one,
      Fin.val_two, pow_zero, pow_one, mul_one, h2]
    ring
  have h1 : ((∑ j : Fin 3, C (if j = 1 then (1 / 2 : ℚ) else 1 / 4) * X ^ (j : ℕ) : ℚ[X])
      ^ (2 * n)).coeff (2 * n) = prob n := by
    rw [← Fin.prod_const, Finset.prod_univ_sum, Fintype.piFinset_univ, finsetSum_coeff]
    unfold prob
    apply sum_congr rfl
    intro e _
    rw [prod_mul_distrib, ← map_prod, prod_pow_eq_pow_sum, coeff_C_mul_X_pow]
    have hiff : (2 * n = ∑ i, (e i : ℕ)) ↔ ∑ i, (((e i : ℕ) : ℤ) - 1) = 0 := by
      rw [sum_sub_distrib, ← Nat.cast_sum]
      generalize ∑ i, (e i : ℕ) = s
      simp
      omega
    simp only [hiff]
  rw [← h1, hP, mul_pow, ← pow_mul, ← C_pow, coeff_C_mul, coeff_one_add_X_pow]
  have h4 : ((1 : ℚ) / 4) ^ (2 * n) = 1 / 16 ^ n := by
    rw [pow_mul, one_div, one_div, ← inv_pow]
    norm_num
  rw [h4]
  ring

lemma A061549_eq (n : ℕ) : A061549 n = 2 ^ (4 * n - wt n) := by
  obtain ⟨c, hc, he⟩ := choose_decomp (2 * n)
  rw [wt_two_mul] at he
  have hw := wt_le n
  unfold A061549
  have : prob n = ((c : ℤ) : ℚ) / 2 ^ (4 * n - wt n) := by
    rw [prob_eq, he]
    have h16 : (16 : ℚ) ^ n = 2 ^ (4 * n - wt n) * 2 ^ wt n := by
      rw [← pow_add, show (16 : ℚ) = 2 ^ 4 by norm_num, ← pow_mul]
      congr 1
      omega
    rw [h16]
    push_cast
    field_simp
  rw [this]
  exact den_odd_div _ (by exact_mod_cast hc) _

lemma poch (n m : ℕ) :
    (ascPochhammer ℝ m).eval (1 / 2 - (n : ℝ) / 2) * (ascPochhammer ℝ m).eval (-(n : ℝ) / 2)
      * 4 ^ m = (n.descFactorial (2 * m) : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval,
      show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Nat.descFactorial_succ, Nat.descFactorial_succ]
    rcases Nat.lt_or_ge n (2 * m) with h | h
    · have h0 := Nat.descFactorial_eq_zero_iff_lt.2 h
      rw [h0] at ih ⊢
      simp only [mul_zero, Nat.cast_zero]
      have e : ∀ A B a b : ℝ, A * a * (B * b) * 4 ^ (m + 1) = (A * B * 4 ^ m) * (a * b * 4) := by
        intros; ring
      rw [e, ih, Nat.cast_zero, zero_mul]
    · rcases Nat.eq_or_lt_of_le h with h | h
      · have hn : (n : ℝ) = 2 * m := by exact_mod_cast h.symm
        have h0 : n - 2 * m = 0 := by omega
        rw [h0, hn]
        have hz : -(2 * (m : ℝ)) / 2 + m = 0 := by ring
        rw [hz]
        simp
      · rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega), ← ih]
        push_cast
        ring

/-- The m-th term of the terminating sum. -/
def T (n m : ℕ) : ℕ := n.choose (2 * m) * (2 * m).choose m * 16 ^ m

lemma term (n m : ℕ) :
    (((m.factorial : ℝ)⁻¹ * (ascPochhammer ℝ m).eval (1 / 2 - (n : ℝ) / 2)
      * (ascPochhammer ℝ m).eval (-(n : ℝ) / 2) * ((ascPochhammer ℝ m).eval (1 : ℝ))⁻¹)
        • (64 : ℝ) ^ m) = (T n m : ℝ) := by
  rw [ascPochhammer_eval_one, smul_eq_mul]
  have hp := poch n m
  have h3 := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
  rw [show 2 * m - m = m by omega] at h3
  have h3' : ((2 * m).choose m : ℝ) * m.factorial * m.factorial = ((2 * m).factorial : ℝ) := by
    exact_mod_cast h3
  rw [Nat.descFactorial_eq_factorial_mul_choose] at hp
  push_cast at hp
  rw [← h3'] at hp
  have hf : (m.factorial : ℝ) ≠ 0 := by positivity
  have e : ∀ A B f : ℝ, f⁻¹ * A * B * f⁻¹ * (64 : ℝ) ^ m = f⁻¹ * (A * B * 4 ^ m) * f⁻¹ * 16 ^ m := by
    intros
    rw [show (64 : ℝ) = 4 * 16 by norm_num, mul_pow]
    ring
  rw [e, hp]
  unfold T
  push_cast
  field_simp

lemma hyp_eq (n : ℕ) :
    ordinaryHypergeometric (1 / 2 - (n : ℝ) / 2) (-(n : ℝ) / 2) (1 : ℝ) (64 : ℝ)
      = ((∑ m ∈ range (n + 1), T n m : ℕ) : ℝ) := by
  rw [ordinaryHypergeometric, ordinaryHypergeometric_sum_eq]
  simp_rw [term]
  rw [tsum_eq_sum (s := range (n + 1))]
  · push_cast; rfl
  · intro m hm
    have : n < 2 * m := by simp at hm; omega
    simp [T, Nat.choose_eq_zero_of_lt this]

lemma S_odd (n : ℕ) : Odd (∑ m ∈ range (n + 1), T n m) := by
  rw [sum_range_succ']
  have h0 : T n 0 = 1 := by simp [T]
  rw [h0]
  apply Even.add_one
  rw [even_iff_two_dvd]
  apply dvd_sum
  intro m _
  unfold T
  rw [pow_succ]
  exact Dvd.dvd.mul_left (Dvd.dvd.mul_left (by norm_num) _) _

lemma frac_eq (n : ℕ) :
    ∃ M : ℤ, Odd M ∧ frac n = (M : ℝ) / 2 ^ (8 * n - 2 * wt n) := by
  obtain ⟨c, hc, he⟩ := choose_decomp n
  have hw := wt_le n
  refine ⟨(-1) ^ n * (30 * n + 7) * (c : ℤ) ^ 2 * ((∑ m ∈ range (n + 1), T n m : ℕ) : ℤ),
    ?_, ?_⟩
  · refine Odd.mul (Odd.mul (Odd.mul (Odd.pow (by decide)) ⟨15 * n + 3, by ring⟩) ?_) ?_
    · exact Odd.pow (by exact_mod_cast hc)
    · exact_mod_cast S_odd n
  · unfold frac
    rw [hyp_eq, he]
    have h256 : (-256 : ℝ) ^ n = (-1) ^ n * 2 ^ (8 * n - 2 * wt n) * (2 ^ wt n) ^ 2 := by
      rw [show (-256 : ℝ) = (-1) * 2 ^ 8 by norm_num, mul_pow, ← pow_mul, ← pow_mul, mul_assoc,
        ← pow_add]
      congr 2
      omega
    have h1 : ((-1 : ℝ) ^ n) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; simp
    rw [div_eq_div_iff (by simp) (by positivity), h256]
    push_cast
    linear_combination (-((30 * (n : ℝ) + 7) * (2 ^ wt n * (c : ℝ)) ^ 2 *
      (∑ m ∈ range (n + 1), (T n m : ℝ)) * 2 ^ (8 * n - 2 * wt n))) * h1

lemma a_eq (n : ℕ) : a n = 2 ^ (8 * n - 2 * wt n) := by
  obtain ⟨M, hM, hf⟩ := frac_eq n
  have hex : ∃ q : ℚ, (q : ℝ) = frac n := ⟨(M : ℚ) / 2 ^ (8 * n - 2 * wt n), by
    rw [hf]; push_cast; rfl⟩
  unfold a
  rw [dif_pos hex]
  have hs := Classical.choose_spec hex
  have hq : Classical.choose hex = (M : ℚ) / 2 ^ (8 * n - 2 * wt n) := by
    apply Rat.cast_injective (α := ℝ)
    rw [hs, hf]; push_cast; rfl
  rw [hq]
  exact den_odd_div M hM _

theorem main_proof : ∀ n : ℕ,
    a n = A061549 n ^ 2 ∧
    a n = 4 ^ A120738 n ∧
    (a n : ℝ) = (4 : ℝ) ^ Real.logb 2 ((16 : ℝ) ^ n /
      ((n : ℝ) / 2 + 1 / 2 + ∑ k ∈ Finset.range (n + 1), (-(-1 : ℝ) ^ Nat.choose n k) / 2)) := by
  intro n
  have hw := wt_le n
  have h2 : a n = 4 ^ A120738 n := by
    rw [a_eq, A120738, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    congr 1
    omega
  refine ⟨?_, h2, ?_⟩
  · rw [a_eq, A061549_eq, ← pow_mul]
    congr 1
    omega
  · rw [bracket]
    have h16 : (16 : ℝ) ^ n / 2 ^ wt n = 2 ^ (4 * n - wt n) := by
      rw [div_eq_iff (by positivity), ← pow_add, show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul]
      congr 1
      omega
    rw [h16, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Real.rpow_natCast, h2,
      A120738]
    push_cast
    rfl

end A220853Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a220853.main := A220853Proof.main_proof
