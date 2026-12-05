import OMAStatements.S_oeis_a353944

/-!
# Proof of OEIS A353944 (Kotesovec's conjecture)

We prove that if `a : ℕ → ℤ` satisfies `IsA353944 a`, i.e.,
`∏_{n ≥ 1} (1 - a(n) x^n)^{-1} = ∑_{n ≥ 0} Bell(n) x^n`,
then `a(n) ~ Bell(n)` as `n → ∞`.

Outline:
1. Stirling numbers of the second kind and Bell number identities, yielding
   `∀ C, ∃ N, ∀ n ≥ N, C * Bell(n) ≤ Bell(n + 1)`.
2. Dobinski's formula via falling factorials and finite Cauchy-Schwarz, proving
   log-convexity `Bell(n)^2 ≤ Bell(n - 1) * Bell(n + 1)` and endpoint bounds for
   `Bell(j) * Bell(m - j)`.
3. Kaluza's theorem for `1 / bellSeries = 1 - ∑_{n ≥ 1} d(n) x^n`, proving
   `0 ≤ d(n) ≤ Bell(n)` and `a(m) = d(m) + coeff m Q_{m-1}`.
4. Explicit nonnegative majorant `M_m(x) = ∏_{j=1}^m (1 + c_j x^j)` with
   `c_1 = c_2 = 1` and `c_j = 2 * Bell(j)` for `j ≥ 3`. We prove
   `coeff m (M_{m-1}) ≤ Bell(m)` for all `m ≥ 1` (by fast DP kernel check for
   `m ≤ 19` and an analytic bound for `m ≥ 20`), hence `|a(m)| ≤ c_m` for all `m ≥ 1`.
5. Combining the bounds yields `|a(m) - Bell(m)| ≤ 10 * Bell(m - 1) + 35 * m * Bell(m - 3)`
   for `m ≥ 6`, which is `o(Bell(m))` as `m → ∞`.
-/

namespace OMA.S_oeis_a353944

open PowerSeries

section Proof

/-! ### Part 1: Bell numbers and Stirling numbers of the second kind -/

private lemma bell_pos (n : ℕ) : 0 < Nat.bell n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.bell_succ]
    have h0 : 0 ∈ Finset.Iic n := Finset.mem_Iic.mpr (Nat.zero_le n)
    have hle := Finset.single_le_sum (f := fun i => n.choose i * (n - i).bell)
      (fun _ _ => Nat.zero_le _) h0
    simp only [Nat.choose_zero_right, one_mul, Nat.sub_zero] at hle
    omega

private lemma bell_le_succ (n : ℕ) : Nat.bell n ≤ Nat.bell (n + 1) := by
  rw [Nat.bell_succ]
  have h0 : 0 ∈ Finset.Iic n := Finset.mem_Iic.mpr (Nat.zero_le n)
  have hle := Finset.single_le_sum (f := fun i => n.choose i * (n - i).bell)
    (fun _ _ => Nat.zero_le _) h0
  simpa using hle

private lemma bell_mono {a b : ℕ} (h : a ≤ b) : Nat.bell a ≤ Nat.bell b := by
  induction h with
  | refl => exact le_refl _
  | step _ ih => exact le_trans ih (bell_le_succ _)

private lemma bell_succ_rev (n : ℕ) :
    Nat.bell (n + 1) = ∑ j ∈ Finset.range (n + 1), n.choose j * Nat.bell j := by
  rw [Nat.bell_succ, ← Nat.range_succ_eq_Iic]
  rw [← Finset.sum_range_reflect (fun j => n.choose j * Nat.bell j) (n + 1)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have hsub : n + 1 - 1 - i = n - i := by omega
  rw [hsub, Nat.choose_symm (by omega)]

private lemma stirlingSecond_succ_succ_eq_sum (n : ℕ) :
    ∀ k : ℕ, Nat.stirlingSecond (n + 1) (k + 1) =
      ∑ i ∈ Finset.range (n + 1), n.choose i * Nat.stirlingSecond i k := by
  induction n with
  | zero =>
    intro k
    cases k with
    | zero => simp [Nat.stirlingSecond_self]
    | succ k' => simp [Nat.stirlingSecond_eq_zero_of_lt]
  | succ n ih =>
    intro k
    rw [Finset.sum_range_succ']
    have hsplit :
        ∑ j ∈ Finset.range (n + 1), (n + 1).choose (j + 1) * Nat.stirlingSecond (j + 1) k =
        (∑ j ∈ Finset.range (n + 1), n.choose j * Nat.stirlingSecond (j + 1) k) +
        (∑ j ∈ Finset.range (n + 1), n.choose (j + 1) * Nat.stirlingSecond (j + 1) k) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [Nat.choose_succ_succ, add_mul]
    rw [hsplit]
    have hshift :
        (∑ j ∈ Finset.range (n + 1), n.choose (j + 1) * Nat.stirlingSecond (j + 1) k) +
          (n + 1).choose 0 * Nat.stirlingSecond 0 k =
        Nat.stirlingSecond (n + 1) (k + 1) := by
      rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), zero_mul, add_zero]
      rw [Nat.choose_zero_right, ih k, Finset.sum_range_succ']
      simp
    have hcomb :
        (∑ j ∈ Finset.range (n + 1), n.choose j * Nat.stirlingSecond (j + 1) k) +
          (∑ j ∈ Finset.range (n + 1), n.choose (j + 1) * Nat.stirlingSecond (j + 1) k) +
          (n + 1).choose 0 * Nat.stirlingSecond 0 k =
        (∑ j ∈ Finset.range (n + 1), n.choose j * Nat.stirlingSecond (j + 1) k) +
          Nat.stirlingSecond (n + 1) (k + 1) := by
      rw [add_assoc, hshift]
    rw [hcomb]
    cases k with
    | zero =>
      have hz : ∑ j ∈ Finset.range (n + 1), n.choose j * Nat.stirlingSecond (j + 1) 0 = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        simp
      rw [hz, zero_add]
      rw [Nat.stirlingSecond_succ_succ, Nat.stirlingSecond_succ_zero]
      simp
    | succ k' =>
      have hrec :
          ∑ j ∈ Finset.range (n + 1), n.choose j * Nat.stirlingSecond (j + 1) (k' + 1) =
          (k' + 1) * Nat.stirlingSecond (n + 1) (k' + 2) + Nat.stirlingSecond (n + 1) (k' + 1) := by
        have hstep :
            ∑ j ∈ Finset.range (n + 1), n.choose j * Nat.stirlingSecond (j + 1) (k' + 1) =
            (∑ j ∈ Finset.range (n + 1),
              (k' + 1) * (n.choose j * Nat.stirlingSecond j (k' + 1))) +
            (∑ j ∈ Finset.range (n + 1), n.choose j * Nat.stirlingSecond j k') := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro j _
          rw [Nat.stirlingSecond_succ_succ]
          ring
        rw [hstep, ← Finset.mul_sum, ← ih (k' + 1), ← ih k']
      rw [hrec, Nat.stirlingSecond_succ_succ]
      ring

private lemma bell_eq_sum_stirlingSecond (n : ℕ) :
    Nat.bell n = ∑ k ∈ Finset.range (n + 1), Nat.stirlingSecond n k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [Finset.sum_range_succ', Nat.stirlingSecond_succ_zero, add_zero]
      have h1 :
          ∑ k ∈ Finset.range (n + 1), Nat.stirlingSecond (n + 1) (k + 1) =
          ∑ k ∈ Finset.range (n + 1),
            ∑ i ∈ Finset.range (n + 1), n.choose i * Nat.stirlingSecond i k := by
        apply Finset.sum_congr rfl
        intro k _
        exact stirlingSecond_succ_succ_eq_sum n k
      rw [h1, Finset.sum_comm, bell_succ_rev]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      rw [← Finset.mul_sum, ih i hi]
      congr 1
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro k hk hnot
      rw [Finset.mem_range] at hk hnot
      exact Nat.stirlingSecond_eq_zero_of_lt (by omega)

private lemma bell_succ_eq_sum_stirlingSecond (n : ℕ) :
    Nat.bell (n + 1) = ∑ k ∈ Finset.range (n + 1), (k + 1) * Nat.stirlingSecond n k := by
  rw [bell_eq_sum_stirlingSecond (n + 1), Finset.sum_range_succ',
    Nat.stirlingSecond_succ_zero, add_zero]
  have h1 :
      ∑ k ∈ Finset.range (n + 1), Nat.stirlingSecond (n + 1) (k + 1) =
      (∑ k ∈ Finset.range (n + 1), (k + 1) * Nat.stirlingSecond n (k + 1)) +
      (∑ k ∈ Finset.range (n + 1), Nat.stirlingSecond n k) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    exact Nat.stirlingSecond_succ_succ n k
  rw [h1]
  have hshift :
      ∑ k ∈ Finset.range (n + 1), (k + 1) * Nat.stirlingSecond n (k + 1) =
      ∑ k ∈ Finset.range (n + 1), k * Nat.stirlingSecond n k := by
    rw [Finset.sum_range_succ, Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self n),
      mul_zero, add_zero]
    rw [Finset.sum_range_succ', zero_mul, add_zero]
  rw [hshift, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

private lemma stirlingSecond_le_pow (n : ℕ) :
    ∀ k : ℕ, Nat.stirlingSecond n k ≤ (k + 1) ^ n := by
  induction n with
  | zero =>
    intro k
    cases k <;> simp
  | succ n ih =>
    intro k
    cases k with
    | zero => simp
    | succ k' =>
      rw [Nat.stirlingSecond_succ_succ]
      have h1 := ih (k' + 1)
      have h2 := ih k'
      have h3 : (k' + 1) ^ n ≤ (k' + 2) ^ n := Nat.pow_le_pow_left (by omega) n
      calc
        (k' + 1) * Nat.stirlingSecond n (k' + 1) + Nat.stirlingSecond n k'
          ≤ (k' + 1) * (k' + 2) ^ n + (k' + 1) ^ n := by
            exact Nat.add_le_add (Nat.mul_le_mul_left _ h1) h2
        _ ≤ (k' + 1) * (k' + 2) ^ n + (k' + 2) ^ n := Nat.add_le_add_left h3 _
        _ = (k' + 2) ^ (n + 1) := by ring

private lemma pow_le_stirlingSecond {m : ℕ} (hm : 1 ≤ m) :
    ∀ n : ℕ, m ≤ n → m ^ (n - m) ≤ Nat.stirlingSecond n m := by
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro hle
    by_cases heq : m = n + 1
    · subst heq
      simp [Nat.stirlingSecond_self]
    · have hmn : m ≤ n := by omega
      have hih := ih hmn
      rw [Nat.stirlingSecond_succ_left n m (by omega)]
      have hsub : n + 1 - m = (n - m) + 1 := by omega
      rw [hsub, pow_succ']
      calc
        m * m ^ (n - m) ≤ m * Nat.stirlingSecond n m := Nat.mul_le_mul_left m hih
        _ ≤ m * Nat.stirlingSecond n m + Nat.stirlingSecond n (m - 1) := Nat.le_add_right _ _

private lemma bell_ratio_unbounded (C : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, C * Nat.bell n ≤ Nat.bell (n + 1) := by
  set K : ℕ := 2 * C + 1
  set M : ℕ := 2 * K + 2
  refine ⟨M + (M + 1) * K + 1, ?_⟩
  intro n hn
  have hM_ge : M ≤ n := by omega
  set Slow : ℕ := ∑ k ∈ Finset.range K, Nat.stirlingSecond n k
  set Shigh : ℕ := ∑ k ∈ Finset.Ico K (n + 1), Nat.stirlingSecond n k
  have hsplit : Nat.bell n = Slow + Shigh := by
    rw [bell_eq_sum_stirlingSecond]
    have hdisj : Disjoint (Finset.range K) (Finset.Ico K (n + 1)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_range] at hx1
      rw [Finset.mem_Ico] at hx2
      omega
    have hunion : Finset.range (n + 1) = Finset.range K ∪ Finset.Ico K (n + 1) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    rw [hunion, Finset.sum_union hdisj]
  have hSlow_le : Slow ≤ K * K ^ n := by
    calc
      Slow ≤ ∑ _k ∈ Finset.range K, K ^ n := by
        apply Finset.sum_le_sum
        intro k hk
        rw [Finset.mem_range] at hk
        exact le_trans (stirlingSecond_le_pow n k) (Nat.pow_le_pow_left (by omega) n)
      _ = K * K ^ n := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hBn_ge : (2 * K) ^ (n - M) ≤ Nat.bell n := by
    have hM_mem : M ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    calc
      (2 * K) ^ (n - M) ≤ M ^ (n - M) := Nat.pow_le_pow_left (by omega) _
      _ ≤ Nat.stirlingSecond n M := pow_le_stirlingSecond (by omega) n hM_ge
      _ ≤ ∑ k ∈ Finset.range (n + 1), Nat.stirlingSecond n k :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hM_mem
      _ = Nat.bell n := (bell_eq_sum_stirlingSecond n).symm
  have h2Slow : 2 * Slow ≤ Nat.bell n := by
    have hK2 : K ≤ 2 ^ K := le_of_lt Nat.lt_two_pow_self
    have hpow_cmp : 2 * K ^ (M + 1) ≤ 2 ^ (n - M) := by
      calc
        2 * K ^ (M + 1) ≤ 2 * (2 ^ K) ^ (M + 1) :=
          Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hK2 (M + 1))
        _ = 2 ^ (K * (M + 1) + 1) := by rw [← pow_mul, pow_succ']
        _ ≤ 2 ^ (n - M) := Nat.pow_le_pow_right (by omega) (by
            have hcomm : K * (M + 1) = (M + 1) * K := mul_comm _ _
            omega)
    have hKM : 2 * (K * K ^ n) ≤ (2 * K) ^ (n - M) := by
      have hmul : 2 * (K * K ^ n) = (2 * K ^ (M + 1)) * K ^ (n - M) := by
        have : n + 1 = (M + 1) + (n - M) := by omega
        calc
          2 * (K * K ^ n) = 2 * K ^ (n + 1) := by rw [pow_succ']
          _ = 2 * (K ^ (M + 1) * K ^ (n - M)) := by rw [this, pow_add]
          _ = (2 * K ^ (M + 1)) * K ^ (n - M) := by ring
      rw [hmul, mul_pow]
      exact Nat.mul_le_mul_right _ hpow_cmp
    exact le_trans (Nat.mul_le_mul_left 2 hSlow_le) (le_trans hKM hBn_ge)
  have hhigh_ge : K * Shigh ≤ Nat.bell (n + 1) := by
    rw [bell_succ_eq_sum_stirlingSecond]
    have hsub : Finset.Ico K (n + 1) ⊆ Finset.range (n + 1) := by
      intro x hx
      rw [Finset.mem_Ico] at hx
      exact Finset.mem_range.mpr hx.2
    calc
      K * Shigh = ∑ k ∈ Finset.Ico K (n + 1), K * Nat.stirlingSecond n k := by
        rw [Finset.mul_sum]
      _ ≤ ∑ k ∈ Finset.Ico K (n + 1), (k + 1) * Nat.stirlingSecond n k := by
        apply Finset.sum_le_sum
        intro k hk
        rw [Finset.mem_Ico] at hk
        exact Nat.mul_le_mul_right _ (by omega)
      _ ≤ ∑ k ∈ Finset.range (n + 1), (k + 1) * Nat.stirlingSecond n k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  have h2Shigh : Nat.bell n ≤ 2 * Shigh := by omega
  have h2C : 2 * (C * Nat.bell n) ≤ 2 * Nat.bell (n + 1) := by
    calc
      2 * (C * Nat.bell n) ≤ K * Nat.bell n := by
        have : 2 * C ≤ K := by omega
        calc
          2 * (C * Nat.bell n) = (2 * C) * Nat.bell n := by ring
          _ ≤ K * Nat.bell n := Nat.mul_le_mul_right _ this
      _ ≤ K * (2 * Shigh) := Nat.mul_le_mul_left K h2Shigh
      _ = 2 * (K * Shigh) := by ring
      _ ≤ 2 * Nat.bell (n + 1) := Nat.mul_le_mul_left 2 hhigh_ge
  omega

/-! ### Part 2: Dobinski's formula and log-convexity of Bell numbers -/

private lemma mul_descFactorial_eq (k j : ℕ) :
    k * k.descFactorial j = k.descFactorial (j + 1) + j * k.descFactorial j := by
  by_cases hjk : j ≤ k
  · rw [Nat.descFactorial_succ]
    have : (k - j) + j = k := Nat.sub_add_cancel hjk
    calc
      k * k.descFactorial j = ((k - j) + j) * k.descFactorial j := by rw [this]
      _ = (k - j) * k.descFactorial j + j * k.descFactorial j := add_mul _ _ _
  · have h1 : k.descFactorial j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    have h2 : k.descFactorial (j + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    rw [h1, h2]
    simp

private lemma pow_eq_sum_stirlingSecond_descFactorial (n k : ℕ) :
    k ^ n = ∑ j ∈ Finset.range (n + 1), Nat.stirlingSecond n j * k.descFactorial j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ih, Finset.mul_sum]
    have h1 :
        ∑ j ∈ Finset.range (n + 1), k * (Nat.stirlingSecond n j * k.descFactorial j) =
        (∑ j ∈ Finset.range (n + 1), Nat.stirlingSecond n j * k.descFactorial (j + 1)) +
        (∑ j ∈ Finset.range (n + 1), j * Nat.stirlingSecond n j * k.descFactorial j) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      calc
        k * (Nat.stirlingSecond n j * k.descFactorial j)
          = Nat.stirlingSecond n j * (k * k.descFactorial j) := by ring
        _ = Nat.stirlingSecond n j * (k.descFactorial (j + 1) + j * k.descFactorial j) := by
          rw [mul_descFactorial_eq]
        _ = Nat.stirlingSecond n j * k.descFactorial (j + 1) +
            j * Nat.stirlingSecond n j * k.descFactorial j := by ring
    rw [h1]
    have hA :
        ∑ j ∈ Finset.range (n + 1), Nat.stirlingSecond n j * k.descFactorial (j + 1) =
        ∑ j ∈ Finset.range (n + 2),
          (if j = 0 then 0 else Nat.stirlingSecond n (j - 1)) * k.descFactorial j := by
      symm
      rw [Finset.sum_range_succ']
      simp
    have hB :
        ∑ j ∈ Finset.range (n + 1), j * Nat.stirlingSecond n j * k.descFactorial j =
        ∑ j ∈ Finset.range (n + 2), j * Nat.stirlingSecond n j * k.descFactorial j := by
      symm
      rw [Finset.sum_range_succ, Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self n)]
      simp
    rw [hA, hB, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    cases j with
    | zero => simp
    | succ j' =>
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, Nat.stirlingSecond_succ_succ]
      ring

private lemma descFactorial_mul_factorial (m j : ℕ) :
    (m + j).descFactorial j * m.factorial = (m + j).factorial := by
  induction j with
  | zero => simp
  | succ j ih =>
    have heq : m + (j + 1) = (m + j) + 1 := by omega
    rw [heq, Nat.succ_descFactorial_succ, Nat.factorial_succ]
    calc
      (m + j + 1) * (m + j).descFactorial j * m.factorial
        = (m + j + 1) * ((m + j).descFactorial j * m.factorial) := by ring
      _ = (m + j + 1) * (m + j).factorial := by rw [ih]

private lemma sum_descFactorial_div_factorial (j N : ℕ) (hN : j ≤ N) :
    ∑ k ∈ Finset.range N, ((k.descFactorial j : ℝ) / (k.factorial : ℝ)) =
    ∑ m ∈ Finset.range (N - j), ((1 : ℝ) / (m.factorial : ℝ)) := by
  have hdisj : Disjoint (Finset.range j) (Finset.Ico j N) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_range] at hx1
    rw [Finset.mem_Ico] at hx2
    omega
  have hunion : Finset.range N = Finset.range j ∪ Finset.Ico j N := by
    ext x
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  rw [hunion, Finset.sum_union hdisj]
  have hlow : ∑ k ∈ Finset.range j, ((k.descFactorial j : ℝ) / (k.factorial : ℝ)) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_range] at hk
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr hk, Nat.cast_zero, zero_div]
  rw [hlow, zero_add]
  refine Finset.sum_nbij (fun k => k - j) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Ico] at hk
    exact Finset.mem_range.mpr (by omega)
  · intro k1 hk1 k2 hk2 heq
    rw [Finset.mem_coe, Finset.mem_Ico] at hk1 hk2
    dsimp only at heq
    omega
  · intro m hm
    rw [Finset.mem_coe, Finset.mem_range] at hm
    refine ⟨m + j, Finset.mem_coe.mpr (Finset.mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
  · intro k hk
    rw [Finset.mem_Ico] at hk
    have hkm : k = (k - j) + j := by omega
    have hfac := descFactorial_mul_factorial (k - j) j
    rw [← hkm] at hfac
    have hfacR : (k.descFactorial j : ℝ) * ((k - j).factorial : ℝ) = (k.factorial : ℝ) := by
      exact_mod_cast hfac
    have hk_ne : (k.factorial : ℝ) ≠ 0 := by positivity
    have hm_ne : ((k - j).factorial : ℝ) ≠ 0 := by positivity
    rw [div_eq_div_iff hk_ne hm_ne, one_mul, hfacR]

private lemma tendsto_sum_inv_factorial :
    Filter.Tendsto (fun N => ∑ m ∈ Finset.range N, ((1 : ℝ) / (m.factorial : ℝ)))
      Filter.atTop (nhds (Real.exp 1)) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)).tendsto_sum_nat
  rw [← Real.exp_eq_exp_ℝ] at h
  simpa only [one_pow] using h

private lemma tendsto_dobinski (n : ℕ) :
    Filter.Tendsto (fun N => ∑ k ∈ Finset.range N, ((k : ℝ) ^ n / (k.factorial : ℝ)))
      Filter.atTop (nhds ((Nat.bell n : ℝ) * Real.exp 1)) := by
  have hfn : ∀ N ≥ n,
      ∑ k ∈ Finset.range N, ((k : ℝ) ^ n / (k.factorial : ℝ)) =
      ∑ j ∈ Finset.range (n + 1),
        (Nat.stirlingSecond n j : ℝ) *
          ∑ m ∈ Finset.range (N - j), ((1 : ℝ) / (m.factorial : ℝ)) := by
    intro N hN
    have h1 :
        ∑ k ∈ Finset.range N, ((k : ℝ) ^ n / (k.factorial : ℝ)) =
        ∑ k ∈ Finset.range N,
          ∑ j ∈ Finset.range (n + 1),
            (Nat.stirlingSecond n j : ℝ) * ((k.descFactorial j : ℝ) / (k.factorial : ℝ)) := by
      apply Finset.sum_congr rfl
      intro k _
      have hpow : ((k : ℝ) ^ n) =
          ∑ j ∈ Finset.range (n + 1), (Nat.stirlingSecond n j : ℝ) * (k.descFactorial j : ℝ) := by
        exact_mod_cast pow_eq_sum_stirlingSecond_descFactorial n k
      rw [hpow, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_div_assoc]
    rw [h1, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [← Finset.mul_sum, sum_descFactorial_div_factorial j N (by omega)]
  have hlim :
      Filter.Tendsto
        (fun N => ∑ j ∈ Finset.range (n + 1),
          (Nat.stirlingSecond n j : ℝ) *
            ∑ m ∈ Finset.range (N - j), ((1 : ℝ) / (m.factorial : ℝ)))
        Filter.atTop
        (nhds (∑ j ∈ Finset.range (n + 1), (Nat.stirlingSecond n j : ℝ) * Real.exp 1)) := by
    refine tendsto_finsetSum _ (fun j _ => ?_)
    refine Filter.Tendsto.const_mul (Nat.stirlingSecond n j : ℝ) ?_
    exact tendsto_sum_inv_factorial.comp (Filter.tendsto_sub_atTop_nat j)
  have htarget :
      ∑ j ∈ Finset.range (n + 1), (Nat.stirlingSecond n j : ℝ) * Real.exp 1 =
      (Nat.bell n : ℝ) * Real.exp 1 := by
    rw [← Finset.sum_mul, bell_eq_sum_stirlingSecond]
    push_cast
    rfl
  rw [htarget] at hlim
  refine Filter.Tendsto.congr' ?_ hlim
  filter_upwards [Filter.eventually_ge_atTop n] with N hN
  exact (hfn N hN).symm

private lemma bell_log_convex {n : ℕ} (hn : 1 ≤ n) :
    Nat.bell n ^ 2 ≤ Nat.bell (n - 1) * Nat.bell (n + 1) := by
  have hcs : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, ((k : ℝ) ^ n / (k.factorial : ℝ))) ^ 2 ≤
      (∑ k ∈ Finset.range N, ((k : ℝ) ^ (n - 1) / (k.factorial : ℝ))) *
      (∑ k ∈ Finset.range N, ((k : ℝ) ^ (n + 1) / (k.factorial : ℝ))) := by
    intro N
    let f : ℕ → ℝ := fun k => Real.sqrt ((k : ℝ) ^ (n - 1) / (k.factorial : ℝ))
    let g : ℕ → ℝ := fun k => Real.sqrt ((k : ℝ) ^ (n + 1) / (k.factorial : ℝ))
    have h0 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N) f g
    have hfg : ∀ k ∈ Finset.range N, f k * g k = (k : ℝ) ^ n / (k.factorial : ℝ) := by
      intro k _
      dsimp only [f, g]
      rw [← Real.sqrt_mul (by positivity)]
      have hexp : (k : ℝ) ^ (n - 1) / (k.factorial : ℝ) * ((k : ℝ) ^ (n + 1) / (k.factorial : ℝ)) =
          ((k : ℝ) ^ n / (k.factorial : ℝ)) ^ 2 := by
        have hadd : (n - 1) + (n + 1) = n + n := by omega
        rw [div_mul_div_comm, ← pow_add, hadd, pow_add, div_pow, sq, sq]
      rw [hexp, Real.sqrt_sq (by positivity)]
    have hf2 : ∀ k ∈ Finset.range N, f k ^ 2 = (k : ℝ) ^ (n - 1) / (k.factorial : ℝ) := by
      intro k _
      exact Real.sq_sqrt (by positivity)
    have hg2 : ∀ k ∈ Finset.range N, g k ^ 2 = (k : ℝ) ^ (n + 1) / (k.factorial : ℝ) := by
      intro k _
      exact Real.sq_sqrt (by positivity)
    rw [Finset.sum_congr rfl hfg, Finset.sum_congr rfl hf2, Finset.sum_congr rfl hg2] at h0
    exact h0
  have hL : Filter.Tendsto
      (fun N => (∑ k ∈ Finset.range N, ((k : ℝ) ^ n / (k.factorial : ℝ))) ^ 2)
      Filter.atTop (nhds (((Nat.bell n : ℝ) * Real.exp 1) ^ 2)) :=
    (tendsto_dobinski n).pow 2
  have hR : Filter.Tendsto
      (fun N => (∑ k ∈ Finset.range N, ((k : ℝ) ^ (n - 1) / (k.factorial : ℝ))) *
        (∑ k ∈ Finset.range N, ((k : ℝ) ^ (n + 1) / (k.factorial : ℝ))))
      Filter.atTop (nhds (((Nat.bell (n - 1) : ℝ) * Real.exp 1) * ((Nat.bell (n + 1) : ℝ) * Real.exp 1))) :=
    (tendsto_dobinski (n - 1)).mul (tendsto_dobinski (n + 1))
  have hineq : ((Nat.bell n : ℝ) * Real.exp 1) ^ 2 ≤
      ((Nat.bell (n - 1) : ℝ) * Real.exp 1) * ((Nat.bell (n + 1) : ℝ) * Real.exp 1) :=
    le_of_tendsto_of_tendsto hL hR (Filter.Eventually.of_forall hcs)
  have hexp_pos : (0 : ℝ) < (Real.exp 1) ^ 2 := by positivity
  have hR_ineq : (Nat.bell n : ℝ) ^ 2 ≤ (Nat.bell (n - 1) : ℝ) * (Nat.bell (n + 1) : ℝ) := by
    have hmul : (Nat.bell n : ℝ) ^ 2 * (Real.exp 1) ^ 2 ≤
        ((Nat.bell (n - 1) : ℝ) * (Nat.bell (n + 1) : ℝ)) * (Real.exp 1) ^ 2 := by
      linarith
    exact le_of_mul_le_mul_right hmul hexp_pos
  exact_mod_cast hR_ineq

private lemma bell_ratio_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Nat.bell a * Nat.bell (b - 1) ≤ Nat.bell (a - 1) * Nat.bell b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_of_eq (mul_comm _ _)
  | succ m hm ih =>
    have hlc := bell_log_convex (n := m) (by omega)
    have hmul :
        Nat.bell m * (Nat.bell a * Nat.bell m) ≤ Nat.bell m * (Nat.bell (a - 1) * Nat.bell (m + 1)) := by
      calc
        Nat.bell m * (Nat.bell a * Nat.bell m)
          = Nat.bell a * Nat.bell m ^ 2 := by ring
        _ ≤ Nat.bell a * (Nat.bell (m - 1) * Nat.bell (m + 1)) := Nat.mul_le_mul_left _ hlc
        _ = (Nat.bell a * Nat.bell (m - 1)) * Nat.bell (m + 1) := by ring
        _ ≤ (Nat.bell (a - 1) * Nat.bell m) * Nat.bell (m + 1) := Nat.mul_le_mul_right _ ih
        _ = Nat.bell m * (Nat.bell (a - 1) * Nat.bell (m + 1)) := by ring
    have hpos : 0 < Nat.bell m := bell_pos m
    exact Nat.le_of_mul_le_mul_left (by simpa [Nat.add_sub_cancel] using hmul) hpos

private lemma bell_mul_le_of_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Nat.bell a * Nat.bell b ≤ Nat.bell (a - 1) * Nat.bell (b + 1) := by
  have h := bell_ratio_mono ha (show a ≤ b + 1 by omega)
  simpa [Nat.add_sub_cancel] using h

private lemma bell_mul_le_endpoint {m r j : ℕ} (hr : r ≤ j) (hjm : j ≤ m - r) (hrm : 2 * r ≤ m) :
    Nat.bell j * Nat.bell (m - j) ≤ Nat.bell r * Nat.bell (m - r) := by
  suffices hhalf : ∀ a : ℕ, r ≤ a → 2 * a ≤ m →
      Nat.bell a * Nat.bell (m - a) ≤ Nat.bell r * Nat.bell (m - r) by
    by_cases hj : 2 * j ≤ m
    · exact hhalf j hr hj
    · have h1 := hhalf (m - j) (by omega) (by omega)
      rw [show m - (m - j) = j by omega, mul_comm] at h1
      exact h1
  intro a har ha2
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le har
  induction d with
  | zero => simp
  | succ d ih =>
    have hstep := bell_mul_le_of_le (a := r + d + 1) (b := m - (r + d + 1)) (by omega) (by omega)
    have hsub1 : r + d + 1 - 1 = r + d := by omega
    have hsub2 : m - (r + d + 1) + 1 = m - (r + d) := by omega
    rw [hsub1, hsub2] at hstep
    exact le_trans hstep (ih (by omega) (by omega))

private lemma bell_mul_step_ge {n0 c : ℕ} (hn0 : 1 ≤ n0)
    (hbase : c * Nat.bell (n0 - 1) ≤ Nat.bell n0) :
    ∀ n ≥ n0, c * Nat.bell (n - 1) ≤ Nat.bell n := by
  intro n hn
  have hmono := bell_ratio_mono hn0 hn
  have hmul :
      Nat.bell (n0 - 1) * (c * Nat.bell (n - 1)) ≤ Nat.bell (n0 - 1) * Nat.bell n := by
    calc
      Nat.bell (n0 - 1) * (c * Nat.bell (n - 1))
        = (c * Nat.bell (n0 - 1)) * Nat.bell (n - 1) := by ring
      _ ≤ Nat.bell n0 * Nat.bell (n - 1) := Nat.mul_le_mul_right _ hbase
      _ ≤ Nat.bell (n0 - 1) * Nat.bell n := hmono
  exact Nat.le_of_mul_le_mul_left hmul (bell_pos (n0 - 1))

/-! ### Part 3: Kaluza's theorem for `1 / bellSeries` and recurrence for `a` -/

private def dSeq : ℕ → ℤ
  | 0 => 0
  | n + 1 =>
    (Nat.bell (n + 1) : ℤ) -
      ∑ k ∈ (Finset.Icc 1 n).attach, dSeq k.1 * (Nat.bell (n + 1 - k.1) : ℤ)
termination_by n => n
decreasing_by
  have hk := (Finset.mem_Icc.mp k.2).2
  omega

private lemma dSeq_zero : dSeq 0 = 0 := by rw [dSeq]

private lemma dSeq_succ (n : ℕ) :
    dSeq (n + 1) = (Nat.bell (n + 1) : ℤ) -
      ∑ k ∈ Finset.Icc 1 n, dSeq k * (Nat.bell (n + 1 - k) : ℤ) := by
  conv_lhs => rw [dSeq]
  rw [Finset.sum_attach (Finset.Icc 1 n) (fun k => dSeq k * (Nat.bell (n + 1 - k) : ℤ))]

private lemma dSeq_eq (n : ℕ) (hn : 1 ≤ n) :
    dSeq n = (Nat.bell n : ℤ) - ∑ k ∈ Finset.Icc 1 (n - 1), dSeq k * (Nat.bell (n - k) : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa [Nat.add_sub_cancel] using dSeq_succ m

private lemma sum_dSeq_mul_bell (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, dSeq k * (Nat.bell (n - k) : ℤ) = (Nat.bell n : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
  rw [hsplit, Finset.sum_insert hnot, Nat.sub_self, Nat.bell_zero, Nat.cast_one, mul_one]
  rw [dSeq_succ]
  ring

private lemma dSeq_nonneg (n : ℕ) : 0 ≤ dSeq n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [dSeq_zero]
    | succ m =>
      cases m with
      | zero =>
        simp [dSeq_succ]
      | succ m' =>
        set N := m' + 2
        have hBm : (Nat.bell (N - 1) : ℤ) =
            ∑ k ∈ Finset.Icc 1 (N - 1), dSeq k * (Nat.bell (N - 1 - k) : ℤ) :=
          (sum_dSeq_mul_bell (N - 1) (by omega)).symm
        have hmul :
            (Nat.bell (N - 1) : ℤ) * dSeq N =
            ∑ k ∈ Finset.Icc 1 (N - 1),
              dSeq k * ((Nat.bell N : ℤ) * (Nat.bell (N - 1 - k) : ℤ) -
                (Nat.bell (N - 1) : ℤ) * (Nat.bell (N - k) : ℤ)) := by
          rw [dSeq_eq N (by omega), mul_sub, Finset.mul_sum]
          conv_lhs => arg 1; rw [hBm]
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro k _
          ring
        have hsum_nn :
            0 ≤ ∑ k ∈ Finset.Icc 1 (N - 1),
              dSeq k * ((Nat.bell N : ℤ) * (Nat.bell (N - 1 - k) : ℤ) -
                (Nat.bell (N - 1) : ℤ) * (Nat.bell (N - k) : ℤ)) := by
          apply Finset.sum_nonneg
          intro k hk
          rw [Finset.mem_Icc] at hk
          have hdk : 0 ≤ dSeq k := ih k (by omega)
          have hmono := bell_ratio_mono (a := N - k) (b := N) (by omega) (by omega)
          have hsub : N - k - 1 = N - 1 - k := by omega
          rw [hsub] at hmono
          have hdiff :
              0 ≤ (Nat.bell N : ℤ) * (Nat.bell (N - 1 - k) : ℤ) -
                (Nat.bell (N - 1) : ℤ) * (Nat.bell (N - k) : ℤ) := by
            have hz : (Nat.bell (N - k) : ℤ) * (Nat.bell (N - 1) : ℤ) ≤
                (Nat.bell (N - 1 - k) : ℤ) * (Nat.bell N : ℤ) := by
              exact_mod_cast hmono
            linarith
          exact mul_nonneg hdk hdiff
        rw [← hmul] at hsum_nn
        have hpos : (0 : ℤ) < (Nat.bell (N - 1) : ℤ) := by exact_mod_cast bell_pos (N - 1)
        nlinarith

private lemma dSeq_le_bell (n : ℕ) : dSeq n ≤ (Nat.bell n : ℤ) := by
  cases n with
  | zero => simp [dSeq_zero]
  | succ m =>
    rw [dSeq_succ]
    have hnn : 0 ≤ ∑ k ∈ Finset.Icc 1 m, dSeq k * (Nat.bell (m + 1 - k) : ℤ) := by
      apply Finset.sum_nonneg
      intro k _
      exact mul_nonneg (dSeq_nonneg k) (Nat.cast_nonneg _)
    linarith

private lemma bell_sub_dSeq_le {n : ℕ} (hn : 1 ≤ n) :
    (Nat.bell n : ℤ) - dSeq n ≤
      ∑ k ∈ Finset.Icc 1 (n - 1), (Nat.bell k : ℤ) * (Nat.bell (n - k) : ℤ) := by
  rw [dSeq_eq n hn, sub_sub_cancel]
  apply Finset.sum_le_sum
  intro k _
  exact mul_le_mul_of_nonneg_right (dSeq_le_bell k) (Nat.cast_nonneg _)

private noncomputable def D_series : PowerSeries ℤ :=
  1 - PowerSeries.mk dSeq

private lemma coeff_D_series (k : ℕ) :
    coeff k D_series = if k = 0 then 1 else -dSeq k := by
  unfold D_series
  rw [map_sub, coeff_one, coeff_mk]
  cases k <;> simp [dSeq_zero]

private lemma bellSeries_mul_D_series : bellSeries * D_series = 1 := by
  ext n
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i bellSeries * coeff j D_series), coeff_one]
  cases n with
  | zero =>
    simp [bellSeries, coeff_D_series]
  | succ m =>
    simp only [Nat.succ_ne_zero, ite_false]
    rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, coeff_D_series, ite_true, mul_one, bellSeries, coeff_mk]
    have hrest :
        ∑ x ∈ Finset.range (m + 1),
          ((Nat.bell x : ℕ) : ℤ) * (if m + 1 - x = 0 then 1 else -dSeq (m + 1 - x)) =
        -∑ k ∈ Finset.Icc 1 (m + 1), dSeq k * (Nat.bell (m + 1 - k) : ℤ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_nbij (fun x => m + 1 - x) ?_ ?_ ?_ ?_
      · intro x hx
        rw [Finset.mem_range] at hx
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro x1 hx1 x2 hx2 heq
        rw [Finset.mem_coe, Finset.mem_range] at hx1 hx2
        dsimp only at heq
        omega
      · intro k hk
        rw [Finset.mem_coe, Finset.mem_Icc] at hk
        exact ⟨m + 1 - k, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), by dsimp only; omega⟩
      · intro x hx
        rw [Finset.mem_range] at hx
        have hne : m + 1 - x ≠ 0 := by omega
        have hsub : m + 1 - (m + 1 - x) = x := by omega
        rw [if_neg hne, hsub]
        ring
    rw [hrest, sum_dSeq_mul_bell (m + 1) (Nat.succ_pos m)]
    ring

private noncomputable def Q_poly (a : ℕ → ℤ) (m : ℕ) : PowerSeries ℤ :=
  ∏ n ∈ Finset.Icc 1 m, (1 - C (a n) * X ^ n)

private lemma Q_poly_zero (a : ℕ → ℤ) : Q_poly a 0 = 1 := by
  simp [Q_poly]

private lemma Q_poly_succ (a : ℕ → ℤ) (m : ℕ) :
    Q_poly a (m + 1) = Q_poly a m * (1 - C (a (m + 1)) * X ^ (m + 1)) := by
  unfold Q_poly
  have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
  rw [hsplit, Finset.prod_insert hnot, mul_comm]

private lemma coeff_Q_poly_zero (a : ℕ → ℤ) (m : ℕ) : coeff 0 (Q_poly a m) = 1 := by
  induction m with
  | zero => simp [Q_poly_zero]
  | succ m ih =>
    rw [Q_poly_succ, coeff_zero_eq_constantCoeff, map_mul, map_sub, map_one, map_mul, map_pow,
      constantCoeff_X, zero_pow (Nat.succ_ne_zero m), mul_zero, sub_zero, mul_one,
      ← coeff_zero_eq_constantCoeff, ih]

private lemma coeff_Q_poly_succ' (a : ℕ → ℤ) (m k : ℕ) :
    coeff k (Q_poly a (m + 1)) =
      coeff k (Q_poly a m) - if m + 1 ≤ k then a (m + 1) * coeff (k - (m + 1)) (Q_poly a m) else 0 := by
  rw [Q_poly_succ, mul_sub, mul_one, map_sub]
  congr 1
  rw [← mul_assoc, mul_comm (Q_poly a m) (C (a (m + 1))), mul_assoc, coeff_C_mul, coeff_mul_X_pow']
  split_ifs <;> ring

private lemma coeff_Q_eq_D {a : ℕ → ℤ} (ha : IsA353944 a) {N k : ℕ} (hk : k ≤ N) :
    coeff k (Q_poly a N) = coeff k D_series := by
  have h1 : Q_poly a N = (Q_poly a N * bellSeries) * D_series := by
    rw [mul_assoc, bellSeries_mul_D_series, mul_one]
  conv_lhs => rw [h1]
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (Q_poly a N * bellSeries) * coeff j D_series)]
  rw [Finset.sum_range_succ']
  have hrest :
      ∑ x ∈ Finset.range k,
        coeff (x + 1) (Q_poly a N * bellSeries) * coeff (k - (x + 1)) D_series = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.mem_range] at hx
    have h0 := ha N (x + 1) (by omega)
    simp only [Nat.succ_ne_zero, ite_false] at h0
    change coeff (x + 1) (Q_poly a N * bellSeries) = 0 at h0
    rw [h0, zero_mul]
  rw [hrest, zero_add]
  have h0 := ha N 0 (Nat.zero_le N)
  simp only [ite_true] at h0
  change coeff 0 (Q_poly a N * bellSeries) = 1 at h0
  rw [h0, one_mul, Nat.sub_zero]

private lemma a_eq_dSeq_add_coeff_Q {a : ℕ → ℤ} (ha : IsA353944 a) {m : ℕ} (hm : 1 ≤ m) :
    a m = dSeq m + coeff m (Q_poly a (m - 1)) := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hD := coeff_Q_eq_D ha (N := m' + 1) (k := m' + 1) (le_refl _)
  rw [coeff_D_series] at hD
  simp only [Nat.succ_ne_zero, ite_false] at hD
  rw [coeff_Q_poly_succ' a m' (m' + 1)] at hD
  simp only [le_refl, ite_true, Nat.sub_self, coeff_Q_poly_zero, mul_one, Nat.add_sub_cancel] at hD ⊢
  linarith

private lemma a_one {a : ℕ → ℤ} (ha : IsA353944 a) : a 1 = 1 := by
  have h := a_eq_dSeq_add_coeff_Q ha (m := 1) (le_refl 1)
  simp [Q_poly_zero, dSeq_succ] at h
  exact h

private lemma a_two {a : ℕ → ℤ} (ha : IsA353944 a) : a 2 = 1 := by
  have h := a_eq_dSeq_add_coeff_Q ha (m := 2) (by omega)
  have hQ1 : coeff 2 (Q_poly a 1) = 0 := by
    rw [coeff_Q_poly_succ' a 0 2]
    simp [Q_poly_zero]
  rw [show 2 - 1 = 1 by rfl, hQ1, add_zero] at h
  have hd2 : dSeq 2 = 1 := by
    rw [dSeq_succ 1, Finset.Icc_self, Finset.sum_singleton]
    simp [dSeq_succ]
  rw [hd2] at h
  exact h

/-! ### Part 4: Explicit majorant `M_poly` and inductive bound `|a m| ≤ cSeq m` -/

private def cSeq (j : ℕ) : ℕ :=
  if j = 0 then 0
  else if j ≤ 2 then 1
  else 2 * Nat.bell j

private noncomputable def M_poly (m : ℕ) : PowerSeries ℕ :=
  ∏ j ∈ Finset.Icc 1 m, (1 + C (cSeq j) * X ^ j)

private lemma M_poly_zero : M_poly 0 = 1 := by
  simp [M_poly]

private lemma M_poly_succ (m : ℕ) :
    M_poly (m + 1) = M_poly m * (1 + C (cSeq (m + 1)) * X ^ (m + 1)) := by
  unfold M_poly
  have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
  rw [hsplit, Finset.prod_insert hnot, mul_comm]

private lemma coeff_M_poly_zero (m : ℕ) : coeff 0 (M_poly m) = 1 := by
  induction m with
  | zero => simp [M_poly_zero]
  | succ m ih =>
    rw [M_poly_succ, coeff_zero_eq_constantCoeff, map_mul, map_add, map_one, map_mul, map_pow,
      constantCoeff_X, zero_pow (Nat.succ_ne_zero m), mul_zero, add_zero, mul_one,
      ← coeff_zero_eq_constantCoeff, ih]

private lemma coeff_M_poly_succ (m k : ℕ) :
    coeff k (M_poly (m + 1)) =
      coeff k (M_poly m) + if m + 1 ≤ k then cSeq (m + 1) * coeff (k - (m + 1)) (M_poly m) else 0 := by
  rw [M_poly_succ, mul_add, mul_one, map_add]
  congr 1
  rw [← mul_assoc, mul_comm (M_poly m) (C (cSeq (m + 1))), mul_assoc, coeff_C_mul, coeff_mul_X_pow']
  split_ifs <;> ring

private lemma coeff_M_poly_mono {m1 m2 k : ℕ} (h : m1 ≤ m2) :
    coeff k (M_poly m1) ≤ coeff k (M_poly m2) := by
  induction m2, h using Nat.le_induction with
  | base => exact le_refl _
  | succ m _ ih =>
    rw [coeff_M_poly_succ]
    exact le_trans ih (Nat.le_add_right _ _)

private lemma coeff_M_poly_eq_of_le {m k : ℕ} (h : k ≤ m) :
    coeff k (M_poly m) = coeff k (M_poly k) := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ r hr ih =>
    rw [coeff_M_poly_succ, if_neg (by omega), add_zero, ih]

private lemma coeff_M_poly_le_diag (m k : ℕ) :
    coeff k (M_poly m) ≤ coeff k (M_poly k) := by
  by_cases h : m ≤ k
  · exact coeff_M_poly_mono h
  · rw [coeff_M_poly_eq_of_le (by omega)]

private lemma coeff_M_poly_telescope (r k : ℕ) (hk : 1 ≤ k) :
    coeff k (M_poly r) =
      ∑ j ∈ Finset.Icc 1 (min r k), cSeq j * coeff (k - j) (M_poly (j - 1)) := by
  induction r with
  | zero =>
    simp [M_poly_zero, show k ≠ 0 by omega]
  | succ r ih =>
    rw [coeff_M_poly_succ, ih]
    by_cases hrk : r + 1 ≤ k
    · rw [if_pos hrk, min_eq_left hrk, min_eq_left (show r ≤ k by omega)]
      have hsplit : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : r + 1 ∉ Finset.Icc 1 r := by simp
      rw [hsplit, Finset.sum_insert hnot, Nat.add_sub_cancel, add_comm]
    · rw [if_neg hrk, add_zero, min_eq_right (by omega), min_eq_right (by omega)]

private lemma natAbs_coeff_Q_le_M {a : ℕ → ℤ} {m : ℕ}
    (hbound : ∀ j ∈ Finset.Icc 1 m, (a j).natAbs ≤ cSeq j) :
    ∀ k : ℕ, (coeff k (Q_poly a m)).natAbs ≤ coeff k (M_poly m) := by
  induction m with
  | zero =>
    intro k
    rw [Q_poly_zero, M_poly_zero, coeff_one, coeff_one]
    cases k <;> simp
  | succ m ih =>
    intro k
    have hprev := ih (fun j hj => hbound j (Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hj).1, le_trans (Finset.mem_Icc.mp hj).2 (Nat.le_succ m)⟩))
    rw [coeff_Q_poly_succ', coeff_M_poly_succ]
    have htri : ∀ x y : ℤ, (x - y).natAbs ≤ x.natAbs + y.natAbs := fun x y => by
      have h := Int.natAbs_add_le x (-y)
      simpa [sub_eq_add_neg] using h
    refine le_trans (htri _ _) (Nat.add_le_add (hprev k) ?_)
    split_ifs with hle
    · rw [Int.natAbs_mul]
      exact Nat.mul_le_mul
        (hbound (m + 1) (Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩))
        (hprev (k - (m + 1)))
    · simp

/-! ### Fast DP verification of small values (`m ≤ 19`) and Bell ratio checkpoints -/

private def listSum : List ℕ → ℕ
  | [] => 0
  | x :: xs => x + listSum xs

private lemma listSum_map_range (N : ℕ) (f : ℕ → ℕ) :
    listSum ((List.range N).map f) = ∑ i ∈ Finset.range N, f i := by
  induction N with
  | zero => simp [listSum]
  | succ N ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, Finset.sum_range_succ, ← ih]
    suffices h : ∀ L : List ℕ, ∀ x : ℕ, listSum (L ++ [x]) = listSum L + x from h _ _
    intro L x
    induction L with
    | nil => simp [listSum]
    | cons a t iht => simp [listSum, iht, add_assoc]

private def chooseRow : ℕ → List ℕ
  | 0 => [1]
  | n + 1 =>
    let r := chooseRow n
    (List.range (n + 2)).map fun j =>
      if j = 0 then 1 else r.getD (j - 1) 0 + r.getD j 0

private lemma getD_map_range (N k : ℕ) (f : ℕ → ℕ) :
    ((List.range N).map f).getD k 0 = if k < N then f k else 0 := by
  by_cases hk : k < N <;> simp [List.getD_eq_getElem?_getD, hk]

private lemma chooseRow_getD (n : ℕ) :
    ∀ j : ℕ, (chooseRow n).getD j 0 = n.choose j := by
  induction n with
  | zero =>
    intro j
    cases j with
    | zero => rfl
    | succ j' => simp [chooseRow]
  | succ n ih =>
    intro j
    dsimp only [chooseRow]
    rw [getD_map_range]
    by_cases hj : j < n + 2
    · rw [if_pos hj]
      cases j with
      | zero => simp
      | succ j' =>
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, ih, Nat.choose_succ_succ]
    · rw [if_neg hj, Nat.choose_eq_zero_of_lt (by omega)]

private def bellList : ℕ → List ℕ
  | 0 => [1]
  | n + 1 =>
    let L := bellList n
    let r := chooseRow n
    let next := listSum ((List.range (n + 1)).map fun j => r.getD j 0 * L.getD j 0)
    L ++ [next]

private lemma bellList_length (n : ℕ) : (bellList n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bellList, ih]

private lemma bellList_getD (n : ℕ) :
    ∀ k ≤ n, (bellList n).getD k 0 = Nat.bell k := by
  induction n with
  | zero =>
    intro k hk
    have : k = 0 := by omega
    subst this
    simp [bellList]
  | succ n ih =>
    intro k hk
    dsimp only [bellList]
    by_cases hkn : k ≤ n
    · rw [List.getD_eq_getElem?_getD]
      have hlt : k < (bellList n).length := by rw [bellList_length]; omega
      rw [List.getElem?_append_left hlt]
      simpa [List.getD_eq_getElem?_getD] using ih k hkn
    · rw [List.getD_eq_getElem?_getD]
      have hkeq : k = n + 1 := by omega
      subst hkeq
      have hlen : (bellList n).length = n + 1 := bellList_length n
      rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
      simp only [List.getElem?_cons_zero, Option.getD_some]
      rw [listSum_map_range, bell_succ_rev]
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mem_range] at hj
      rw [chooseRow_getD, ih j (by omega)]

private def cFast (B : List ℕ) (j : ℕ) : ℕ :=
  if j = 0 then 0
  else if j ≤ 2 then 1
  else 2 * B.getD j 0

private def M_step (c j N : ℕ) (L : List ℕ) : List ℕ :=
  (List.range (N + 1)).map fun k =>
    L.getD k 0 + if j ≤ k then c * L.getD (k - j) 0 else 0

private def M_list (B : List ℕ) (N : ℕ) : ℕ → List ℕ
  | 0 => 1 :: List.replicate N 0
  | m + 1 => M_step (cFast B (m + 1)) (m + 1) N (M_list B N m)

private lemma M_list_getD {B : List ℕ} {N : ℕ}
    (hB : ∀ j ≤ N, B.getD j 0 = Nat.bell j) :
    ∀ m ≤ N, ∀ k ≤ N, (M_list B N m).getD k 0 = coeff k (M_poly m) := by
  intro m
  induction m with
  | zero =>
    intro _ k hk
    rw [M_poly_zero, coeff_one]
    cases k with
    | zero => rfl
    | succ k' =>
      simp only [M_list, Nat.succ_ne_zero, ite_false, List.getD_eq_getElem?_getD,
        List.getElem?_cons_succ, List.getElem?_replicate]
      split_ifs <;> rfl
  | succ m ih =>
    intro hm k hk
    dsimp only [M_list, M_step]
    rw [getD_map_range, if_pos (by omega), coeff_M_poly_succ]
    have hc : cFast B (m + 1) = cSeq (m + 1) := by
      unfold cFast cSeq
      rw [hB (m + 1) hm]
    rw [hc, ih (by omega) k hk]
    split_ifs with hle
    · rw [ih (by omega) (k - (m + 1)) (by omega)]
    · rfl

private lemma small_checks :
    let B := bellList 19
    ((List.range 19).all fun i =>
        let m := i + 1
        (M_list B 19 (m - 1)).getD m 0 ≤ B.getD m 0) = true ∧
    6 * B.getD 11 0 ≤ B.getD 12 0 ∧
    5 * B.getD 9 0 ≤ B.getD 10 0 ∧
    4 * B.getD 6 0 ≤ B.getD 7 0 := by
  decide

private lemma coeff_M_poly_le_bell_small {m : ℕ} (hm1 : 1 ≤ m) (hm19 : m ≤ 19) :
    coeff m (M_poly (m - 1)) ≤ Nat.bell m := by
  have hchk := small_checks.1
  rw [List.all_eq_true] at hchk
  have hmem : m - 1 ∈ List.range 19 := List.mem_range.mpr (by omega)
  have hle := of_decide_eq_true (hchk (m - 1) hmem)
  have hm_eq : m - 1 + 1 = m := by omega
  simp only [hm_eq] at hle
  rw [M_list_getD (fun j hj => bellList_getD 19 j hj) (m - 1) (by omega) m hm19,
    bellList_getD 19 m hm19] at hle
  exact hle

private lemma bell_step_ge_six {n : ℕ} (hn : 12 ≤ n) :
    6 * Nat.bell (n - 1) ≤ Nat.bell n := by
  have hbase : 6 * Nat.bell 11 ≤ Nat.bell 12 := by
    have h := small_checks.2.1
    rw [bellList_getD 19 11 (by omega), bellList_getD 19 12 (by omega)] at h
    exact h
  exact bell_mul_step_ge (n0 := 12) (by omega) hbase n hn

private lemma bell_step_ge_five {n : ℕ} (hn : 10 ≤ n) :
    5 * Nat.bell (n - 1) ≤ Nat.bell n := by
  have hbase : 5 * Nat.bell 9 ≤ Nat.bell 10 := by
    have h := small_checks.2.2.1
    rw [bellList_getD 19 9 (by omega), bellList_getD 19 10 (by omega)] at h
    exact h
  exact bell_mul_step_ge (n0 := 10) (by omega) hbase n hn

private lemma bell_step_ge_four {n : ℕ} (hn : 7 ≤ n) :
    4 * Nat.bell (n - 1) ≤ Nat.bell n := by
  have hbase : 4 * Nat.bell 6 ≤ Nat.bell 7 := by
    have h := small_checks.2.2.2
    rw [bellList_getD 19 6 (by omega), bellList_getD 19 7 (by omega)] at h
    exact h
  exact bell_mul_step_ge (n0 := 7) (by omega) hbase n hn

private lemma bell_three : Nat.bell 3 = 5 := by
  rw [← bellList_getD 19 3 (by omega)]; decide

private lemma bell_four : Nat.bell 4 = 15 := by
  rw [← bellList_getD 19 4 (by omega)]; decide

private lemma coeff_M_poly_zero_of_gt {m k : ℕ} :
    (m = 0 ∧ 1 ≤ k) ∨ (m = 1 ∧ 2 ≤ k) ∨ (m = 2 ∧ 4 ≤ k) → coeff k (M_poly m) = 0 := by
  rintro (⟨rfl, hk⟩ | ⟨rfl, hk⟩ | ⟨rfl, hk⟩)
  · rw [M_poly_zero, coeff_one, if_neg (by omega)]
  · rw [coeff_M_poly_succ 0 k, M_poly_zero, coeff_one, coeff_one,
      if_neg (by omega), if_pos (by omega), if_neg (by omega), mul_zero, add_zero]
  · rw [coeff_M_poly_succ 1 k, if_pos (by omega)]
    have h1 : coeff k (M_poly 1) = 0 := by
      rw [coeff_M_poly_succ 0 k, M_poly_zero, coeff_one, coeff_one,
        if_neg (by omega), if_pos (by omega), if_neg (by omega), mul_zero, add_zero]
    have h2 : coeff (k - 2) (M_poly 1) = 0 := by
      rw [coeff_M_poly_succ 0 (k - 2), M_poly_zero, coeff_one, coeff_one,
        if_neg (by omega), if_pos (by omega), if_neg (by omega), mul_zero, add_zero]
    rw [h1, h2, mul_zero, add_zero]

private lemma coeff_M_poly_one_of_ge {r : ℕ} (hr : 1 ≤ r) : coeff 1 (M_poly r) = 1 := by
  rw [coeff_M_poly_eq_of_le hr, coeff_M_poly_succ 0 1, M_poly_zero]
  simp [cSeq]

private lemma coeff_M_poly_two_of_ge {r : ℕ} (hr : 2 ≤ r) : coeff 2 (M_poly r) = 1 := by
  rw [coeff_M_poly_eq_of_le hr, coeff_M_poly_succ 1 2, coeff_M_poly_succ 0 2,
    coeff_M_poly_zero, M_poly_zero]
  simp [cSeq]

private lemma coeff_M_poly_three_of_ge {r : ℕ} (hr : 3 ≤ r) : coeff 3 (M_poly r) = 11 := by
  rw [coeff_M_poly_eq_of_le hr, coeff_M_poly_succ 2 3, coeff_M_poly_succ 1 3,
    coeff_M_poly_succ 0 3, M_poly_zero]
  have h1 : coeff 1 (M_poly 1) = 1 := coeff_M_poly_one_of_ge (le_refl 1)
  have h0 : coeff 0 (M_poly 2) = 1 := coeff_M_poly_zero 2
  rw [h1, h0]
  simp [cSeq, bell_three]

private lemma bell_lower_three_terms {m : ℕ} (hm : 4 ≤ m) :
    (m - 1) * Nat.bell (m - 2) + (m - 1).choose 2 * Nat.bell (m - 3) +
      (m - 1).choose 3 * Nat.bell (m - 4) ≤ Nat.bell m := by
  have hm_eq : m = (m - 1) + 1 := by omega
  conv_rhs => rw [hm_eq, Nat.bell_succ]
  set S : Finset ℕ := {1, 2, 3}
  have hsub : S ⊆ Finset.Iic (m - 1) := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    exact Finset.mem_Iic.mpr (by omega)
  have hle := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun i => (m - 1).choose i * (m - 1 - i).bell) hsub (fun _ _ _ => Nat.zero_le _)
  have hsum :
      ∑ i ∈ S, (m - 1).choose i * (m - 1 - i).bell =
      (m - 1) * Nat.bell (m - 2) + (m - 1).choose 2 * Nat.bell (m - 3) +
        (m - 1).choose 3 * Nat.bell (m - 4) := by
    simp only [S]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [Nat.choose_one_right, show m - 1 - 1 = m - 2 by omega,
      show m - 1 - 2 = m - 3 by omega, show m - 1 - 3 = m - 4 by omega]
    ring
  rw [hsum] at hle
  exact hle

private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 2
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial_two, mul_one,
    Nat.sub_zero] at h
  rw [← h]
  ring

private lemma six_mul_choose_three (n : ℕ) : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose n 3
  have hf3 : (3 : ℕ).factorial = 6 := by decide
  rw [hf3] at h
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.sub_zero] at h
  rw [← h]
  ring

private lemma analytic_bound_ge_20 {m : ℕ} (hm : 20 ≤ m) :
    2 * Nat.bell (m - 1) + 2 * Nat.bell (m - 2) + 22 * Nat.bell (m - 3) +
      90 * (m - 7) * Nat.bell (m - 4) ≤ Nat.bell m := by
  have h6 : 6 * Nat.bell (m - 1) ≤ Nat.bell m := bell_step_ge_six (by omega)
  have h5 : 5 * Nat.bell (m - 3) ≤ Nat.bell (m - 2) := by
    have := bell_step_ge_five (n := m - 2) (by omega)
    simpa [show m - 2 - 1 = m - 3 by omega] using this
  have h4 : 4 * Nat.bell (m - 4) ≤ Nat.bell (m - 3) := by
    have := bell_step_ge_four (n := m - 3) (by omega)
    simpa [show m - 3 - 1 = m - 4 by omega] using this
  have h20 : 20 * Nat.bell (m - 4) ≤ Nat.bell (m - 2) := by omega
  have h3t := bell_lower_three_terms (m := m) (by omega)
  have hc2 : 2 * (m - 1).choose 2 = (m - 1) * (m - 2) := by
    simpa [show m - 1 - 1 = m - 2 by omega] using two_mul_choose_two (m - 1)
  have hc3 : 6 * (m - 1).choose 3 = (m - 1) * (m - 2) * (m - 3) := by
    simpa [show m - 1 - 1 = m - 2 by omega, show m - 1 - 2 = m - 3 by omega]
      using six_mul_choose_three (m - 1)
  -- Compare 9 * Nat.bell m against 9 * LHS
  -- Copy 1 (3 * B_m): 18 * B_{m-1} <= 3 * B_m
  -- Copies 2..3 (6 * B_m): 6*(m-1)*B_{m-2} + 6*C(m-1,2)*B_{m-3} + 6*C(m-1,3)*B_{m-4} <= 6 * B_m
  have hpoly :
      810 * (m - 7) ≤
      (6 * (m - 1) - 18) * 20 + (3 * ((m - 1) * (m - 2)) - 198) * 4 +
        (m - 1) * (m - 2) * (m - 3) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    have h1 : 20 + k - 1 = k + 19 := by omega
    have h2 : 20 + k - 2 = k + 18 := by omega
    have h3 : 20 + k - 3 = k + 17 := by omega
    have h7 : 20 + k - 7 = k + 13 := by omega
    rw [h1, h2, h3, h7]
    have hsub1 : 6 * (k + 19) - 18 = 6 * k + 96 := by omega
    have hsub2 : 3 * ((k + 19) * (k + 18)) - 198 = 3 * k * k + 111 * k + 828 := by
      have : 3 * ((k + 19) * (k + 18)) = (3 * k * k + 111 * k + 828) + 198 := by ring
      omega
    rw [hsub1, hsub2]
    nlinarith
  have h6Bm :
      18 * Nat.bell (m - 2) + 198 * Nat.bell (m - 3) + 810 * (m - 7) * Nat.bell (m - 4) ≤
      6 * Nat.bell m := by
    have h1 : 6 * (m - 1) * Nat.bell (m - 2) =
        18 * Nat.bell (m - 2) + (6 * (m - 1) - 18) * Nat.bell (m - 2) := by
      have : 18 ≤ 6 * (m - 1) := by omega
      calc
        6 * (m - 1) * Nat.bell (m - 2) = (18 + (6 * (m - 1) - 18)) * Nat.bell (m - 2) := by
          rw [Nat.add_sub_cancel' this]
        _ = 18 * Nat.bell (m - 2) + (6 * (m - 1) - 18) * Nat.bell (m - 2) := add_mul _ _ _
    have h2 : 6 * (m - 1).choose 2 * Nat.bell (m - 3) =
        198 * Nat.bell (m - 3) + (3 * ((m - 1) * (m - 2)) - 198) * Nat.bell (m - 3) := by
      have hge : 198 ≤ 3 * ((m - 1) * (m - 2)) := by
        have : 19 ≤ m - 1 := by omega
        have : 18 ≤ m - 2 := by omega
        nlinarith
      calc
        6 * (m - 1).choose 2 * Nat.bell (m - 3)
          = (3 * (2 * (m - 1).choose 2)) * Nat.bell (m - 3) := by ring
        _ = (3 * ((m - 1) * (m - 2))) * Nat.bell (m - 3) := by rw [hc2]
        _ = (198 + (3 * ((m - 1) * (m - 2)) - 198)) * Nat.bell (m - 3) := by
          rw [Nat.add_sub_cancel' hge]
        _ = 198 * Nat.bell (m - 3) + (3 * ((m - 1) * (m - 2)) - 198) * Nat.bell (m - 3) :=
          add_mul _ _ _
    have h3 : 6 * (m - 1).choose 3 * Nat.bell (m - 4) =
        (m - 1) * (m - 2) * (m - 3) * Nat.bell (m - 4) := by rw [hc3]
    have hmul6 :
        6 * (m - 1) * Nat.bell (m - 2) + 6 * (m - 1).choose 2 * Nat.bell (m - 3) +
          6 * (m - 1).choose 3 * Nat.bell (m - 4) ≤ 6 * Nat.bell m := by
      have := Nat.mul_le_mul_left 6 h3t
      linarith
    have htail :
        810 * (m - 7) * Nat.bell (m - 4) ≤
        (6 * (m - 1) - 18) * Nat.bell (m - 2) +
        (3 * ((m - 1) * (m - 2)) - 198) * Nat.bell (m - 3) +
        (m - 1) * (m - 2) * (m - 3) * Nat.bell (m - 4) := by
      calc
        810 * (m - 7) * Nat.bell (m - 4)
          ≤ ((6 * (m - 1) - 18) * 20 + (3 * ((m - 1) * (m - 2)) - 198) * 4 +
              (m - 1) * (m - 2) * (m - 3)) * Nat.bell (m - 4) := Nat.mul_le_mul_right _ hpoly
        _ = (6 * (m - 1) - 18) * (20 * Nat.bell (m - 4)) +
            (3 * ((m - 1) * (m - 2)) - 198) * (4 * Nat.bell (m - 4)) +
            (m - 1) * (m - 2) * (m - 3) * Nat.bell (m - 4) := by ring
        _ ≤ (6 * (m - 1) - 18) * Nat.bell (m - 2) +
            (3 * ((m - 1) * (m - 2)) - 198) * Nat.bell (m - 3) +
            (m - 1) * (m - 2) * (m - 3) * Nat.bell (m - 4) := by
          exact Nat.add_le_add_right
            (Nat.add_le_add (Nat.mul_le_mul_left _ h20) (Nat.mul_le_mul_left _ h4)) _
    linarith
  linarith

private lemma coeff_M_poly_pred_le_bell (m : ℕ) (hm : 1 ≤ m) :
    coeff m (M_poly (m - 1)) ≤ Nat.bell m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hsm : m ≤ 19
    · exact coeff_M_poly_le_bell_small hm hsm
    · have hm20 : 20 ≤ m := by omega
      have hdiag : ∀ t < m, coeff t (M_poly t) ≤ 3 * Nat.bell t := by
        intro t ht
        cases t with
        | zero =>
          simp [M_poly_zero]
        | succ t' =>
          rw [coeff_M_poly_succ, if_pos (le_refl _), Nat.sub_self, coeff_M_poly_zero, mul_one]
          have hprev := ih (t' + 1) ht (Nat.succ_pos t')
          have hc : cSeq (t' + 1) ≤ 2 * Nat.bell (t' + 1) := by
            unfold cSeq
            by_cases h2 : t' + 1 ≤ 2
            · rw [if_neg (Nat.succ_ne_zero t'), if_pos h2]
              have := bell_pos (t' + 1)
              omega
            · rw [if_neg (Nat.succ_ne_zero t'), if_neg h2]
          simp only [Nat.add_sub_cancel] at hprev
          omega
      rw [coeff_M_poly_telescope (m - 1) m (by omega), min_eq_left (by omega)]
      -- Split Icc 1 (m - 1) into {1, 2, 3}, Icc 4 (m - 4), {m - 3, m - 2, m - 1}
      have hsplit :
          Finset.Icc 1 (m - 1) =
          insert 1 (insert 2 (insert 3
            (insert (m - 3) (insert (m - 2) (insert (m - 1) (Finset.Icc 4 (m - 4))))))) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hsplit]
      rw [Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp; omega),
        Finset.sum_insert (by simp; omega)]
      have hz1 : coeff (m - 1) (M_poly 0) = 0 := coeff_M_poly_zero_of_gt (Or.inl ⟨rfl, by omega⟩)
      have hz2 : coeff (m - 2) (M_poly 1) = 0 :=
        coeff_M_poly_zero_of_gt (Or.inr (Or.inl ⟨rfl, by omega⟩))
      have hz3 : coeff (m - 3) (M_poly 2) = 0 :=
        coeff_M_poly_zero_of_gt (Or.inr (Or.inr ⟨rfl, by omega⟩))
      have hcm1 : cSeq (m - 1) = 2 * Nat.bell (m - 1) := by
        unfold cSeq; rw [if_neg (by omega), if_neg (by omega)]
      have hcm2 : cSeq (m - 2) = 2 * Nat.bell (m - 2) := by
        unfold cSeq; rw [if_neg (by omega), if_neg (by omega)]
      have hcm3 : cSeq (m - 3) = 2 * Nat.bell (m - 3) := by
        unfold cSeq; rw [if_neg (by omega), if_neg (by omega)]
      have htop1 : coeff (m - (m - 1)) (M_poly (m - 1 - 1)) = 1 := by
        rw [show m - (m - 1) = 1 by omega]
        exact coeff_M_poly_one_of_ge (by omega)
      have htop2 : coeff (m - (m - 2)) (M_poly (m - 2 - 1)) = 1 := by
        rw [show m - (m - 2) = 2 by omega]
        exact coeff_M_poly_two_of_ge (by omega)
      have htop3 : coeff (m - (m - 3)) (M_poly (m - 3 - 1)) = 11 := by
        rw [show m - (m - 3) = 3 by omega]
        exact coeff_M_poly_three_of_ge (by omega)
      have hmid :
          ∑ j ∈ Finset.Icc 4 (m - 4), cSeq j * coeff (m - j) (M_poly (j - 1)) ≤
          90 * (m - 7) * Nat.bell (m - 4) := by
        calc
          ∑ j ∈ Finset.Icc 4 (m - 4), cSeq j * coeff (m - j) (M_poly (j - 1))
            ≤ ∑ _j ∈ Finset.Icc 4 (m - 4), 90 * Nat.bell (m - 4) := by
              apply Finset.sum_le_sum
              intro j hj
              rw [Finset.mem_Icc] at hj
              have hcj : cSeq j = 2 * Nat.bell j := by
                unfold cSeq; rw [if_neg (by omega), if_neg (by omega)]
              have hMj : coeff (m - j) (M_poly (j - 1)) ≤ 3 * Nat.bell (m - j) :=
                le_trans (coeff_M_poly_le_diag (j - 1) (m - j)) (hdiag (m - j) (by omega))
              have hprod : Nat.bell j * Nat.bell (m - j) ≤ 15 * Nat.bell (m - 4) := by
                have := bell_mul_le_endpoint (m := m) (r := 4) (j := j) hj.1 hj.2 (by omega)
                rwa [bell_four] at this
              rw [hcj]
              calc
                2 * Nat.bell j * coeff (m - j) (M_poly (j - 1))
                  ≤ 2 * Nat.bell j * (3 * Nat.bell (m - j)) := Nat.mul_le_mul_left _ hMj
                _ = 6 * (Nat.bell j * Nat.bell (m - j)) := by ring
                _ ≤ 6 * (15 * Nat.bell (m - 4)) := Nat.mul_le_mul_left 6 hprod
                _ = 90 * Nat.bell (m - 4) := by ring
          _ = 90 * (m - 7) * Nat.bell (m - 4) := by
            rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, show m - 4 + 1 - 4 = m - 7 by omega]
            ring
      rw [show 1 - 1 = 0 by rfl, show 2 - 1 = 1 by rfl, show 3 - 1 = 2 by rfl,
        hz1, hz2, hz3, hcm1, hcm2, hcm3, htop1, htop2, htop3]
      have htotal :
          cSeq 1 * 0 + (cSeq 2 * 0 + (cSeq 3 * 0 +
            (2 * Nat.bell (m - 3) * 11 + (2 * Nat.bell (m - 2) * 1 + (2 * Nat.bell (m - 1) * 1 +
              ∑ j ∈ Finset.Icc 4 (m - 4), cSeq j * coeff (m - j) (M_poly (j - 1))))))) ≤
          2 * Nat.bell (m - 1) + 2 * Nat.bell (m - 2) + 22 * Nat.bell (m - 3) +
            90 * (m - 7) * Nat.bell (m - 4) := by
        linarith
      exact le_trans htotal (analytic_bound_ge_20 hm20)

private lemma coeff_M_poly_diag_le (t : ℕ) :
    coeff t (M_poly t) ≤ 3 * Nat.bell t := by
  cases t with
  | zero => simp [M_poly_zero]
  | succ t' =>
    rw [coeff_M_poly_succ, if_pos (le_refl _), Nat.sub_self, coeff_M_poly_zero, mul_one]
    have hprev := coeff_M_poly_pred_le_bell (t' + 1) (Nat.succ_pos t')
    have hc : cSeq (t' + 1) ≤ 2 * Nat.bell (t' + 1) := by
      unfold cSeq
      by_cases h2 : t' + 1 ≤ 2
      · rw [if_neg (Nat.succ_ne_zero t'), if_pos h2]
        have := bell_pos (t' + 1)
        omega
      · rw [if_neg (Nat.succ_ne_zero t'), if_neg h2]
    simp only [Nat.add_sub_cancel] at hprev
    omega

private lemma a_natAbs_le_cSeq {a : ℕ → ℤ} (ha : IsA353944 a) :
    ∀ m ≥ 1, (a m).natAbs ≤ cSeq m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    by_cases hm1 : m = 1
    · subst hm1; rw [a_one ha]; decide
    · by_cases hm2 : m = 2
      · subst hm2; rw [a_two ha]; decide
      · have hm3 : 3 ≤ m := by omega
        have hprev : ∀ j ∈ Finset.Icc 1 (m - 1), (a j).natAbs ≤ cSeq j := by
          intro j hj
          rw [Finset.mem_Icc] at hj
          exact ih j (by omega) hj.1
        have hQ := natAbs_coeff_Q_le_M hprev m
        have hM := coeff_M_poly_pred_le_bell m hm
        have heq := a_eq_dSeq_add_coeff_Q ha hm
        have hd_abs : (dSeq m).natAbs ≤ Nat.bell m := by
          have hnn := dSeq_nonneg m
          have hle := dSeq_le_bell m
          omega
        have hc : cSeq m = 2 * Nat.bell m := by
          unfold cSeq; rw [if_neg (by omega), if_neg (by omega)]
        rw [hc, heq]
        exact le_trans (Int.natAbs_add_le _ _) (by omega)

/-! ### Part 5: Asymptotic error bound and final equivalence `a(n) ~ Bell(n)` -/

private lemma error_bound_ge_six {a : ℕ → ℤ} (ha : IsA353944 a) {m : ℕ} (hm : 6 ≤ m) :
    (a m - (Nat.bell m : ℤ)).natAbs ≤ 10 * Nat.bell (m - 1) + 35 * m * Nat.bell (m - 3) := by
  have heq := a_eq_dSeq_add_coeff_Q ha (m := m) (by omega)
  have hsub : a m - (Nat.bell m : ℤ) = coeff m (Q_poly a (m - 1)) - ((Nat.bell m : ℤ) - dSeq m) := by
    linarith
  have htri : (a m - (Nat.bell m : ℤ)).natAbs ≤
      (coeff m (Q_poly a (m - 1))).natAbs + ((Nat.bell m : ℤ) - dSeq m).natAbs := by
    rw [hsub, sub_eq_add_neg]
    have h := Int.natAbs_add_le (coeff m (Q_poly a (m - 1))) (-((Nat.bell m : ℤ) - dSeq m))
    rwa [Int.natAbs_neg] at h
  have hQ_le : (coeff m (Q_poly a (m - 1))).natAbs ≤ coeff m (M_poly (m - 1)) :=
    natAbs_coeff_Q_le_M (fun j hj => a_natAbs_le_cSeq ha j (Finset.mem_Icc.mp hj).1) m
  have hBsub_nn : 0 ≤ (Nat.bell m : ℤ) - dSeq m := by
    have := dSeq_le_bell m; linarith
  have hBsub_le :
      ((Nat.bell m : ℤ) - dSeq m).natAbs ≤
      ∑ j ∈ Finset.Icc 1 (m - 1), Nat.bell j * Nat.bell (m - j) := by
    have h1 := bell_sub_dSeq_le (n := m) (by omega)
    have hcast :
        (((Nat.bell m : ℤ) - dSeq m).natAbs : ℤ) ≤
        ((∑ j ∈ Finset.Icc 1 (m - 1), Nat.bell j * Nat.bell (m - j) : ℕ) : ℤ) := by
      rw [Int.natAbs_of_nonneg hBsub_nn]
      simpa [Nat.cast_sum, Nat.cast_mul] using h1
    exact_mod_cast hcast
  -- Bound ∑_{j=1}^{m-1} B_j * B_{m-j} <= 2*B_{m-1} + 4*B_{m-2} + 5*m*B_{m-3}
  have hconv :
      ∑ j ∈ Finset.Icc 1 (m - 1), Nat.bell j * Nat.bell (m - j) ≤
      2 * Nat.bell (m - 1) + 4 * Nat.bell (m - 2) + 5 * m * Nat.bell (m - 3) := by
    have hsp :
        Finset.Icc 1 (m - 1) =
        insert 1 (insert 2 (insert (m - 2) (insert (m - 1) (Finset.Icc 3 (m - 3))))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsp, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega)]
    rw [Nat.bell_one, Nat.bell_two, show m - (m - 1) = 1 by omega, show m - (m - 2) = 2 by omega,
      Nat.bell_one, Nat.bell_two]
    have hmid :
        ∑ j ∈ Finset.Icc 3 (m - 3), Nat.bell j * Nat.bell (m - j) ≤ 5 * m * Nat.bell (m - 3) := by
      calc
        ∑ j ∈ Finset.Icc 3 (m - 3), Nat.bell j * Nat.bell (m - j)
          ≤ ∑ _j ∈ Finset.Icc 3 (m - 3), 5 * Nat.bell (m - 3) := by
            apply Finset.sum_le_sum
            intro j hj
            rw [Finset.mem_Icc] at hj
            have := bell_mul_le_endpoint (m := m) (r := 3) (j := j) hj.1 hj.2 (by omega)
            rwa [bell_three] at this
        _ = (m - 5) * (5 * Nat.bell (m - 3)) := by
          rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, show m - 3 + 1 - 3 = m - 5 by omega]
        _ ≤ m * (5 * Nat.bell (m - 3)) := Nat.mul_le_mul_right _ (by omega)
        _ = 5 * m * Nat.bell (m - 3) := by ring
    linarith
  -- Bound coeff m (M_poly (m - 1)) <= 2*B_{m-1} + 2*B_{m-2} + 30*m*B_{m-3}
  have hM_le :
      coeff m (M_poly (m - 1)) ≤
      2 * Nat.bell (m - 1) + 2 * Nat.bell (m - 2) + 30 * m * Nat.bell (m - 3) := by
    rw [coeff_M_poly_telescope (m - 1) m (by omega), min_eq_left (by omega)]
    have hsp :
        Finset.Icc 1 (m - 1) =
        insert 1 (insert 2 (insert (m - 2) (insert (m - 1) (Finset.Icc 3 (m - 3))))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsp, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega)]
    have hz1 : coeff (m - 1) (M_poly 0) = 0 := coeff_M_poly_zero_of_gt (Or.inl ⟨rfl, by omega⟩)
    have hz2 : coeff (m - 2) (M_poly 1) = 0 :=
      coeff_M_poly_zero_of_gt (Or.inr (Or.inl ⟨rfl, by omega⟩))
    have hcm1 : cSeq (m - 1) = 2 * Nat.bell (m - 1) := by
      unfold cSeq; rw [if_neg (by omega), if_neg (by omega)]
    have hcm2 : cSeq (m - 2) = 2 * Nat.bell (m - 2) := by
      unfold cSeq; rw [if_neg (by omega), if_neg (by omega)]
    have htop1 : coeff (m - (m - 1)) (M_poly (m - 1 - 1)) = 1 := by
      rw [show m - (m - 1) = 1 by omega]
      exact coeff_M_poly_one_of_ge (by omega)
    have htop2 : coeff (m - (m - 2)) (M_poly (m - 2 - 1)) = 1 := by
      rw [show m - (m - 2) = 2 by omega]
      exact coeff_M_poly_two_of_ge (by omega)
    have hmid :
        ∑ j ∈ Finset.Icc 3 (m - 3), cSeq j * coeff (m - j) (M_poly (j - 1)) ≤
        30 * m * Nat.bell (m - 3) := by
      calc
        ∑ j ∈ Finset.Icc 3 (m - 3), cSeq j * coeff (m - j) (M_poly (j - 1))
          ≤ ∑ _j ∈ Finset.Icc 3 (m - 3), 30 * Nat.bell (m - 3) := by
            apply Finset.sum_le_sum
            intro j hj
            rw [Finset.mem_Icc] at hj
            have hcj : cSeq j = 2 * Nat.bell j := by
              unfold cSeq; rw [if_neg (by omega), if_neg (by omega)]
            have hMj : coeff (m - j) (M_poly (j - 1)) ≤ 3 * Nat.bell (m - j) :=
              le_trans (coeff_M_poly_le_diag (j - 1) (m - j)) (coeff_M_poly_diag_le (m - j))
            have hprod : Nat.bell j * Nat.bell (m - j) ≤ 5 * Nat.bell (m - 3) := by
              have := bell_mul_le_endpoint (m := m) (r := 3) (j := j) hj.1 hj.2 (by omega)
              rwa [bell_three] at this
            rw [hcj]
            calc
              2 * Nat.bell j * coeff (m - j) (M_poly (j - 1))
                ≤ 2 * Nat.bell j * (3 * Nat.bell (m - j)) := Nat.mul_le_mul_left _ hMj
              _ = 6 * (Nat.bell j * Nat.bell (m - j)) := by ring
              _ ≤ 6 * (5 * Nat.bell (m - 3)) := Nat.mul_le_mul_left 6 hprod
              _ = 30 * Nat.bell (m - 3) := by ring
        _ = (m - 5) * (30 * Nat.bell (m - 3)) := by
          rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, show m - 3 + 1 - 3 = m - 5 by omega]
        _ ≤ m * (30 * Nat.bell (m - 3)) := Nat.mul_le_mul_right _ (by omega)
        _ = 30 * m * Nat.bell (m - 3) := by ring
    rw [show 1 - 1 = 0 by rfl, show 2 - 1 = 1 by rfl, hz1, hz2, hcm1, hcm2, htop1, htop2]
    linarith
  have hB2_le_B1 : Nat.bell (m - 2) ≤ Nat.bell (m - 1) := bell_mono (by omega)
  linarith

private lemma bell_ge_choose_two_mul {m : ℕ} (hm : 4 ≤ m) :
    (m - 1).choose 2 * Nat.bell (m - 3) ≤ Nat.bell m := by
  have h := bell_lower_three_terms hm
  omega

private theorem main_proof :
    ∀ a : ℕ → ℤ, IsA353944 a →
      Asymptotics.IsEquivalent Filter.atTop (fun n => (a n : ℝ))
        (fun n => ((Nat.bell n : ℕ) : ℝ)) := by
  intro a ha
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨K, hK⟩ := exists_nat_gt (45 / c)
  have hK_pos : 1 ≤ K := by
    have : (0 : ℝ) < 45 / c := by positivity
    have hK0 : (0 : ℝ) < (K : ℝ) := lt_trans this hK
    have : 0 < K := by exact_mod_cast hK0
    omega
  obtain ⟨N1, hN1⟩ := bell_ratio_unbounded K
  filter_upwards [Filter.eventually_ge_atTop (max (max (N1 + 1) 6) (2 * K + 4))] with m hm
  have hmN1 : N1 ≤ m - 1 := by omega
  have hm6 : 6 ≤ m := by omega
  have hmK : 2 * K + 4 ≤ m := by omega
  have h1 : K * Nat.bell (m - 1) ≤ Nat.bell m := by
    simpa [show m - 1 + 1 = m by omega] using hN1 (m - 1) hmN1
  have h2 : K * m * Nat.bell (m - 3) ≤ Nat.bell m := by
    have hc2 : 2 * (m - 1).choose 2 = (m - 1) * (m - 2) := by
      simpa [show m - 1 - 1 = m - 2 by omega] using two_mul_choose_two (m - 1)
    have hKm : K * m ≤ (m - 1).choose 2 := by
      have h2m : 2 * (K * m) ≤ (m - 1) * (m - 2) := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmK
        have hsub1 : 2 * K + 4 + d - 1 = 2 * K + 3 + d := by omega
        have hsub2 : 2 * K + 4 + d - 2 = 2 * K + 2 + d := by omega
        rw [hsub1, hsub2]
        nlinarith
      omega
    exact le_trans (Nat.mul_le_mul_right _ hKm) (bell_ge_choose_two_mul (by omega))
  have herr := error_bound_ge_six ha hm6
  have hKerr : K * (a m - (Nat.bell m : ℤ)).natAbs ≤ 45 * Nat.bell m := by
    calc
      K * (a m - (Nat.bell m : ℤ)).natAbs
        ≤ K * (10 * Nat.bell (m - 1) + 35 * m * Nat.bell (m - 3)) :=
          Nat.mul_le_mul_left K herr
      _ = 10 * (K * Nat.bell (m - 1)) + 35 * (K * m * Nat.bell (m - 3)) := by ring
      _ ≤ 10 * Nat.bell m + 35 * Nat.bell m :=
          Nat.add_le_add (Nat.mul_le_mul_left 10 h1) (Nat.mul_le_mul_left 35 h2)
      _ = 45 * Nat.bell m := by ring
  have hKerrR : (K : ℝ) * |(a m : ℝ) - ((Nat.bell m : ℕ) : ℝ)| ≤ 45 * ((Nat.bell m : ℕ) : ℝ) := by
    have hnorm : |(a m : ℝ) - ((Nat.bell m : ℕ) : ℝ)| = ((a m - (Nat.bell m : ℤ)).natAbs : ℝ) := by
      have hcast : (a m : ℝ) - ((Nat.bell m : ℕ) : ℝ) = ((a m - (Nat.bell m : ℤ) : ℤ) : ℝ) := by
        push_cast; rfl
      rw [hcast, ← Int.cast_abs, ← Int.natCast_natAbs (a m - (Nat.bell m : ℤ)), Int.cast_natCast]
    rw [hnorm]
    exact_mod_cast hKerr
  dsimp only [Pi.sub_apply]
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  conv_rhs => rw [abs_of_nonneg (Nat.cast_nonneg (Nat.bell m))]
  have h45 : (45 : ℝ) ≤ c * (K : ℝ) := by
    have hlt := (div_lt_iff₀ hc).mp hK
    linarith
  have hKposR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
  nlinarith

end Proof

end OMA.S_oeis_a353944

theorem OMA.solution : type_of% @OMA.S_oeis_a353944.main :=
  OMA.S_oeis_a353944.main_proof
