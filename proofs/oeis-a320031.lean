import OMAStatements.S_oeis_a320031
import Mathlib.Tactic

namespace OMA.P_oeis_a320031

open OMA.S_oeis_a320031

private lemma a371898_eq_zero_of_gt : ∀ n i : ℕ, n < i → a371898 n i = 0 := by
  intro n
  induction n with
  | zero =>
    intro i hi
    cases i with
    | zero => omega
    | succ i' => rfl
  | succ n ih =>
    intro i hi
    cases i with
    | zero => omega
    | succ i' =>
      rw [a371898, ih i' (by omega), ih (i' + 1) (by omega)]
      simp

private lemma a320031_zero (k : ℕ) : a320031 0 k = 1 := by
  simp [a320031]

private lemma a320031_succ (n k : ℕ) :
    a320031 (n + 1) k = 1 + k * (n + 1) * a320031 n k := by
  unfold a320031
  rw [Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.factorial_zero, pow_zero, mul_one]
  rw [add_comm]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  have hch : Nat.choose (n + 1) (j + 1) * (j + 1) = (n + 1) * Nat.choose n j := by
    have h := Nat.add_one_mul_choose_eq n j
    linarith
  calc Nat.choose (n + 1) (j + 1) * (j + 1).factorial * k ^ (j + 1)
      = (Nat.choose (n + 1) (j + 1) * (j + 1)) * j.factorial * (k * k ^ j) := by
          rw [Nat.factorial_succ, pow_succ']; ring
    _ = ((n + 1) * Nat.choose n j) * j.factorial * (k * k ^ j) := by rw [hch]
    _ = k * (n + 1) * (Nat.choose n j * j.factorial * k ^ j) := by ring

private lemma a320031_eq_sum_a371898 :
    ∀ n k : ℕ, a320031 n k = ∑ i ∈ Finset.range (n + 1), Nat.choose k i * a371898 n i := by
  intro n
  induction n with
  | zero =>
    intro k
    simp [a320031, a371898]
  | succ n ih =>
    intro k
    rw [a320031_succ, ih k, Finset.mul_sum]
    have hstep : ∀ i : ℕ, k * Nat.choose k i = (i + 1) * Nat.choose k (i + 1) + i * Nat.choose k i := by
      intro i
      by_cases hik : i ≤ k
      · have h1 := Nat.choose_succ_right_eq k i
        -- k.choose (i + 1) * (i + 1) = k.choose i * (k - i)
        have hsub : Nat.choose k i * (k - i) + i * Nat.choose k i = k * Nat.choose k i := by
          zify [hik]; ring
        linarith
      · have h1 : Nat.choose k i = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have h2 : Nat.choose k (i + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [h1, h2]
    have hmul : ∑ i ∈ Finset.range (n + 1), k * (n + 1) * (Nat.choose k i * a371898 n i) =
        (∑ i ∈ Finset.range (n + 1), (n + 1) * (i + 1) * Nat.choose k (i + 1) * a371898 n i) +
        (∑ i ∈ Finset.range (n + 1), (n + 1) * i * Nat.choose k i * a371898 n i) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have hs := hstep i
      calc k * (n + 1) * (Nat.choose k i * a371898 n i)
          = (n + 1) * (k * Nat.choose k i) * a371898 n i := by ring
        _ = (n + 1) * ((i + 1) * Nat.choose k (i + 1) + i * Nat.choose k i) * a371898 n i := by rw [hs]
        _ = (n + 1) * (i + 1) * Nat.choose k (i + 1) * a371898 n i +
            (n + 1) * i * Nat.choose k i * a371898 n i := by ring
    rw [hmul]
    -- Reindex the second sum: drop i = 0, add i = n + 1 (where a371898 n (n + 1) = 0)
    have hsecond : ∑ i ∈ Finset.range (n + 1), (n + 1) * i * Nat.choose k i * a371898 n i =
        ∑ i ∈ Finset.range (n + 1), (n + 1) * (i + 1) * Nat.choose k (i + 1) * a371898 n (i + 1) := by
      rw [Finset.sum_range_succ']
      simp only [mul_zero, zero_mul, add_zero]
      rw [Finset.sum_range_succ]
      rw [a371898_eq_zero_of_gt n (n + 1) (by omega), mul_zero, add_zero]
    rw [hsecond, ← Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' (fun i => Nat.choose k i * a371898 (n + 1) i) (n + 1)]
    simp only [Nat.choose_zero_right, a371898, one_mul]
    rw [add_comm 1]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

private lemma prove_main :
    ∀ n k : ℕ,
      (a320031 n k : ℚ) / (k.factorial : ℚ) =
        ∑ i ∈ Finset.range (min k n + 1),
          (1 / ((k - i).factorial : ℚ)) * ((a371898 n i : ℚ) / (i.factorial : ℚ)) := by
  intro n k
  rw [a320031_eq_sum_a371898 n k]
  have htrunc : ∑ i ∈ Finset.range (n + 1), Nat.choose k i * a371898 n i =
      ∑ i ∈ Finset.range (min k n + 1), Nat.choose k i * a371898 n i := by
    symm
    apply Finset.sum_subset
    · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
    · intro i hi hnot; rw [Finset.mem_range] at hi hnot
      have hlt : k < i := by omega
      simp [Nat.choose_eq_zero_of_lt hlt]
  rw [htrunc]
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have hik : i ≤ k := by omega
  have hch : (Nat.choose k i : ℚ) * (i.factorial : ℚ) * ((k - i).factorial : ℚ) = (k.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hik
  have h1 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h2 : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
  have h3 : ((k - i).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))
  field_simp
  linear_combination (a371898 n i : ℚ) * hch

end OMA.P_oeis_a320031

theorem OMA.solution : type_of% @OMA.S_oeis_a320031.main :=
  OMA.P_oeis_a320031.prove_main
