import OMAStatements.S_oeis_a108625
import Mathlib

namespace OMA.S_oeis_a108625

lemma diff_choose (N : ℕ) :
    fwdDiff 1 (fun x : ℕ => (Nat.choose x (N + 1) : ℤ)) = fun x : ℕ => (Nat.choose x N : ℤ) := by
  funext x
  simp only [fwdDiff]
  rw [Nat.choose_succ_succ]
  push_cast
  ring

lemma diff_iter (n N : ℕ) :
    (fwdDiff 1)^[n] (fun x : ℕ => (Nat.choose x (N + n) : ℤ)) = fun x : ℕ => (Nat.choose x N : ℤ) := by
  induction n generalizing N with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    rw [show N + (n + 1) = (N + n) + 1 by ring, diff_choose, ih]

lemma alt (n M a : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - k) * (Nat.choose n k : ℤ) * (Nat.choose (a + k) (M + n) : ℤ)
      = (Nat.choose a M : ℤ) := by
  have h := fwdDiff_iter_eq_sum_shift (h := (1 : ℕ)) (fun x : ℕ => (Nat.choose x (M + n) : ℤ)) n a
  rw [diff_iter] at h
  simp only [smul_eq_mul, mul_one, zsmul_eq_mul] at h
  rw [h]

lemma sign (n k : ℕ) (hk : k ≤ n) : (-1 : ℤ) ^ (n + k) = (-1) ^ (n - k) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = k + d := ⟨n - k, by omega⟩
  rw [show k + d + k = (k + d - k) + 2 * k by omega, pow_add, pow_mul]
  simp

lemma inner (N n i k : ℕ) (hi : i ≤ k) : Nat.choose (N + k - i) (k - i) = Nat.choose (N - i + k) N ∨ N < i := by
  by_cases h : i ≤ N
  · left
    have e : N + k - i = (k - i) + N := by omega
    have e2 : N - i + k = (k - i) + N := by omega
    rw [e, e2, Nat.choose_symm_add]
  · right; omega

lemma Tswap (N n k : ℕ) (hk : k ≤ n) :
    (a108625 N k : ℤ) = ∑ i ∈ Finset.range (n + 1), (Nat.choose N i : ℤ) ^ 2 * (Nat.choose (N - i + k) N : ℤ) := by
  unfold a108625
  push_cast
  symm
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr (by omega : k + 1 ≤ n + 1)) (f := fun i => (Nat.choose N i : ℤ) ^ 2 * (Nat.choose (N - i + k) N : ℤ))]
  · apply Finset.sum_congr rfl
    intro i hi
    have hi' : i ≤ k := by simp at hi; omega
    rcases inner N n i k hi' with h | h
    · rw [h]
    · rw [Nat.choose_eq_zero_of_lt h]; simp
  · intro i hi hi'
    simp at hi hi'
    by_cases h : i ≤ N
    · rw [Nat.choose_eq_zero_of_lt (by omega : N - i + k < N)]; simp
    · rw [Nat.choose_eq_zero_of_lt (by omega : N < i)]; simp

lemma vand (N n : ℕ) : ∑ i ∈ Finset.range (n + 1), (Nat.choose N i : ℕ) * Nat.choose n i = Nat.choose (N + n) n := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i hi
  simp at hi
  simp only
  rw [← Nat.choose_symm (by omega : i ≤ n)]

lemma key (N n : ℕ) (hn : n ≤ N) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n + k) * (Nat.choose n k : ℤ) * (a108625 N k : ℤ)
      = (Nat.choose N n : ℤ) * (Nat.choose (N + n) n : ℤ) := by
  have h1 : ∀ k ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n + k) * (Nat.choose n k : ℤ) * (a108625 N k : ℤ)
      = ∑ i ∈ Finset.range (n + 1), (Nat.choose N i : ℤ) ^ 2 *
          ((-1 : ℤ) ^ (n - k) * (Nat.choose n k : ℤ) * (Nat.choose (N - i + k) N : ℤ)) := by
    intro k hk
    have hk' : k ≤ n := by simp at hk; omega
    rw [Tswap N n k hk', sign n k hk', Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ i ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1), (Nat.choose N i : ℤ) ^ 2 *
          ((-1 : ℤ) ^ (n - k) * (Nat.choose n k : ℤ) * (Nat.choose (N - i + k) N : ℤ))
      = (Nat.choose N i : ℤ) * (Nat.choose N n : ℤ) * (Nat.choose n i : ℤ) := by
    intro i hi
    have hi' : i ≤ n := by simp at hi; omega
    rw [← Finset.mul_sum]
    have := alt n (N - n) (N - i)
    rw [show N - n + n = N by omega] at this
    rw [this]
    have hc := Nat.choose_mul (n := N) (k := n) (s := i) hi'
    have hc' : (Nat.choose N n : ℤ) * (Nat.choose n i : ℤ) = (Nat.choose N i : ℤ) * (Nat.choose (N - i) (n - i) : ℤ) := by
      exact_mod_cast hc
    have hc2 : Nat.choose (N - i) (N - n) = Nat.choose (N - i) (n - i) := by
      have := Nat.choose_symm (n := N - i) (k := n - i) (by omega)
      rw [show N - i - (n - i) = N - n by omega] at this
      exact this
    rw [hc2]
    linear_combination (-(Nat.choose N i : ℤ)) * hc'
  rw [Finset.sum_congr rfl h2]
  have h3 := vand N n
  have h4 : ((∑ i ∈ Finset.range (n + 1), (Nat.choose N i : ℕ) * Nat.choose n i : ℕ) : ℤ) = (Nat.choose (N + n) n : ℤ) := by
    rw [h3]
  push_cast at h4
  rw [← h4, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma fin (N n : ℕ) (hn : n ≤ N) :
    (N - n).factorial * n.factorial ^ 2 * (Nat.choose N n * Nat.choose (N + n) n) = (N + n).factorial := by
  have e1 := Nat.choose_mul_factorial_mul_factorial hn
  have e2 := Nat.choose_mul_factorial_mul_factorial (n := N + n) (k := n) (by omega)
  rw [show N + n - n = N by omega] at e2
  linear_combination (Nat.choose (N + n) n * n.factorial) * e1 + e2

end OMA.S_oeis_a108625

theorem OMA.solution : type_of% @OMA.S_oeis_a108625.main := by
  intro m n hm
  have hn : n ≤ m * n := Nat.le_mul_of_pos_left n hm
  have h := OMA.S_oeis_a108625.key (m * n) n hn
  rw [h]
  have hf := OMA.S_oeis_a108625.fin (m * n) n hn
  rw [show (m - 1) * n = m * n - n by rw [Nat.sub_mul, one_mul], show (m + 1) * n = m * n + n by rw [Nat.add_mul, one_mul]]
  exact_mod_cast hf
