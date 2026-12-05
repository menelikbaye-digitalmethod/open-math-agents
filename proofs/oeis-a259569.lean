import OMAStatements.S_oeis_a259569
import Mathlib

/-!
# A259569: Gomez's row-polynomial identity

By induction on `n`, `T(n,k) = C(n+1, k+2) · (2^(k+2) - 2)` for `k < n`. The step uses
`C(n+1, k+2) · (n+2) = C(n+2, k+2) · (n-k)`, so the recurrence `(n+2) T(n,k)/(n-k)` divides
exactly.

The coefficient of `X^i` on the right is `[i = n+1] - 2 C(n+1,i) + 2^(n+1-i) C(n+1,i)`
(`coeff_X_add_C_pow`):
- for `i < n` this is `C(n+1, i) (2^(n+1-i) - 2) = T(n, n-1-i)`, the coefficient on the left;
- for `i = n` and `i = n+1` it vanishes, and for `i > n+1` all binomial coefficients vanish.
-/

namespace OMA.P259569

open OMA.S_oeis_a259569 Polynomial

lemma T_formula : ∀ n k : ℕ, k < n → T n k = (n + 1).choose (k + 2) * (2 ^ (k + 2) - 2) := by
  intro n
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    intro k hk
    rw [T]
    have h1 : k ≠ n + 1 := by omega
    rw [if_neg h1]
    by_cases h2 : k = n
    · rw [if_pos h2, h2]
      simp
    · rw [if_neg h2, if_pos (by omega : k < n), ih k (by omega)]
      have hc := Nat.choose_mul_succ_eq (n + 1) (k + 2)
      have e : n + 1 + 1 - (k + 2) = n - k := by omega
      rw [e] at hc
      have key : (n + 2) * ((n + 1).choose (k + 2) * (2 ^ (k + 2) - 2)) =
          (n - k) * ((n + 1 + 1).choose (k + 2) * (2 ^ (k + 2) - 2)) := by
        calc (n + 2) * ((n + 1).choose (k + 2) * (2 ^ (k + 2) - 2))
            = ((n + 1).choose (k + 2) * (n + 1 + 1)) * (2 ^ (k + 2) - 2) := by ring
          _ = ((n + 1 + 1).choose (k + 2) * (n - k)) * (2 ^ (k + 2) - 2) := by rw [hc]
          _ = (n - k) * ((n + 1 + 1).choose (k + 2) * (2 ^ (k + 2) - 2)) := by ring
      rw [key, Nat.mul_div_cancel_left _ (by omega : 0 < n - k)]

theorem main' : ∀ n : ℕ,
    ∑ k ∈ Finset.range n, C ((T n k : ℕ) : ℤ) * X ^ (n - k - 1) =
      (X : ℤ[X]) ^ (n + 1) - 2 * (X + 1) ^ (n + 1) + (X + 2) ^ (n + 1) := by
  intro n
  have h1 : (X + 1 : ℤ[X]) = X + C 1 := by simp
  have h2 : (X + 2 : ℤ[X]) = X + C 2 := by simp
  have h3 : (2 : ℤ[X]) * (X + C 1) ^ (n + 1) = C 2 * (X + C 1) ^ (n + 1) := by simp
  rw [h1, h2, h3]
  ext i
  simp only [finsetSum_coeff, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul,
    coeff_X_add_C_pow]
  by_cases hi : i < n
  · rw [Finset.sum_eq_single (n - 1 - i)]
    · rw [if_pos (by omega), T_formula n (n - 1 - i) (by omega), if_neg (by omega)]
      have e1 : n - 1 - i + 2 = n + 1 - i := by omega
      rw [e1, Nat.choose_symm (by omega : i ≤ n + 1)]
      have hp : 2 ≤ 2 ^ (n + 1 - i) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (n + 1 - i) := Nat.pow_le_pow_right (by norm_num) (by omega)
      push_cast [Nat.cast_sub hp]
      ring
    · intro k hk hk'
      simp only [Finset.mem_range] at hk
      rw [if_neg (by omega), mul_zero]
    · intro h
      exact absurd (Finset.mem_range.2 (by omega)) h
  · rw [Finset.sum_eq_zero (fun k hk => by
      simp only [Finset.mem_range] at hk
      rw [if_neg (by omega), mul_zero])]
    rcases (by omega : i = n ∨ i = n + 1 ∨ n + 1 < i) with h | h | h
    · rw [if_neg (by omega), h, show n + 1 - n = 1 by omega]
      simp
    · rw [if_pos h, h]
      simp
    · rw [if_neg (by omega), Nat.choose_eq_zero_of_lt h]
      simp

end OMA.P259569

theorem OMA.solution : type_of% @OMA.S_oeis_a259569.main := OMA.P259569.main'
