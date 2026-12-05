import OMAStatements.S_oeis_a187808
import Mathlib
/-!
# Reduction oeis-a187808.R2: split at 500
Both parts of the A187808 conjecture for `n ≤ 500` are settled in `H1` by explicit `k` (primality by `norm_num`); `H2` is the open range `n > 500`.
-/
-- Credit: @dogaozden
namespace OMA.R_oeis_a187808_R2
open OMA.S_oeis_a187808
/-- Both parts for `n ≤ 500`. -/
def H1 : Prop :=
  (∀ n : ℕ, 1 < n → n ≤ 500 → 0 < a n) ∧
  (∀ n : ℕ, 5 < n → n ≤ 500 → n ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ) →
      ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧
        Nat.Prime (n * (n - k) - 1) ∧ Nat.Prime (n * (n + k) - 1))

/-- Both parts for `n > 500` (the open core). -/
def H2 : Prop :=
  (∀ n : ℕ, 500 < n → 0 < a n) ∧
  (∀ n : ℕ, 500 < n → n ∉ ({9, 191, 329, 641, 711, 979} : Finset ℕ) →
      ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (2 * k - 3) ∧ Nat.Prime (2 * k + 3) ∧
        Nat.Prime (n * (n - k) - 1) ∧ Nat.Prime (n * (n + k) - 1))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a187808.main := by
  rintro ⟨a1, a2⟩ ⟨b1, b2⟩
  refine ⟨fun n hn => ?_, fun n hn hS => ?_⟩
  · by_cases h : n ≤ 500
    · exact a1 n hn h
    · exact b1 n (by omega)
  · by_cases h : n ≤ 500
    · exact a2 n hn h hS
    · exact b2 n (by omega) hS

end OMA.R_oeis_a187808_R2
