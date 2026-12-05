import OMAStatements.S_oeis_a308950
import Mathlib
/-!
# Reduction oeis-a308950.R1: split at 1500
Every `6n ± 1` with `n > 1` is `p + 2^k·3^m` with `p` prime and `k, m ≥ 1`. `H1` covers `n ≤ 1500` with explicit representations; `H2` is the open range `n > 1500`.
-/
-- Credit: @dogaozden
namespace OMA.R_oeis_a308950_R1

/-- The finite range `n ≤ 1500`. -/
def H1 : Prop := ∀ r : ℤ, (r = 1 ∨ r = -1) → ∀ n : ℕ, 1 < n → n ≤ 1500 → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (n : ℤ) + r = p + 2 ^ k * 3 ^ m

/-- The remaining range `n > 1500` (the open core). -/
def H2 : Prop := ∀ r : ℤ, (r = 1 ∨ r = -1) → ∀ n : ℕ, 1500 < n → ∃ p k m : ℕ, p.Prime ∧ 1 ≤ k ∧ 1 ≤ m ∧ 6 * (n : ℤ) + r = p + 2 ^ k * 3 ^ m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a308950.main := by
  intro h1 h2 r hr n hn
  by_cases h : n ≤ 1500
  · exact h1 r hr n hn h
  · exact h2 r hr n (by omega)

end OMA.R_oeis_a308950_R1
