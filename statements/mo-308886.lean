import Mathlib

/-!
# A primality test for N = k·b^n - 1

Source: https://mathoverflow.net/questions/308886
Credit: @jarrettbranch

The question asks for a proof or a counterexample of the claim: *Let
P_m(x) = 2^{-m}·((x-√(x^2-4))^m + (x+√(x^2-4))^m). Let N = k·b^n - 1 such that k > 0, 3 ∤ k,
k < 2^n, b > 0, b is even number, 3 ∤ b and n > 2. Let S_i = P_b(S_{i-1}) with
S_0 = P_{kb/2}(P_{b/2}(4)), then if S_{n-2} ≡ 0 (mod N) then N is a prime.*

Conventions:
* With `α, β = (x ± √(x^2-4))/2`, `P_m(x) = α^m + β^m` is the Lucas polynomial: `P_0 = 2`,
  `P_1 = x`, `P_{m+2} = x P_{m+1} - P_m`. It has integer coefficients, so the `S_i` are integers,
  computed in `ℤ`. Since `b` is even, `kb/2` and `b/2` are exact.
* `main` states the claim as posed (the "proof" alternative of the question).
-/

namespace OMA.S_mo_308886

/-- `P m x = 2^{-m}((x-√(x²-4))^m + (x+√(x²-4))^m)`, via its integer recurrence. -/
def P : ℕ → ℤ → ℤ
  | 0, _ => 2
  | 1, x => x
  | m + 2, x => x * P (m + 1) x - P m x

/-- `S k b i`: `S_0 = P_{kb/2}(P_{b/2}(4))`, `S_i = P_b(S_{i-1})`. -/
def S (k b : ℕ) : ℕ → ℤ
  | 0 => P (k * b / 2) (P (b / 2) 4)
  | i + 1 => P b (S k b i)

/-- The claim of mo-308886. -/
theorem main : ∀ k b n : ℕ, 0 < k → ¬ 3 ∣ k → k < 2 ^ n → 0 < b → Even b → ¬ 3 ∣ b → 2 < n →
    ((k * b ^ n - 1 : ℕ) : ℤ) ∣ S k b (n - 2) → (k * b ^ n - 1).Prime := by
  sorry

end OMA.S_mo_308886
