import Mathlib

/-!
# A083677: Define f(n, k) to be the concatenation of the first n primes, with n-1 k's inserted between the primes.

Source: https://oeis.org/A083677
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Draft from an earlier generic agent run; audited against the source and re-checked before submission.

a(3) = -1 because f(3, k) is always a multiple of 5. For any n such that n = 1 (mod 3) and A007504(n) = 0 (mod 3), a(n) = -1 because f(n, k) is always a multiple of 3. It is my conjecture that for all other n, -1 < a(n) < n*p(n).
-/

namespace OMA.S_oeis_a083677

def digitLen (x : ℕ) : ℕ :=
  if x = 0 then 1 else (Nat.digits 10 x).length

def concat10 (x y : ℕ) : ℕ :=
  x * 10 ^ digitLen y + y

noncomputable def f : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, _ => Nat.nth Nat.Prime 0
  | n + 2, k => concat10 (concat10 (f (n + 1) k) k) (Nat.nth Nat.Prime (n + 1))

noncomputable def sumFirstPrimes (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, Nat.nth Nat.Prime i

theorem main :
    ∀ n : ℕ, 1 ≤ n → n ≠ 3 → ¬ (n % 3 = 1 ∧ sumFirstPrimes n % 3 = 0) →
      ∃ k : ℕ, k < n * Nat.nth Nat.Prime (n - 1) ∧ Nat.Prime (f n k) := by
  sorry

end OMA.S_oeis_a083677
