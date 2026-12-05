import Mathlib

/-!
# OEIS A364284: numbers k such that A261627(k) = 1

Source: https://oeis.org/A364284
Credit: Sudharsan Rajendiran

A261627(n) (Zhi-Wei Sun) is the number of primes `p` such that `n - (p n' - 1)` and
`n + (p n' - 1)` are both prime, where `n'` is `1` or `2` according as `n` is odd or even.
A364284 lists the `k` with `A261627(k) = 1`: 5, 7, 10, 11, 12, 19, 22, 30, 34, 44, 46, 72, 142.
These are conjectured to be the only such numbers (Sun's conjecture in A261627; Jud McCranie
found no other terms below `1.2 * 10^12`). We state: `A261627(k) = 1` iff `k` is in this list.

Conventions: computed in `ℕ`; a prime `p` with `p n' - 1 ≥ n` contributes nothing, as then the
truncated difference `n - (p n' - 1)` is `0`, which is not prime (in `ℤ` it would be `≤ 0`);
hence only primes `p ≤ n` matter and the count is over `p ∈ [0, n]`.
-/

namespace OMA.S_oeis_a364284

/-- `n'`: `1` for odd `n`, `2` for even `n`. -/
def np (n : ℕ) : ℕ := if n % 2 = 1 then 1 else 2

/-- A261627(n). -/
def A261627 (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun p => p.Prime ∧ (n - (p * np n - 1)).Prime ∧
    (n + (p * np n - 1)).Prime)).card

/-- The conjecturally complete list of terms. -/
def known : Finset ℕ := {5, 7, 10, 11, 12, 19, 22, 30, 34, 44, 46, 72, 142}

theorem main : ∀ k : ℕ, 0 < k → (A261627 k = 1 ↔ k ∈ known) := by
  sorry

end OMA.S_oeis_a364284
