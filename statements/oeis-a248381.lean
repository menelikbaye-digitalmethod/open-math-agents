import Mathlib

/-!
# OEIS A248381: multiples of 3 in A247665

Source: https://oeis.org/A248381
Credit: Sudharsan Rajendiran

A248381 lists the multiples of 3 in A247665 in order of appearance. A247665 is defined by
a(1) = 2; thereafter a(n) is the smallest number `≥ 2` not yet used which is relatively prime to
the previous terms a(j) with `⌈n/2⌉ ≤ j ≤ n-1` (so that every term a(j) is coprime to the next `j`
terms; this is the reading of the PARI program in A247665, which reproduces its data).
The initial multiples of 3 occur at positions 6, 13, 28, 57, 115, 231, ...; the entry conjectures
that for `n > 13`, A247665(n) is a multiple of 3 if and only if `n = 29 * 2^k - 1` for some `k ≥ 0`.
We state exactly this.

Conventions: `terms k` is the list `[a(1), ..., a(k+1)]` of A247665 (offset 1); `L.getD j 0` is the
term at position `j + 1`.
-/

namespace OMA.S_oeis_a248381

/-- The next term of A247665 after the list `L = [a(1), ..., a(n-1)]`: the least unused `m ≥ 2`
coprime to every a(j) with `n ≤ 2j`, where `n = L.length + 1`. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | 2 ≤ m ∧ m ∉ L ∧
    ∀ j : ℕ, j < L.length → L.length + 1 ≤ 2 * (j + 1) → Nat.Coprime m (L.getD j 0)}

/-- `terms k` is the list `[a(1), ..., a(k+1)]` of A247665. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2]
  | k + 1 => terms k ++ [next (terms k)]

/-- A247665(n) for `n ≥ 1` (offset 1); the value at `n = 0` is a junk value. -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).getLastD 0

theorem main : ∀ n : ℕ, 13 < n → (3 ∣ a n ↔ ∃ k : ℕ, n = 29 * 2 ^ k - 1) := by
  sorry

end OMA.S_oeis_a248381
