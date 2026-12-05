import Mathlib

/-!
# OEIS A332084: first m with floor(Pi*n^m) = k (mod n)

Source: https://oeis.org/A332084
Credit: Sudharsan Rajendiran

A332084 is the triangle read by rows, `n ≥ 1`, `k = 0..n-1`, where `T(n,k)` is the smallest `m ≥ 0`
such that `floor(Pi * n^m) ≡ k (mod n)`, and `-1` if no such `m` exists. Davis Smith conjectured
(Aug 2020), as a consequence of Pi being absolutely normal, that `-1` never appears in the
triangle. We state exactly that precise claim: `T(n,k) ≠ -1` for all `n ≥ 1` and `0 ≤ k < n`.

Conventions: `T n k : ℤ` uses `Nat.find` when some `m` works and `-1` otherwise (`open Classical`);
the residue is `Int.emod`, which lies in `[0, n)` for `n ≥ 1`.
-/

namespace OMA.S_oeis_a332084

open Classical in
/-- A332084: `T n k` is the least `m ≥ 0` with `floor(Pi * n^m) ≡ k (mod n)`, or `-1` if none. -/
noncomputable def T (n k : ℕ) : ℤ :=
  if h : ∃ m : ℕ, ⌊Real.pi * (n : ℝ) ^ m⌋ % (n : ℤ) = (k : ℤ) then (Nat.find h : ℤ) else -1

theorem main : ∀ n k : ℕ, 1 ≤ n → k < n → T n k ≠ -1 := by
  sorry

end OMA.S_oeis_a332084
