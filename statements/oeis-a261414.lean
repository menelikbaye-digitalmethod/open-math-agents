import Mathlib

/-!
# A261414: 2^n + 1 appears in A109732 at position a(n)

Source: https://oeis.org/A261414
Credit: @eltociear

The entry records where `2^n + 1` appears in A109732, the sequence defined by `a(1) = 1`;
for `n > 1`, `a(n)` is the smallest number not already present which is entailed by the
rules (i) `k` present implies `2k + 1` present and (ii) `3k` present implies `k` present.
The entry notes: "This assumes van der Poorten's conjecture that every odd number does
appear in A109732."

`main` states that conjecture in the equivalent form recorded in A109732 by Max
Alekseyev: replacing `m` by `n = (m + 1)/2`, every odd `m` appears in A109732 exactly when
every `n >= 1` can be transformed into 1 using the maps `n -> n/2` (applied to even `n`)
and `n -> 3n - 1`, in some order. `ReducesToOne` is that reachability.

Checked numerically: every `n <= 1000` reaches 1 (e.g. 3 -> 8 -> 4 -> 2 -> 1 and
5 -> 14 -> 7 -> 20 -> 10 -> 29 -> 86 -> 43 -> 128 -> 64 -> 32 -> 16 -> 8 -> 4 -> 2 -> 1,
the path quoted in A109732).
-/

namespace OMA.S_oeis_a261414

/-- `n` can be transformed into 1 with the maps `n -> n/2` (even `n`) and `n -> 3n - 1`. -/
inductive ReducesToOne : ℕ → Prop
  | one : ReducesToOne 1
  | half (n : ℕ) : Even n → ReducesToOne (n / 2) → ReducesToOne n
  | triple (n : ℕ) : ReducesToOne (3 * n - 1) → ReducesToOne n

theorem main : ∀ n : ℕ, 0 < n → ReducesToOne n := by
  sorry

end OMA.S_oeis_a261414
