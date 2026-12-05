import Mathlib

/-!
# A099143: least k such that S(k) = S(k + n), S the Kempner function

Source: https://oeis.org/A099143
Credit: @trnorga

A099143 gives, for `n >= 1`, the least `k` such that `S(k) = S(k + n)`, or `0` if there is no such
`k`, where `S` is the Kempner function A002034: the least `m >= 1` such that `k` divides `m!`.
(OEIS offset 1.)

The conjecture of the entry, in its own words: `It is conjectured that S(k) = S(k+6) also has no
solutions`, read with `k` ranging over the positive integers. The case `n = 1` is Tutescu's
conjecture (already stated separately as A099120); `main` states the `+6` case, which is what
this entry conjectures.

Conventions. `kempner k` is `sInf {m | 1 <= m and k divides m!}`; the set is nonempty for every
`k`, so this is `Nat.find` in disguise. The auxiliary sequence `a` uses the same `sInf`, which
returns `0` on an empty set, matching the entry's `0 if there is no k`.

Validation against the b-file b099143.txt (terms `n = 1..78`): computing `kempner` from the
definition above and then `a n` as the least `k >= 1` with `kempner k = kempner (k + n)` reproduces
all 78 listed terms, in particular `a 1 = 0`, `a 2 = 16`, `a 6 = 0`, `a 48 = 10192`.
-/

namespace OMA.S_oeis_a099143

/-- The Kempner function A002034: the least `m >= 1` such that `k` divides `m!`. -/
noncomputable def kempner (k : ℕ) : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧ k ∣ m.factorial}

/-- A099143: the least `k >= 1` with `S(k) = S(k + n)`, or `0` if there is no such `k`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ kempner k = kempner (k + n)}

theorem main : ∀ k : ℕ, 1 ≤ k → kempner k ≠ kempner (k + 6) := by
  sorry

end OMA.S_oeis_a099143
