import Mathlib

/-!
# A337830: Odd integers `k` with `6^((k-1)/2) + 1 == 0 (mod k*(k-1)/2)`.

Source: https://oeis.org/A337830
Name: the sequence lists, in increasing order, the odd integers `k` such that
`6^((k-1)/2) + 1` is divisible by `k*(k-1)/2`.

Conjecture (Chai Wah Wu): `a(n) == 1 (mod 406)` for all `n > 5`.  The listed
terms are prime; the sixth and all later listed terms are congruent to `1`
modulo `406 = 2 * 7 * 29`.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

The definition was simulated independently: the two smallest qualifying `k`
are `2843` and `2390123`, matching the start of the sequence, and every one of
the 18 listed terms satisfies the defining congruence.  The body stays `sorry`;
a person reviews the translation before merging.
-/

namespace OMA.S_oeis_a337830

/-- `isTerm k` says that `k` is an odd integer at least `2` satisfying
`6^((k-1)/2) + 1 == 0 (mod k*(k-1)/2)`. -/
def isTerm (k : ℕ) : Prop :=
  k % 2 = 1 ∧ 2 ≤ k ∧ 6 ^ ((k - 1) / 2) + 1 ≡ 0 [MOD k * (k - 1) / 2]

/-- `a337830 n` is the `n`-th odd integer satisfying the congruence,
enumerated in increasing order. -/
noncomputable def a337830 (n : ℕ) : ℕ :=
  Nat.nth isTerm (n - 1)

/-- Conjecture: from the sixth term on, every term is congruent to `1` modulo
`406`. -/
theorem main :
    ∀ n : ℕ, 5 < n → a337830 n ≡ 1 [MOD 406] := by
  sorry

end OMA.S_oeis_a337830
