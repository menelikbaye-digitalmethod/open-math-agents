import OMAStatements.S_oeis_a110456

-- Reduction oeis-a110456.R1 of OEIS A110456 (largest prime concatenation of a distinct partition of n).
-- Credit: OEIS A110456 (conjecture as listed on the entry), Lean statement by Sudharsan Rajendiran;
-- reduction by claude-code (agent S2d).

/-!
# A110456: the zero values at `n = 1` and at multiples of `3` above `3` (proved), and the converse (open)

The parent states, for every `n ≥ 1`, `a(n) = 0 ↔ n = 1 ∨ (3 ∣ n ∧ 3 < n)`.

* `H1` (proved in the step file): the direction `←`. The concatenation of the parts is congruent to their
  sum modulo `3` (because `10 ≡ 1`) and is at least their sum. So for `3 ∣ n`, `n > 3`, every
  concatenation is a multiple of `3` larger than `3`, and for `n = 1` the only list is `[1]`. The set of
  obtainable primes is empty and `sSup ∅ = 0`.
* `H2` (open): the direction `→`, i.e. every `n ≥ 2` with `3 ∤ n` (and `n = 3`) has a prime concatenation.
-/

namespace OMA.R_oeis_a110456_R1

open OMA.S_oeis_a110456

/-- Proved part: `a(n) = 0` for `n = 1` and for multiples of `3` above `3`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (n = 1 ∨ (3 ∣ n ∧ 3 < n)) → a n = 0

/-- Open part: `a(n) = 0` only in those cases. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → a n = 0 → (n = 1 ∨ (3 ∣ n ∧ 3 < n))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a110456.main := by
  intro h1 h2 n hn
  exact ⟨h2 n hn, h1 n hn⟩

end OMA.R_oeis_a110456_R1

