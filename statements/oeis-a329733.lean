import Mathlib

/-!
# OEIS A329733: records are at 0 and the odd primes

Source: https://oeis.org/A329733
Credit: @max-otc

A329732(n) is the least m such that some strictly increasing sequence n = b_1 < ... < b_t = m has a perfect cube as its product. A329733(n) counts such sequences ending at A329732(n). Sequences are modelled as finite sets with minimum n and maximum m. Offset is 0.
Claim: n is a (strict) record of A329733, meaning a(k) < a(n) for all k < n, iff n = 0 or n is an odd prime.
Not stated here: nothing vague; 'records' is read as strict left-to-right maxima, with n = 0 vacuously a record.
-/

namespace OMA.S_oeis_a329733

/-- Valid sets: finite set with min n, max m, product a perfect cube. -/
def validSet (n m : ℕ) (S : Finset ℕ) : Prop :=
  n ∈ S ∧ m ∈ S ∧ (∀ x ∈ S, n ≤ x ∧ x ≤ m) ∧ ∃ c : ℕ, (∏ x ∈ S, x) = c ^ 3

/-- A329732: least m admitting a valid set. -/
noncomputable def a732 (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ S : Finset ℕ, validSet n m S}

/-- A329733: number of valid sets ending at A329732(n). -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {S : Finset ℕ | validSet n (a732 n) S}

theorem main : ∀ n : ℕ, (∀ k < n, a k < a n) ↔ (n = 0 ∨ (n.Prime ∧ n ≠ 2)) := by
  sorry

end OMA.S_oeis_a329733
