import Mathlib

/-!
# OEIS A306589: smallest positive integer that is a signed sum of exactly n (and no fewer) powers of 2 and 3

Source: https://oeis.org/A306589

Credit: @max-otc

Claim: Eric Rowland's conjecture that a(5) = 2581 and a(6) = 27438 (offset 1).
Conventions: a term is ±2^e or ±3^e with e ≥ 0, and repeated terms are allowed. A number is
representable with k terms if it is a sum of exactly k such signed terms. a(n) is the least positive m
representable with n terms and not with any j < n terms.
-/

namespace OMA.S_oeis_a306589

/-- A signed power of 2 or of 3 (exponent at least 0). -/
def IsTerm (t : ℤ) : Prop :=
  ∃ e : ℕ, t = 2 ^ e ∨ t = -(2 ^ e) ∨ t = 3 ^ e ∨ t = -(3 ^ e)

/-- `Reach k z`: `z` is a sum of exactly `k` signed powers of 2 or 3. -/
def Reach : ℕ → ℤ → Prop
  | 0, z => z = 0
  | k + 1, z => ∃ t : ℤ, IsTerm t ∧ Reach k (z - t)

/-- A306589: least positive integer representable with exactly n but no fewer such terms. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ Reach n (m : ℤ) ∧ ∀ j < n, ¬ Reach j (m : ℤ)}

theorem main : a 5 = 2581 ∧ a 6 = 27438 := by
  sorry

end OMA.S_oeis_a306589
