import Mathlib

/-!
# A278209: partition numbers covering every residue class

Source: https://oeis.org/A278209
Credit: @jarrettbranch

A278209: `a(n)` is the smallest number `k` such that `{p(1), p(2), ..., p(k)}` contains each residue
class mod `n`, where `p(m)` is the `m`-th partition number: `1, 2, 3, 11, 30, 9, ...`. The entry
records: *It has been conjectured that for each r and n, there is some k such that p(k) = r mod n;
on that conjecture, this sequence is defined for all n.*

Conventions:
* The partition number `p(k)` is `Fintype.card (Nat.Partition k)`. "`p(k) = r mod n`" is
  `p(k) % n = r % n`. The sequence uses `k ≥ 1`, and the conjecture is stated that way.
-/

namespace OMA.S_oeis_a278209

/-- The partition number `p(k)`. -/
def p (k : ℕ) : ℕ := Fintype.card (Nat.Partition k)

/-- The conjecture recorded in OEIS A278209: for all `n ≥ 1` and `r`, some `k ≥ 1` has
`p(k) ≡ r (mod n)`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∀ r : ℕ, ∃ k : ℕ, 1 ≤ k ∧ p k % n = r % n := by
  sorry

end OMA.S_oeis_a278209
