import OMAStatements.S_oeis_a131618

/-!
# Reduction of OEIS A131618 (the digit 4 occurs in 3^k for every k > 106)

`OMA.S_oeis_a131618.main` states the conjecture of the entry. We split the range of the exponent:

* `H1`: the claim about the excluded exponent, and the digit 4 occurs in the decimal expansion of 3^k
  for 106 < k ≤ 50000. This is a finite computation; the step proof checks it in the Lean kernel by a
  structural walk over the last 200 decimal digits of 3^k (a zero digit is accepted only at a position below
  the length of 3^k).
* `H2`: the same for every k > 50000. This is the open part of the conjecture; nothing beyond numerical
  evidence is known (the entry states it as a conjecture).
-/

namespace OMA.R_oeis_a131618_R1

/-- The verified range. -/
def H1 : Prop :=
  (¬ 4 ∈ Nat.digits 10 (3 ^ 106)) ∧
    ∀ k : ℕ, 106 < k → k ≤ 50000 → 4 ∈ Nat.digits 10 (3 ^ k)

/-- The open tail. -/
def H2 : Prop :=
  ∀ k : ℕ, 50000 < k → 4 ∈ Nat.digits 10 (3 ^ k)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a131618.main := by
  intro h1 h2
  refine ⟨h1.1, fun k hv => ?_⟩
  by_cases h : k ≤ 50000
  · exact h1.2 k hv h
  · exact h2 k (by omega)

end OMA.R_oeis_a131618_R1
