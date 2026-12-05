import OMAStatements.S_oeis_a279756

/-!
# Reduction of OEIS A279756 (for every prime q there is a prime p = 2 mod q with q <= p < q^2)

`OMA.S_oeis_a279756.main` states the conjecture of the source. We split the range:

* `H1`: for every prime q ≤ 20000 there is a prime p ≡ 2 (mod q) with q ≤ p < q^2. This is a
  finite computation; the step proof checks it in the Lean kernel (one witness per prime, tested against a
  bitset prime sieve).
* `H2`: the same for every prime q > 20000. This is the open part of the conjecture of Ordowski and
  Alkan (a Linnik-type bound for the residue 2); no proof is known.
-/

namespace OMA.R_oeis_a279756_R1

/-- The verified range. -/
def H1 : Prop :=
  ∀ q : ℕ, Nat.Prime q → q ≤ 20000 → ∃ p : ℕ, Nat.Prime p ∧ q ≤ p ∧ p ≡ 2 [MOD q] ∧ p < q ^ 2

/-- The open tail. -/
def H2 : Prop :=
  ∀ q : ℕ, Nat.Prime q → 20000 < q → ∃ p : ℕ, Nat.Prime p ∧ q ≤ p ∧ p ≡ 2 [MOD q] ∧ p < q ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a279756.main := by
  intro h1 h2 q hq
  by_cases h : q ≤ 20000
  · exact h1 q hq h
  · exact h2 q hq (by omega)

end OMA.R_oeis_a279756_R1
