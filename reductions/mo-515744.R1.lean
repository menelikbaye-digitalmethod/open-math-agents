import OMAStatements.S_mo_515744

/-!
# Reduction of MathOverflow 515744 (every prime p >= 3 is 2p1 - p2 for distinct primes p1, p2)

`OMA.S_mo_515744.main` states the conjecture of the source. We split the range:

* `H1`: every prime p with 3 ≤ p ≤ 30000 is 2p₁ - p₂ for distinct primes p₁, p₂. This is a
  finite computation; the step proof checks it in the Lean kernel (one witness per prime, tested against a
  bitset prime sieve).
* `H2`: the same for every prime p > 30000. This is the open part (a three-term arithmetic progression
  of primes starting at p, a case of the Green-Tao linear-equations conjecture); the asker checked
  it up to 10^10, and no proof is known.
-/

namespace OMA.R_mo_515744_R1

/-- The verified range. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 3 ≤ p → p ≤ 30000 → ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ p + p₂ = 2 * p₁

/-- The open tail. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 30000 < p → ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧ p + p₂ = 2 * p₁

theorem main : H1 → H2 → type_of% @OMA.S_mo_515744.main := by
  intro h1 h2 p hp hp3
  by_cases h : p ≤ 30000
  · exact h1 p hp hp3 h
  · exact h2 p hp (by omega)

end OMA.R_mo_515744_R1
