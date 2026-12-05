import OMAStatements.S_oeis_a155904

/-!
# Reduction of OEIS A155904 (every odd m >= 15 is p + 2^x + 5 * 2^y with p an odd prime and x, y >= 1)

`OMA.S_oeis_a155904.main` states the conjecture of the source. We split the range:

* `H1`: every odd m with 15 ≤ m ≤ 2·50000 + 1 is p + 2^x + 5·2^y with p an odd prime and x, y ≥ 1. This
  is a finite computation; the step proof checks it in the Lean kernel (one witness pair per m, tested
  against a bitset prime sieve).
* `H2`: the same for every larger odd m. This is the open part of Sun's conjecture; the entry gives no
  proof, only data.
-/

namespace OMA.R_oeis_a155904_R2

/-- The verified range. -/
def H1 : Prop :=
  ∀ m : ℕ, 15 ≤ m → Odd m → m ≤ 2 * 50000 + 1 → ∃ p x y : ℕ, p.Prime ∧ p ≠ 2 ∧ 1 ≤ x ∧ 1 ≤ y ∧ m = p + 2 ^ x + 5 * 2 ^ y

/-- The open tail. -/
def H2 : Prop :=
  ∀ m : ℕ, 15 ≤ m → Odd m → 2 * 50000 + 1 < m → ∃ p x y : ℕ, p.Prime ∧ p ≠ 2 ∧ 1 ≤ x ∧ 1 ≤ y ∧ m = p + 2 ^ x + 5 * 2 ^ y

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a155904.main := by
  intro h1 h2 m hm1 hm
  by_cases h : m ≤ 2 * 50000 + 1
  · exact h1 m hm1 hm h
  · exact h2 m hm1 hm (by omega)

end OMA.R_oeis_a155904_R2
