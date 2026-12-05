import OMAStatements.S_oeis_a307818

/-!
# Reduction of OEIS A307818 (every k > 31637 has 2k = p + q with p, q prime and p^2 < 2k - 2)

`OMA.S_oeis_a307818.main` states the conjecture of the source. We split the range:

* `H1`: for 31637 < k ≤ 60000, 2k = p + q with p, q prime and p^2 < 2k - 2. This is a finite
  computation; the step proof checks it in the Lean kernel (one witness p per k, tested against a
  bitset prime sieve).
* `H2`: the same for every k > 60000. This is the open part of the conjecture that 31637 is the last
  term (it strengthens the binary Goldbach conjecture); the entry gives no proof, only data.
-/

namespace OMA.R_oeis_a307818_R1

/-- The verified range. -/
def H1 : Prop :=
  ∀ k : ℕ, 31637 < k → k ≤ 60000 → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2

/-- The open tail. -/
def H2 : Prop :=
  ∀ k : ℕ, 60000 < k → ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2 * k ∧ p ^ 2 < 2 * k - 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a307818.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 60000
  · exact h1 n hn h
  · exact h2 n (by omega)

end OMA.R_oeis_a307818_R1
