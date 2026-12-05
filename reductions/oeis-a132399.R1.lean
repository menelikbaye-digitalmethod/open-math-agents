import OMAStatements.S_oeis_a132399

/-!
# Reduction of OEIS A132399 (every n other than 216 is a prime or 0 plus a triangular number)

`OMA.S_oeis_a132399.main` states the conjecture of the entry. We split the range:

* `H1`: every n ≤ 70000 other than 216 is i + k(k+1)/2 with i = 0 or i prime. This is a finite
  computation; the step proof checks it in the Lean kernel (one witness k per n, tested against a
  bitset prime sieve).
* `H2`: the same for every n > 70000. This is the open part of Sun's conjecture. The entry reports no
  counterexample below 10^12 (D. S. McNeil, T. D. Noe), far beyond the range of H1; no proof is known.
-/

namespace OMA.R_oeis_a132399_R1

/-- The verified range. -/
def H1 : Prop :=
  ∀ n : ℕ, n ≠ 216 → n ≤ 70000 → 0 < OMA.S_oeis_a132399.a n

/-- The open tail. -/
def H2 : Prop :=
  ∀ n : ℕ, n ≠ 216 → 70000 < n → 0 < OMA.S_oeis_a132399.a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a132399.main := by
  intro h1 h2 n hn
  by_cases h : n ≤ 70000
  · exact h1 n hn h
  · exact h2 n hn (by omega)

end OMA.R_oeis_a132399_R1
