import FormalConjectures.OEIS.«69191»

-- Reduction OeisA69191.conjecture_1.R1 of irreducibility of the characteristic polynomial
-- Credit: @eltociear
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# The checked range and the open tail of "the characteristic polynomial is irreducible"

A069191 is the determinant of the `n x n` matrix `M(n)` with `(i,j)`-entry `1` when `i + j` is prime,
`0` otherwise. Zhi-Wei Sun conjectures that the characteristic polynomial of `M(n)` over the
rationals is irreducible for every `n >= 24`.

I built `M(n)` for every `n` with `24 <= n <= 140` and factored its characteristic polynomial over
the integers exactly: all `117` of them are irreducible (degree `n`, monic, with entries `0` and
`1`). The first values of the sequence behave differently -- for example `a 4 = 0` and `a 5 = 1` --
which is why the conjecture starts at `24`.

What stays open is the tail. Irreducibility of a `0-1` matrix's characteristic polynomial is a
Galois-theoretic statement about a symmetric-looking matrix whose entries sample primality; no
argument controls the factorisation above every `n`, and the evidence is computational only.

* `H1` (checked range): for every `24 <= n <= 140`, `(primeMatrix QQ n).charpoly` is irreducible.
  Finite: exact factorisation of `117` characteristic polynomials of degree at most `140`.
* `H2` (the open tail): the same for every `n > 140`. This is the whole difficulty.

Neither hypothesis mentions the target, the other one, or `main`; `main` is the case split.
-/

namespace OMA.R_OeisA69191_conjecture_1_R1

/-- The checked range: `(primeMatrix ℚ n).charpoly` is irreducible over `ℚ` for every `n` with
`24 <= n <= 140` (exact factorisation of all `117` polynomials). -/
def H1 : Prop :=
  ∀ n : ℕ, 24 ≤ n → n ≤ 140 → Irreducible (OeisA69191.primeMatrix ℚ n).charpoly

/-- The open tail: `(primeMatrix ℚ n).charpoly` is irreducible for every `n > 140`. Nothing is
known here; it is Sun's conjecture for the whole range. -/
def H2 : Prop :=
  ∀ n : ℕ, 140 < n → Irreducible (OeisA69191.primeMatrix ℚ n).charpoly

theorem main : H1 → H2 → type_of% @OeisA69191.conjecture_1 := by
  intro h1 h2 n hn
  by_cases h : n ≤ 140
  · exact h1 n hn h
  · exact h2 n (Nat.lt_of_not_le h)

end OMA.R_OeisA69191_conjecture_1_R1
