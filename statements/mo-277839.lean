import Mathlib

/-!
# Irreducibility of polynomials corresponding to sequences

Source: https://mathoverflow.net/questions/277839

Let `a_1 < a_2 < a_3 < ...` be a strictly increasing sequence of natural numbers. For an index
`i ≥ 1`, attach to every choice of signs the polynomial

  `x^(a_i) ± x^(a_(i-1)) ± ... ± x^(a_1) ± 1`,

whose leading term `x^(a_i)` has coefficient `+1` and each of the lower terms
`x^(a_(i-1)), ..., x^(a_1)` and the constant term `1` carries its own sign. The index `i` is
called nice when some choice of signs makes this polynomial irreducible over `ℚ`, and the
sequence is called pretty when every index `i ≥ 1` is nice (the set of nice indices is all
of `ℕ = {1, 2, 3, ...}`; for example `a_n = n` is pretty by a cited paper).

Only Question 0 of the post is stated here: Is there an example of a non-pretty sequence?
Questions 1 to 5 of the post (about Fibonacci, Catalan and prime sequences, which sets of
sign words occur, and related questions) are separate questions and are not stated here.

Formalization. The sequence is a function `a : ℕ → ℕ` of which only the values `a 1, a 2, ...`
are used: it is strictly increasing on `{1, 2, 3, ...}`, and `0 < a 1`, so that the monomials
`x^(a_1)` and `1` are distinct (the sequence consists of positive integers; if `a_1 = 0` were
allowed, the index `1` would fail to be nice for a trivial reason). A choice of signs is a map
`ε : ℕ → ℤˣ` (the units of `ℤ` are exactly `1` and `-1`): `ε j` is the sign of `x^(a_j)` for
`1 ≤ j < i`, and `ε 0` is the sign of the constant term; the other values of `ε` are not used.
The question asks for the existence of a non-pretty sequence, so the statement is that such a
sequence exists.
-/

open Polynomial

namespace OMA.S_mo_277839

/-- The polynomial `x^(a_i) + ε_(i-1) x^(a_(i-1)) + ... + ε_1 x^(a_1) + ε_0` over `ℚ`, where every
sign `ε_j` is `1` or `-1`. -/
noncomputable def signedPoly (a : ℕ → ℕ) (i : ℕ) (ε : ℕ → ℤˣ) : ℚ[X] :=
  X ^ a i + ∑ j ∈ Finset.Ico 1 i, C (((ε j : ℤ) : ℚ)) * X ^ a j + C (((ε 0 : ℤ) : ℚ))

/-- The index `i` is nice for the sequence `a`: some choice of signs makes the polynomial
`x^(a_i) ± x^(a_(i-1)) ± ... ± x^(a_1) ± 1` irreducible over `ℚ`. -/
def Nice (a : ℕ → ℕ) (i : ℕ) : Prop :=
  ∃ ε : ℕ → ℤˣ, Irreducible (signedPoly a i ε)

/-- The sequence `a` is pretty: every index `i ≥ 1` is nice. -/
def Pretty (a : ℕ → ℕ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → Nice a i

/-- Question 0: there is a strictly increasing sequence `a_1 < a_2 < ...` of positive integers
that is not pretty. -/
theorem main :
    ∃ a : ℕ → ℕ, StrictMonoOn a (Set.Ici 1) ∧ 0 < a 1 ∧ ¬ Pretty a := by
  sorry

end OMA.S_mo_277839
