import Mathlib

/-!
# Hamming graph and independent sets

Source: https://mathoverflow.net/questions/192279
Credit: @JeremyDevs

Question (MathOverflow 192279, 2015). The Hamming graph `H(d,q)` has vertex set `S^d`, the set
of all ordered `d`-tuples of elements of a set `S` of `q` elements, and its edges are all pairs
of vertices which differ in exactly one coordinate. First question: is the exact independence
number of `H(d,q)` known? (The second question, counting the independent sets of each size, is
open-ended and not formalized.)

The answer is yes: the independence number is `q^{d-1}` (answers at the source: two words of an
independent set differ in the first `d-1` coordinates, and the words
`(c_1, …, c_{d-1}, c_1 + ⋯ + c_{d-1})` over `ℤ/q` form an independent set). `main` states that
the independence number of `H(d,q)` equals `q^{d-1}` for all `d, q ≥ 1`.

Conventions:
* `S = Fin q`, vertices are functions `Fin d → Fin q`; a set `A` of vertices is independent when
  no two of its elements differ in exactly one coordinate (`IsIndep`).
* The equality of the independence number with `q^{d-1}` is stated as: some independent set has
  `q^{d-1}` elements and every independent set has at most `q^{d-1}` elements.
* `d ≥ 1` and `q ≥ 1` are assumed (for `d = 0` or `q = 0` the formula `q^{d-1}` is not
  meaningful).
-/

namespace OMA.S_mo_192279

/-- `A` is an independent set of the Hamming graph `H(d,q)`: no two words of `A` differ in
exactly one coordinate. -/
def IsIndep (d q : ℕ) (A : Finset (Fin d → Fin q)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, (Finset.univ.filter (fun i => x i ≠ y i)).card ≠ 1

/-- The independence number of the Hamming graph `H(d,q)` is `q^{d-1}`. -/
theorem main : ∀ d q : ℕ, 1 ≤ d → 1 ≤ q →
    (∃ A : Finset (Fin d → Fin q), IsIndep d q A ∧ A.card = q ^ (d - 1)) ∧
    ∀ A : Finset (Fin d → Fin q), IsIndep d q A → A.card ≤ q ^ (d - 1) := by
  sorry

end OMA.S_mo_192279
