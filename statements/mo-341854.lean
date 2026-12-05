import Mathlib

/-!
# Matrices whose pairwise products form a basis

Source: https://mathoverflow.net/questions/341854
Credit: @lightsmite

Question (Alex Meiburg, MathOverflow 341854, 2019-09-17). The Pauli matrices `X, Y` square to `I`
and `I, X, Y, XY` form a basis of the 2x2 matrices; with the five gamma matrices
`γ⁰, …, γ³, γ⁵` (each squaring to `I`), the empty product, the five matrices and their pairwise
products form a basis of the 4x4 matrices. "For `n × n` matrices, the space has `n²` dimensions;
with `k` 'generators', we have `1 + k + k(k-1)/2` at-most-quadratic products. Thus this can only
work for integer solutions of `n² = 1 + k(k+1)/2`. The above cases are solutions with
`(n,k) = (2,2)` and `(4,5)`. The Diophantine equation ... has solutions at
`n = 2, 4, 11, 23, 64, 134, 373, 781, 2174, …` ... Question: Is there such a set of 15 matrices
(or, in general, is there always a solution for the `n` above)?"

Formalization notes:
* `main` states the general affirmative alternative: for every solution `(n, k)` of
  `n² = 1 + k(k+1)/2` there are `k` complex `n × n` matrices `M i`, each with `M i * M i = 1`,
  such that `1`, the `M i`, and one product of `M i` and `M j` for each pair `i ≠ j` form a basis
  (linearly independent and spanning) of `Matrix (Fin n) (Fin n) ℂ`. The case `n = 11, k = 15`
  is the instance asked first. No `answer(...)` is used; the descriptive follow-up
  ("is there a nice construction, or key property they all share") is not formalized.
* Scalars are `ℂ`, as for the Pauli and gamma matrices of the source (`Z = iXY`, `γ⁵ = iγ⁰γ¹γ²γ³`).
* `k(k+1)` is always even, so the ℕ division `k * (k + 1) / 2` is exact. The solution `(1, 0)`
  (only the empty product `1`) is trivially included.
* Since the generators need not anticommute, `M i * M j` and `M j * M i` are different. Following
  the author's comment ("I suppose I was thinking we would pick one ordering arbitrarily"), for each
  unordered pair `{i, j}` (stored as `i < j`) a Boolean `o` chooses which of the two products is
  used; `o` is existentially quantified. The commutator variant mentioned in the comments is not
  the question asked and is not formalized.
* Numerical sanity check (Python, floating point): for `(n,k) = (2,2), (4,5), (11,15), (23,32)`,
  `k` random complex involutions `S D S⁻¹` (`D = diag(±1)` with both signs present) give a family
  of rank `n²`, for the order `i < j` and for random orientations alike; involutions `±I` give
  rank `1`. This is evidence only, not a proof for any `n`.
-/

namespace OMA.S_mo_341854

/-- Index type of the at-most-quadratic products in `k` generators: the empty product, the `k`
generators, and one index for each unordered pair `{i, j}`, stored as the ordered pair with
`i < j`. It has `1 + k + k(k-1)/2` elements. -/
abbrev Idx (k : ℕ) := Unit ⊕ Fin k ⊕ {p : Fin k × Fin k // p.1 < p.2}

/-- The family of products: `1`, each `M i`, and for each pair `i < j` the product `M i * M j` if
`o` is `true` on that pair and `M j * M i` otherwise. -/
def products {n k : ℕ} (M : Fin k → Matrix (Fin n) (Fin n) ℂ)
    (o : {p : Fin k × Fin k // p.1 < p.2} → Bool) : Idx k → Matrix (Fin n) (Fin n) ℂ
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl i) => M i
  | Sum.inr (Sum.inr p) => if o p then M p.1.1 * M p.1.2 else M p.1.2 * M p.1.1

theorem main : ∀ n k : ℕ, n ^ 2 = 1 + k * (k + 1) / 2 →
    ∃ (M : Fin k → Matrix (Fin n) (Fin n) ℂ) (o : {p : Fin k × Fin k // p.1 < p.2} → Bool),
      (∀ i, M i * M i = 1) ∧ LinearIndependent ℂ (products M o) ∧
        Submodule.span ℂ (Set.range (products M o)) = ⊤ := by
  sorry

end OMA.S_mo_341854
