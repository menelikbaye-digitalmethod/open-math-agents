import Mathlib

/-!
# Multivariate Combinatorial Nullstellensatz

Source: https://arxiv.org/html/1910.01095v5, Theorem 4.
Credit: @harryxo

For a polynomial over a field with variables grouped into blocks, suppose there is a
nonzero monomial attaining the maximum degree in every block. If the algebraic degree
of every finite point set exceeds the corresponding block degree, the polynomial
has a nonzero evaluation on the product of those sets.

## Formalization notes

* `Fin m` indexes the blocks and `Fin (widths i)` the variables of block `i`. Their
  dependent sum indexes the variables of the entire polynomial.
* `monomialBlockDegree` sums the exponents in one block. The support bound and the
  simultaneous witness `α` express both the stated block degrees and the nonzero
  coefficient of a monomial attaining all of them.
* `DegreeExceeds S d` says that every polynomial of total degree at most `d` which
  vanishes on `S` is zero. This is equivalent to the source's condition that the
  minimum degree of a nonzero vanishing polynomial exceeds `d`.
* The conclusion combines one point in every `S i` into an evaluation on the full
  set of variables. A disproof would give a multigrid and polynomial satisfying the
  hypotheses for which every evaluation on the grid is zero.
-/

namespace OMA.S_arxiv_1910_01095

abbrev Variables {m : ℕ} (widths : Fin m → ℕ) := Σ i : Fin m, Fin (widths i)

def monomialBlockDegree {m : ℕ} {widths : Fin m → ℕ}
    (a : Variables widths →₀ ℕ) (i : Fin m) : ℕ :=
  ∑ j : Fin (widths i), a ⟨i, j⟩

def DegreeExceeds {K : Type} [Field K] {n : ℕ}
    (S : Finset (Fin n → K)) (d : ℕ) : Prop :=
  ∀ q : MvPolynomial (Fin n) K, q.totalDegree ≤ d →
    (∀ x ∈ S, MvPolynomial.eval x q = 0) → q = 0

theorem main :
    ∀ (K : Type) [Field K] (m : ℕ) (widths : Fin m → ℕ),
      0 < m → (∀ i, 0 < widths i) →
      ∀ (p : MvPolynomial (Variables widths) K) (d : Fin m → ℕ)
        (S : (i : Fin m) → Finset (Fin (widths i) → K)),
        (∀ a ∈ p.support, ∀ i, monomialBlockDegree a i ≤ d i) →
        (∃ α ∈ p.support, ∀ i, monomialBlockDegree α i = d i) →
        (∀ i, DegreeExceeds (S i) (d i)) →
        ∃ t : (i : Fin m) → Fin (widths i) → K, (∀ i, t i ∈ S i) ∧
          MvPolynomial.eval (fun j => t j.1 j.2) p ≠ 0 := by
  sorry

end OMA.S_arxiv_1910_01095
