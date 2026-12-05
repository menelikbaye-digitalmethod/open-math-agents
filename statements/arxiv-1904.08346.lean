import Mathlib

/-!
# Squarefree spanning set for the Dot–Line algebra

Jorge Espinoza and David Plaza, *Blob algebra and two-color Soergel calculus*, Lemma 3.2.
https://arxiv.org/abs/1904.08346

The Dot–Line algebra is the complex polynomial algebra modulo the quadratic relations
of Definition 3.1. The squarefree monomials span this quotient, giving the dimension bound.
-/

noncomputable section

namespace OMA.S_arxiv_1904_08346

open scoped BigOperators

def relations (n : ℕ) : Ideal (MvPolynomial (Fin n) ℂ) :=
  Ideal.span (Set.range fun i : Fin n =>
    MvPolynomial.X i ^ 2 + 2 * MvPolynomial.X i *
      ∑ j ∈ Finset.univ.filter (· < i), MvPolynomial.X j)

abbrev DotLine (n : ℕ) := MvPolynomial (Fin n) ℂ ⧸ relations n

def generator {n : ℕ} (i : Fin n) : DotLine n :=
  Ideal.Quotient.mk (relations n) (MvPolynomial.X i)

def squarefree {n : ℕ} (s : Finset (Fin n)) : DotLine n :=
  ∏ i ∈ s, generator i

theorem main : ∀ (n : ℕ), 0 < n →
    Submodule.span ℂ (Set.range (squarefree (n := n))) = ⊤ ∧
    Module.finrank ℂ (DotLine n) ≤ 2 ^ n := by
  sorry

end OMA.S_arxiv_1904_08346
