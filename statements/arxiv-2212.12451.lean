import Mathlib

/-!
# Odd power sums of squares of anticommuting elements are squares

Source: https://arxiv.org/abs/2212.12451 (Kieran Calvert, Two families of Dirac-like operators
for Drinfeld's Hecke algebra, Proposition 3.8 and its proof, using Remark 3.6)

> Every odd symmetric power polynomial in the squares of the Jucys-Murphy elements is a square
> of an odd symmetric polynomial in the Jucys-Murphy elements.

with, from the proof: "Suppose that k is odd. Let P_k = Σ_{i=1}^n (M_i^2)^k and let
Q_k = Σ_{i=1}^n (M_i)^k. We claim that P_k = Q_k^2." The only property of the Jucys-Murphy
elements M_1, ..., M_n of the twisted group algebra of S_n used there is Remark 3.6:

> The Jucys-Murphy elements anti-commute, that is M_i M_j = -M_j M_i if i ≠ j.

What is stated: the identity P_k = Q_k^2 of the proof, for every odd k, for any n elements
M_1, ..., M_n of an arbitrary (not necessarily commutative) ring that pairwise anticommute.
This is a generalisation of the paper's statement: the Jucys-Murphy elements of the twisted
group algebra of S_n (which are not constructed here, as Mathlib has no spin symmetric group
algebra) are one such family by Remark 3.6, and the paper's proposition is the special case
of this identity for them.

Conventions: the ring is any `Ring R`; the elements are a family `M : Fin n → R` (index i ↦
M_{i+1}); anticommutation is `M i * M j = -(M j * M i)` for `i ≠ j`; k is a natural number with
`Odd k`; the power sums are finite sums over `Fin n`.
-/

namespace OMA.S_arxiv_2212_12451

theorem main : ∀ (R : Type) [Ring R] (n : ℕ) (M : Fin n → R),
    (∀ i j, i ≠ j → M i * M j = -(M j * M i)) →
      ∀ k : ℕ, Odd k → ∑ i, (M i ^ 2) ^ k = (∑ i, M i ^ k) ^ 2 := by
  sorry

end OMA.S_arxiv_2212_12451
