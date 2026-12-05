import Mathlib

/-!
# Diagonal bases for subgroups of finite-rank free abelian groups

J. Gispert, Z. Haniková, T. Moraschini, and M. Stronkowski,
*Structural completeness in many-valued logics with rational constants*,
Theorem 6.12.
https://arxiv.org/abs/2108.03049

A nontrivial subgroup of a finite-rank free abelian group is free.
There are bases of the ambient group and the subgroup in which
each subgroup basis vector is a positive integer multiple of
the corresponding vector in an initial segment of the ambient basis.
-/

namespace OMA.S_arxiv_2108_03049

open Module

theorem main : ∀ {F : Type*} [AddCommGroup F]
    (m : ℕ) (G : Submodule ℤ F) (_ : G ≠ ⊥) (_ : Basis (Fin m) ℤ F),
    ∃ (k : ℕ) (hkm : k ≤ m) (e : Basis (Fin m) ℤ F)
      (g : Basis (Fin k) ℤ G) (d : Fin k → ℕ),
      (∀ i, 0 < d i) ∧ ∀ i, (g i : F) = (d i : ℤ) • e (Fin.castLE hkm i) := by
  sorry

end OMA.S_arxiv_2108_03049
