import Mathlib

/-!
# Coisotropic subspaces and Lagrangian subspaces

Suhas Vadan Gondi, Sarah Kumar, and Abhik Pal, *Syzygies of Isotropic Kalman
Varieties*, Remark 4.2.6.
https://arxiv.org/abs/2606.02921

A subspace of a complex symplectic vector space is coisotropic exactly when it
contains a Lagrangian subspace. In terms of the symplectic orthogonal complement,
coisotropy means containing that complement and being Lagrangian means equality with it.
-/

namespace OMA.S_arxiv_2606_02921

theorem main : ∀ {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (B : LinearMap.BilinForm ℂ V), B.IsAlt → B.Nondegenerate → ∀ K : Submodule ℂ V,
    B.orthogonal K ≤ K ↔ ∃ S : Submodule ℂ V, S ≤ K ∧ S = B.orthogonal S := by
  sorry

end OMA.S_arxiv_2606_02921
