import Mathlib

/-!
# Orthogonal differences of nested subobjects

Inbar Klang, Josefien Kuijper, Cary Malkiewich, David Mehrle, and Thor Wittich,
*Higher Spherical Scissors Congruence II: Comodules*, Lemma 2.18.
https://arxiv.org/abs/2610.35567

For nested subobjects, consecutive orthogonal differences sum directly to the
total difference. Taking out the first difference recovers the second.
For the spherical and hyperbolic cases the subspaces are those in the ambient
bilinear space. For the Euclidean case they are the kernels of the restrictions
of the distinguished linear functional, inside its kernel. In each case the
forms on the subspaces are the nondegenerate restrictions from Definition 2.6.
-/

namespace OMA.S_arxiv_2610_35567

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def difference (B : LinearMap.BilinForm ℝ V) (U W : Submodule ℝ V) : Submodule ℝ V :=
  U ⊓ B.orthogonal W

theorem main : ∀ {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (B : LinearMap.BilinForm ℝ V) (hB : B.IsSymm)
    (U₁ U₂ U₃ : Submodule ℝ V) (h₁₂ : U₁ ≤ U₂) (h₂₃ : U₂ ≤ U₃)
    (h₁ : (B.restrict U₁).Nondegenerate) (h₂ : (B.restrict U₂).Nondegenerate),
    Disjoint (difference B U₂ U₁) (difference B U₃ U₂) ∧
    difference B U₂ U₁ ⊔ difference B U₃ U₂ = difference B U₃ U₁ ∧
    difference B (difference B U₃ U₁) (difference B U₂ U₁) = difference B U₃ U₂ := by
  sorry

end OMA.S_arxiv_2610_35567
