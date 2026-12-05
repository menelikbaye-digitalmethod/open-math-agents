import Mathlib

/-!
# Centralizer dimensions in generalized Takiff algebras are concave

Source: https://arxiv.org/abs/2506.11562, Proposition 2.5 of
*Relative modality of elements in generalized Takiff Lie algebras*,
by Hugo Mathevet.

For a fixed series `x`, the dimension of the centralizer of its truncation
modulo `T^(m+1)` is a concave sequence in `m`. The truncated adjoint map
is written in coefficients using the convolution of the Lie bracket.
-/

namespace OMA.S_arxiv_2506_11562

def coefficient {g : Type} [Zero g] {m : ℕ} (y : Fin m → g) (i : ℕ) : g :=
  if h : i < m then y ⟨i, h⟩ else 0

def truncAdj {g : Type} [LieRing g] [LieAlgebra ℂ g] (x : ℕ → g) (m : ℕ) :
    (Fin m → g) →ₗ[ℂ] (Fin m → g) where
  toFun y i := ∑ j ∈ Finset.range (i.val + 1), ⁅x (i.val - j), coefficient y j⁆
  map_add' y z := by
    funext i
    simp only [coefficient, Pi.add_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    split <;> simp [lie_add]
  map_smul' r y := by
    funext i
    simp only [coefficient, Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    split <;> simp

noncomputable def centralizerDim {g : Type} [LieRing g] [LieAlgebra ℂ g] (x : ℕ → g) (m : ℕ) : ℕ :=
  Module.finrank ℂ (LinearMap.ker (truncAdj x (m + 1)))

theorem main : ∀ {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    (x : ℕ → g) (m : ℕ), centralizerDim x (m + 2) + centralizerDim x m ≤
      2 * centralizerDim x (m + 1) := by
  sorry

end OMA.S_arxiv_2506_11562
