import Mathlib

/-!
# MathOverflow 292132

Source: https://mathoverflow.net/questions/292132

For a finite-dimensional Kac algebra, one can choose a basis making the
coefficient tensor of `(a,b) ↦ (ab)⋆` cyclically symmetric, and also a
(possibly different) basis making the coefficient tensor of `Δ ∘ S ∘ ⋆`
cyclically symmetric. Can a single basis be chosen so that both tensors
are cyclically symmetric at once?
-/

open HopfAlgebra Bialgebra
open scoped TensorProduct

namespace OMA.S_mo_292132

/-- A 3-index family of scalars is cyclically symmetric when it is invariant
under a cyclic permutation of the indices. -/
def IsCyclic {n : ℕ} (μ : Fin n → Fin n → Fin n → ℂ) : Prop :=
  ∀ i j k : Fin n, μ i j k = μ j k i

/-- Coefficient tensor of the antilinear map `(a,b) ↦ (a*b)⋆`. -/
noncomputable def mulStarConstants {H : Type} [Semiring H] [HopfAlgebra ℂ H]
    [StarRing H] [StarModule ℂ H] {n : ℕ} (b : Module.Basis (Fin n) ℂ H)
    (i j k : Fin n) : ℂ :=
  b.repr (star (b i * b j)) k

/-- Coefficient tensor of `Δ ∘ S ∘ ⋆`. -/
noncomputable def comulAntipodeStarConstants {H : Type} [Semiring H] [HopfAlgebra ℂ H]
    [StarRing H] [StarModule ℂ H] {n : ℕ} (b : Module.Basis (Fin n) ℂ H)
    (i j k : Fin n) : ℂ :=
  (b.tensorProduct b).repr (comulAlgHom ℂ H (antipode ℂ (star (b k)))) (i, j)

/-- A finite-dimensional Hopf algebra over `ℂ` whose comultiplication is a
star-homomorphism. -/
def IsKacAlgebra (H : Type) [Semiring H] [HopfAlgebra ℂ H] [StarRing H] [StarModule ℂ H] : Prop :=
  Module.Finite ℂ H ∧
    ∀ a : H, comulAlgHom ℂ H (star a) = star (comulAlgHom ℂ H a)

theorem main :
    ∀ (H : Type) [Ring H] [HopfAlgebra ℂ H] [StarRing H] [StarModule ℂ H],
      IsKacAlgebra H →
        ∃ (n : ℕ) (b : Module.Basis (Fin n) ℂ H),
          IsCyclic (mulStarConstants b) ∧
            IsCyclic (comulAntipodeStarConstants b) := by
  sorry

end OMA.S_mo_292132
