import Mathlib.Algebra.Algebra.Opposite
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace OMA.S_arxiv_2604_04505

/-- A finite-dimensional right A-module in coordinates. -/
abbrev RightModule (K A : Type) [Field K] [Ring A] [Algebra K A] :=
  Σ n : ℕ, Aᵐᵒᵖ →ₐ[K] Module.End K (Fin n → K)

def Intertwines {K A : Type} [Field K] [Ring A] [Algebra K A]
    (M N : RightModule K A) (f : (Fin M.1 → K) →ₗ[K] (Fin N.1 → K)) : Prop :=
  ∀ (a : Aᵐᵒᵖ) (x : Fin M.1 → K), f (M.2 a x) = N.2 a (f x)

def IsBrick {K A : Type} [Field K] [Ring A] [Algebra K A]
    (M : RightModule K A) : Prop :=
  0 < M.1 ∧ ∀ f : Module.End K (Fin M.1 → K),
    Intertwines M M f → f ≠ 0 → Function.Bijective f

def Isomorphic {K A : Type} [Field K] [Ring A] [Algebra K A]
    (M N : RightModule K A) : Prop :=
  ∃ e : (Fin M.1 → K) ≃ₗ[K] (Fin N.1 → K), Intertwines M N e.toLinearMap

/-- Enomoto's Infinite Semibrick Conjecture, stated as Conjecture 1.6. -/
theorem main :
    ∀ (K A : Type) [Field K] [Ring A] [Algebra K A] [Module.Finite K A],
      (∃ M : ℕ → RightModule K A, (∀ i, IsBrick (M i)) ∧
        ∀ i j, i ≠ j → ¬ Isomorphic (M i) (M j)) →
      ∃ N : ℕ → RightModule K A, (∀ i, IsBrick (N i)) ∧
        ∀ i j, i ≠ j →
          ∀ f : (Fin (N i).1 → K) →ₗ[K] (Fin (N j).1 → K),
            Intertwines (N i) (N j) f → f = 0 := by
  sorry

end OMA.S_arxiv_2604_04505
