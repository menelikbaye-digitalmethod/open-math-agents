import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_2106_11587

abbrev Operator (F : Type) [Field F] :=
  Σ n : ℕ, (Fin n → F) →ₗ[F] (Fin n → F)

def Similar {F : Type} [Field F] (A C : Operator F) : Prop :=
  ∃ e : (Fin A.1 → F) ≃ₗ[F] (Fin C.1 → F), ∀ x, e (A.2 x) = C.2 (e x)

/-- The q-character counts invariant subspaces with the prescribed conjugacy class
of the restriction. A linear intertwiner into the subspace encodes both conditions. -/
noncomputable def character {F : Type} [Field F] (A C : Operator F) : ℕ :=
  Nat.card {W : Submodule F (Fin C.1 → F) //
    ∃ e : (Fin A.1 → F) ≃ₗ[F] W, ∀ x, (e (A.2 x) : Fin C.1 → F) = C.2 (e x)}

/-- Theorem 4.2 of Adithya Balachandran, Nir Gadish, Andrew Huang, and Siwen Sun,
*Product Expansions of q-Character Polynomials* (https://arxiv.org/abs/2106.11587).
In a finite product expansion indexed by distinct conjugacy classes, evaluate
at the chosen representative and subtract the terms of strictly smaller dimension. -/
theorem main :
    ∀ (F : Type) [Field F] [Finite F] (I : Type) [Fintype I]
      (A B : Operator F) (C : I → Operator F) (r : I → ℤ),
      (∀ i j, Similar (C i) (C j) → i = j) →
      (∀ D : Operator F, (character A D : ℤ) * character B D =
        ∑ j, r j * character (C j) D) →
      ∀ i, r i = (character A (C i) : ℤ) * character B (C i) -
        ∑ j, if (C j).1 < (C i).1 then r j * character (C j) (C i) else 0 := by
  sorry

end OMA.S_arxiv_2106_11587
