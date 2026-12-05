import Mathlib
/-! # Local A-packet is singleton for unramified place?
https://mathoverflow.net/questions/410024

Use the spherical LLC description: monodromy is zero and the Frobenius-semisimple Weil action is a sum of unramified characters. `χ` lists their values on Weil elements in an eigenbasis. Only the stated cardinality formula for the component group is needed: index its sign factors by `I` and choose an irreducible symplectic constituent for each factor. -/
namespace OMA.S_mo_410024

def act {W : Type*} {n : ℕ} (χ : Fin n → W → ℂ) (w : W) (x : Fin n → ℂ) : Fin n → ℂ := fun j => χ j w * x j

def Stable {W : Type*} {n : ℕ} (χ : Fin n → W → ℂ) (U : Submodule ℂ (Fin n → ℂ)) : Prop := ∀ w x, x ∈ U → act χ w x ∈ U

def IrrSymp {W : Type*} {n : ℕ} (χ : Fin n → W → ℂ) (U : Submodule ℂ (Fin n → ℂ)) : Prop :=
  U ≠ ⊥ ∧ Stable χ U ∧ (∀ V ≤ U, Stable χ V → V = ⊥ ∨ V = U) ∧
  ∃ B : U →ₗ[ℂ] U →ₗ[ℂ] ℂ, (∀ x, B x x = 0) ∧ (∀ x, (∀ y, B x y = 0) → x = 0) ∧
    ∀ w (x y : U) (hx : act χ w x ∈ U) (hy : act χ w y ∈ U), B ⟨_, hx⟩ ⟨_, hy⟩ = B x y

theorem main : ∀ {W : Type*} {n : ℕ} (χ : Fin n → W → ℂ) (I S : Type*) [Fintype I] [Fintype S] [Group S],
  (∀ i : I, ∃ U, IrrSymp χ U) → Fintype.card S = 2 ^ Fintype.card I → Fintype.card S = 1 := by sorry
end OMA.S_mo_410024
