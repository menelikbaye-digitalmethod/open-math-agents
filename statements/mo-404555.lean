import Mathlib

open scoped BigOperators Matrix

namespace OMA.S_mo_404555

abbrev Config (V : Type*) := V → Bool

def bitMass (ρ : ℝ) (b : Bool) : ℝ := if b then ρ else 1-ρ

def bitCentered (ρ : ℝ) (b : Bool) : ℝ := (if b then 1 else 0)-ρ

noncomputable def productMass {V : Type*} [Fintype V] (ρ : ℝ) (η : Config V) : ℝ :=
  ∏ x, bitMass ρ (η x)

def coordinate {V : Type*} (ρ : ℝ) : Matrix (Config V) V ℝ :=
  fun η x => bitCentered ρ (η x)

noncomputable def jump {A I : Type*} [Fintype I] (rate : I → ℝ)
    (move : I → A → A) : Matrix A A ℝ := by
  classical
  exact fun a b => ∑ i, rate i * ((if b = move i a then 1 else 0) - (if b = a then 1 else 0))

theorem main : ∀ (V : Type*) [Fintype V] [DecidableEq V] (ρ : ℝ),
    (∑ η : Config V, productMass ρ η) = 1 ∧
    (∀ σ : Equiv.Perm V, ∀ η : Config V, productMass ρ (η ∘ σ) = productMass ρ η) ∧
    (∀ x : V, (∑ η : Config V, productMass ρ η * coordinate ρ η x) = 0) ∧
    (∀ (w : Equiv.Perm V → ℝ) (x y : V),
      (∑ σ : Equiv.Perm V, w σ *
        ∑ η : Config V, productMass ρ η * (coordinate ρ η (σ x) * coordinate ρ η y)) =
      ρ*(1-ρ) * ∑ σ : Equiv.Perm V, w σ * (if σ x = y then 1 else 0)) ∧
    (∀ (I : Type*) [Fintype I] (rate : I → ℝ) (σ : I → Equiv.Perm V) (n : ℕ),
      let L := jump rate (fun i (η : Config V) => η ∘ σ i);
      let Q := jump rate (fun i (x : V) => σ i x);
      L^n * coordinate ρ = coordinate ρ * (Qᵀ)^n) := by
  sorry

end OMA.S_mo_404555
