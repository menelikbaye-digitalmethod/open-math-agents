import Mathlib

/-!
# Continuous functions on HLS groupoids
Source: https://mathoverflow.net/questions/480367
Credit: @Aryan-Poonacha
Omar Mohsen's answer of 2024-10-09 identifies the missing point at infinity.
Only the Lean formalization is this submission's own.
The displayed Sₜ uses n ∈ ℕ. The subgroup at infinity is trivial, and the bundle carries the quotient topology.
The multiplication and involution laws for the extension are written fiberwise.
-/
namespace OMA.S_mo_480367

def Bundle {Γ : Type*} [Group Γ] (N : OnePoint ℕ → Subgroup Γ) :=
  Σ k : OnePoint ℕ, Γ ⧸ N k

noncomputable def point {Γ : Type*} [Group Γ] (N : OnePoint ℕ → Subgroup Γ)
    [∀ k, (N k).Normal] (k : OnePoint ℕ) (g : Γ) : Bundle N :=
  ⟨k, QuotientGroup.mk' (N k) g⟩

noncomputable instance {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    (N : OnePoint ℕ → Subgroup Γ) [∀ k, (N k).Normal] : TopologicalSpace (Bundle N) :=
  TopologicalSpace.coinduced (fun p : OnePoint ℕ × Γ => point N p.1 p.2) inferInstance

def sectionSet {Γ : Type*} [Group Γ] (N : OnePoint ℕ → Subgroup Γ)
    [∀ k, (N k).Normal] (g : Γ) : Set (Bundle N) :=
  Set.range (fun n : ℕ => point N (n : OnePoint ℕ) g)

theorem main :
    ∀ (Γ : Type*) [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
        (N : OnePoint ℕ → Subgroup Γ) [∀ k, (N k).Normal],
      (∀ k : OnePoint ℕ, (∀ n : ℕ, (n : OnePoint ℕ) ≠ k) → N k = ⊥) →
      Antitone (fun n : ℕ => N (n : OnePoint ℕ)) →
      (∀ n : ℕ, Finite (Γ ⧸ N (n : OnePoint ℕ))) → T2Space (Bundle N) →
      ∃ L : MonoidAlgebra ℂ Γ →ₗ[ℂ] CompactlySupportedContinuousMap (Bundle N) ℂ,
        Function.Injective L ∧
        (∀ (g : Γ) (x : Bundle N), L (MonoidAlgebra.of ℂ Γ g) x =
          (sectionSet N g).indicator (fun _ => (1 : ℂ)) x) ∧
        (∀ (a b : MonoidAlgebra ℂ Γ) (k : OnePoint ℕ) (z : Γ ⧸ N k),
          L (a * b) ⟨k, z⟩ = finsum (fun h : Γ ⧸ N k =>
            L a ⟨k, h⟩ * L b ⟨k, h⁻¹ * z⟩)) ∧
        (∀ (c : Γ →₀ ℂ) (k : OnePoint ℕ) (z : Γ ⧸ N k),
          L (c.sum (fun g w => star w • MonoidAlgebra.of ℂ Γ (g⁻¹))) ⟨k, z⟩ =
            star (L (c.sum (fun g w => w • MonoidAlgebra.of ℂ Γ g)) ⟨k, z⁻¹⟩)) := by
  sorry

end OMA.S_mo_480367
