import Mathlib
/-! # Two notions of stability
https://mathoverflow.net/questions/440501

For a quiver representation, King's character stability is compared with the
Bridgeland slope stability coming from the central charge
`Z_theta(M) = -theta(dim M) + i*|dim M|`.  This is the standard precise
comparison in the quiver heart; varying theta gives the corresponding family
of Bridgeland stability conditions. -/
namespace OMA.S_mo_440501
open scoped BigOperators
variable {V : Type} [Fintype V] [Quiver V]
abbrev Rep (d : V → ℕ) := ∀ {i j : V}, (i ⟶ j) → (Fin (d i) → ℝ) →ₗ[ℝ] (Fin (d j) → ℝ)
abbrev Family (d : V → ℕ) := ∀ i, Submodule ℝ (Fin (d i) → ℝ)
def subrep {d : V → ℕ} (A : Rep d) (U : Family d) : Prop := ∀ {i j} (a : i ⟶ j), ∀ x ∈ U i, A a x ∈ U j
noncomputable def dims {d : V → ℕ} (U : Family d) (i : V) := Module.finrank ℝ (U i)
def mass (e : V → ℕ) : ℕ := ∑ i, e i
def weight (θ : V → ℤ) (e : V → ℕ) : ℤ := ∑ i, θ i * (e i : ℤ)
noncomputable def centralCharge (θ : V → ℤ) (e : V → ℕ) : ℂ :=
  -(weight θ e : ℂ) + Complex.I * (mass e : ℂ)
noncomputable def slope (θ : V → ℤ) (e : V → ℕ) : ℝ := (weight θ e : ℝ) / mass e

def GITStable {d : V → ℕ} (A : Rep d) (θ : V → ℤ) : Prop :=
  ∀ U : Family d, subrep A U → 0 < mass (dims U) → mass (dims U) < mass d → weight θ (dims U) < 0

def PhaseStable {d : V → ℕ} (A : Rep d) (θ : V → ℤ) : Prop :=
  ∀ U : Family d, subrep A U → 0 < mass (dims U) → mass (dims U) < mass d →
    slope θ (dims U) < slope θ d

theorem main : ∀ (V : Type) [Fintype V] [Quiver V] [∀ i j : V, Finite (i ⟶ j)] (d : V → ℕ) (A : Rep d) (θ : V → ℤ), 0 < mass d → weight θ d = 0 →
    (GITStable A θ ↔ PhaseStable A θ) := by sorry
end OMA.S_mo_440501
