import Mathlib

open scoped BigOperators

namespace OMA.S_mo_228811

def numCycles {α : Type} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) : ℕ :=
  σ.cycleType.card

def generalizedCycleIndex {α R : Type} [Fintype α] [DecidableEq α] [CommSemiring R]
    {M : Type} [Fintype M]
    (πs : M → Equiv.Perm α) (X : M → R) : R :=
  ∑ π : Equiv.Perm α, ∏ i : M, X i ^ numCycles (π * πs i)

def cycleIndexEval {α R : Type} [Fintype α] [DecidableEq α] [CommSemiring R]
    (a : ℕ → R) : R :=
  ∑ σ : Equiv.Perm α, (σ.cycleType.map a).prod

def factorMap {α : Type} [Fintype α] [DecidableEq α]
    (π1 π2 : Equiv.Perm α) (c1 c2 : ℕ) :
    {π : Equiv.Perm α // numCycles (π * π1) = c1 ∧ numCycles (π * π2) = c2} →
    {ρ : Equiv.Perm α × Equiv.Perm α //
      numCycles ρ.1 = c1 ∧ numCycles ρ.2 = c2 ∧ ρ.1⁻¹ * ρ.2 = π1⁻¹ * π2} :=
  fun π => ⟨(π.1 * π1, π.1 * π2), π.2.1, π.2.2, by group⟩

theorem main :
    ∀ {α R : Type} [Fintype α] [DecidableEq α] [CommSemiring R]
    (π1 : Equiv.Perm α) (X : R),
    (generalizedCycleIndex (α := α) (R := R) (M := Fin 1)
      (fun _ : Fin 1 => π1) (fun _ => X)
      = cycleIndexEval (α := α) (R := R) (fun _ : ℕ => X)) ∧
    (∀ (π2 : Equiv.Perm α) (c1 c2 : ℕ),
      Function.Bijective (factorMap (α := α) π1 π2 c1 c2)) := by sorry

end OMA.S_mo_228811
