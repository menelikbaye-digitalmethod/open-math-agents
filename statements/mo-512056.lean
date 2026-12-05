import Mathlib

namespace OMA.S_mo_512056

def minor (K I : Type*) [Field K] (a b : I →₀ ℕ) : Prop :=
  ∃ c : I →₀ ℕ,
    (∃ q : ∀ i, (Fin (c i) → K) →ₗ[K] (Fin (a i) → K),
      ∀ i, Function.Surjective (q i)) ∧
    (∃ e : ∀ i, (Fin (c i) → K) →ₗ[K] (Fin (b i) → K),
      ∀ i, Function.Injective (e i))

theorem main : ∀ (K I : Type) [Field K],
    (∀ a b : I →₀ ℕ, minor K I a b ↔ ∀ i, a i ≤ b i) ∧
    (WellQuasiOrdered (minor K I) ↔ Finite I) := by
  sorry

end OMA.S_mo_512056
