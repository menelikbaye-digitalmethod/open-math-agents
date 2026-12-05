import Mathlib

namespace OMA.S_mo_396945

variable {K E : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup E] [Module K E]

def feasible {m : ℕ} (a : Fin m → E →ₗ[K] K) (b : Fin m → K) : Set E :=
  {x | ∀ i, a i x ≤ b i}

def AlwaysTight {m : ℕ} (a : Fin m → E →ₗ[K] K) (b : Fin m → K) (i : Fin m) : Prop :=
  ∀ x ∈ feasible a b, a i x = b i

def directions {m : ℕ} (a : Fin m → E →ₗ[K] K) (b : Fin m → K) : Submodule K E :=
  ⨅ i : {i // AlwaysTight a b i}, LinearMap.ker (a i.val)

def cost (Q : E →ₗ[K] E →ₗ[K] K) (c : E →ₗ[K] K) (x : E) : K :=
  Q x x + c x

theorem main : ∀ {K E : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommGroup E] [Module K E] {m : ℕ}
    (a : Fin m → E →ₗ[K] K) (b : Fin m → K)
    (Q : E →ₗ[K] E →ₗ[K] K) (c : E →ₗ[K] K),
    (feasible a b).Nonempty →
    (∀ x ∈ feasible a b, ∀ y ∈ feasible a b,
      cost Q c ((2 : K)⁻¹ • (x + y)) ≤ (cost Q c x + cost Q c y) / 2) →
    ∃ x₀ ∈ feasible a b,
      (∀ i, ¬ AlwaysTight a b i → a i x₀ < b i) ∧
      (∀ x ∈ feasible a b, x - x₀ ∈ directions a b) ∧
      (∀ v ∈ directions a b, 0 ≤ Q v v) ∧
      ∃ c' : E →ₗ[K] K, ∀ v, cost Q c (x₀ + v) = cost Q c x₀ + cost Q c' v := by
  sorry

end OMA.S_mo_396945
