import Mathlib

namespace OMA.S_mo_227446

def respectsSupport {n : ℕ} (T : (Fin n → ℝ) → (Fin n → ℝ)) : Prop :=
  ∀ u v, dotProduct (T v) (T u) = 0 ↔ ∑ i, |u i| * |v i| = 0

def onComponents {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    (f : V → W) (g : G.ConnectedComponent → H.ConnectedComponent) : Prop :=
  ∀ v, g (G.connectedComponentMk v) = H.connectedComponentMk (f v)

theorem main :
    (∀ (V W : Type) (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W),
      ((∀ u v, G.Reachable u v → H.Reachable (f u) (f v)) ↔
        ∃ g, onComponents G H f g) ∧
      ((∀ u v, G.Reachable u v ↔ H.Reachable (f u) (f v)) ↔
        ∃ g, onComponents G H f g ∧ Function.Injective g)) ∧
    (∀ n : ℕ, ∃ T : (Fin n → ℝ) → (Fin n → ℝ), Function.Injective T ∧ respectsSupport T) ∧
    (∀ n : ℕ, (∃ T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ), respectsSupport T) ↔ n ≤ 1) := by
  sorry

end OMA.S_mo_227446
