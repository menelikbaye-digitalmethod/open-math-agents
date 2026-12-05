import Mathlib

namespace OMA.S_mo_417498

open Matrix
open scoped Matrix

def firstRow {𝕂 : Type*} {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) 𝕂) :
    Matrix Unit (Fin (n+1)) 𝕂 := fun _ j => A 0 j

theorem main : ∀ {𝕂 : Type} [RCLike 𝕂] (n : ℕ)
    (A U V : Matrix (Fin (n+1)) (Fin (n+1)) 𝕂) (s : Fin (n+1) → ℝ),
    (∀ i, 0 ≤ s i) → Uᴴ * U = 1 → Vᴴ * V = 1 → V * Vᴴ = 1 →
    let D := diagonal (fun i => (s i : 𝕂))
    A = U * D * Vᴴ →
    let B := fromRows A (firstRow A)
    let R := firstRow U * D
    let Q := fromRows (U * D) R
    let G := Dᴴ * D + Rᴴ * R
    (∀ (σ : ℝ) (x : Fin (n+1) → 𝕂),
      (Bᴴ * B) *ᵥ (V *ᵥ x) = ((σ ^ 2 : ℝ) : 𝕂) • (V *ᵥ x) ↔
        G *ᵥ x = ((σ ^ 2 : ℝ) : 𝕂) • x) ∧
    (∀ (σ : ℝ) (x : Fin (n+1) → 𝕂) (y : Fin (n+1) ⊕ Unit → 𝕂),
      (B *ᵥ (V *ᵥ x) = (σ : 𝕂) • y ∧ Bᴴ *ᵥ y = (σ : 𝕂) • (V *ᵥ x)) ↔
      (Q *ᵥ x = (σ : 𝕂) • y ∧ Qᴴ *ᵥ y = (σ : 𝕂) • x)) := by
  sorry

end OMA.S_mo_417498
