import Mathlib

/-!
# Basis vectors using anti-commuting operators?

Source: https://mathoverflow.net/questions/468328
Credit: @marcusbuffett
-/

namespace OMA.S_mo_468328

open scoped BigOperators

open Module

def create {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] :
    {n : ℕ} → (Fin n → End 𝕜 V) → (Fin n → Bool) → V → V
  | 0, _, _, v => v
  | n + 1, B, s, v =>
    let w := create (fun i : Fin n => B i.succ) (fun i : Fin n => s i.succ) v
    if s 0 then B 0 w else w

/-- A choice of vacuum vectors, each annihilated by every annihilation
operator, generates the basis by applying the creators in index order. -/
theorem main : ∀ (𝕜 V : Type*) [RCLike 𝕜] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (n : ℕ) (A : Fin n → End 𝕜 V),
    (∀ i j, A i * A j + A j * A i = 0) →
    (∀ i j, (A i).adjoint * (A j).adjoint + (A j).adjoint * (A i).adjoint = 0) →
    (∀ i j, A i * (A j).adjoint + (A j).adjoint * A i = if i = j then 1 else 0) →
    ∃ (m : ℕ) (vacuum : Fin m → V) (b : Basis (Fin m × (Fin n → Bool)) 𝕜 V),
      (∀ i j, A i (vacuum j) = 0) ∧
      ∀ j s, b (j, s) = create (fun i => (A i).adjoint) s (vacuum j) := by
  sorry

end OMA.S_mo_468328
