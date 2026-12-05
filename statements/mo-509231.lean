import Mathlib
/-! # Definability of the AP-rich ideal in βℕ
https://mathoverflow.net/questions/509231
-/
namespace OMA.S_mo_509231

def APRich (A : Set ℕ) : Prop := ∀ k : ℕ, ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin k, a + i.val * d ∈ A

def tuples (k : ℕ) : Set (Fin k → Ultrafilter ℕ) := {v | ∃ a d : ℕ, 0 < d ∧ ∀ i, v i = pure (a + i.val * d)}

theorem main : {p : Ultrafilter ℕ | ∀ A ∈ p, APRich A} =
    ⋂ k : ℕ, {p : Ultrafilter ℕ | (fun _ : Fin k => p) ∈ closure (tuples k)} := by sorry
end OMA.S_mo_509231
