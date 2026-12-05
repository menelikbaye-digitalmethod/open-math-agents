import Mathlib
/-! # Exact capture of Stoch by a one-colour dagger calculus
https://mathoverflow.net/questions/349309

Even disregarding the particular spider interpretation, no dagger calculus can have full, faithful and essentially surjective semantics in finite stochastic matrices. We use finite cardinalities as objects, and express essential surjectivity on this skeleton as surjectivity on cardinalities. -/
namespace OMA.S_mo_349309

def Stoch (a b : ℕ) := {M : Matrix (Fin b) (Fin a) ℝ // (∀ i j, 0 ≤ M i j) ∧ ∀ j, ∑ i, M i j = 1}

theorem main : ∀ (C : Type) (H : C → C → Type) (dag : ∀ {X Y}, H X Y → H Y X),
    (∀ {X Y} (f : H X Y), dag (dag f) = f) →
    ¬ ∃ (obj : C → ℕ), Function.Surjective obj ∧
      Nonempty (∀ X Y, H X Y ≃ Stoch (obj X) (obj Y)) := by sorry
end OMA.S_mo_349309
