import Mathlib

/-! Source: https://mathoverflow.net/questions/210237 -/

namespace OMA.S_mo_210237

open Function

universe u

def stepPair {α : Type u} (step : ℕ → α → α) (p : ℕ × α) : ℕ × α :=
  (p.1 + 1, step p.1 p.2)

/-- Iteration and recursion with an explicit predecessor can coexist as elimination rules for the natural numbers, with the expected computation equations and definability in both directions. -/
theorem main : (∀ (α : Type u) (z : α) (step : ℕ → α → α),
      (stepPair step)^[0] (0, z) = (0, z) ∧
      (∀ n : ℕ, ((stepPair step)^[n] (0, z)).1 = n) ∧
      (∀ n : ℕ, ((stepPair step)^[n + 1] (0, z)).2 =
        step n (((stepPair step)^[n] (0, z)).2)) ∧
      (∀ n : ℕ, ((stepPair step)^[n] (0, z)).2 = Nat.rec z step n)) ∧
    (∀ (α : Type u) (z : α) (step : α → α),
      ∀ n : ℕ, Nat.rec z (fun _ => step) n = step^[n] z) := by sorry

end OMA.S_mo_210237
