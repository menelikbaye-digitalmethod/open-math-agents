import Mathlib

/-!
# Matrix products of entire functions

Source: https://mathoverflow.net/questions/449640

For continuous finite-dimensional matrix functions, essential boundedness is
equivalent to a uniform bound on the entries. Boundedness of the product
with the adjoint forces the determinant of the ordinary product to be constant.
Both factors and their ordinary product can nevertheless be unbounded even
when both factors are invertible at every point.
-/

namespace OMA.S_mo_449640

open Matrix

def entireEntries {n : ℕ} (F : ℂ → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ i j, Differentiable ℂ (fun z => F z i j)

def boundedEntries {n : ℕ} (F : ℂ → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∃ C : ℝ, ∀ z i j, ‖F z i j‖ ≤ C

theorem main :
    (∀ (n : ℕ) (F G : ℂ → Matrix (Fin n) (Fin n) ℂ),
      entireEntries F → entireEntries G →
      boundedEntries (fun z => F z * (G z)ᴴ) →
      ∃ c : ℂ, ∀ z : ℂ, (F z * G z).det = c) ∧
    (∃ F G : ℂ → Matrix (Fin 2) (Fin 2) ℂ,
      entireEntries F ∧ entireEntries G ∧ boundedEntries (fun z => F z * (G z)ᴴ) ∧
      (∀ z, (F z).det ≠ 0 ∧ (G z).det ≠ 0) ∧
      ¬ boundedEntries F ∧ ¬ boundedEntries G ∧ ¬ boundedEntries (fun z => F z * G z)) := by
  sorry

end OMA.S_mo_449640
