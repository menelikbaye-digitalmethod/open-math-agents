import Mathlib
/-! # Multiplicities from the exact BGG resolution in type A₂
https://mathoverflow.net/questions/368947

Work at weight (0,-1,1) - m α₁ - n α₂ (α₂ here denotes the second SIMPLE root).
Use the weight components of the strong BGG resolution; taking a component preserves exactness of a graded complex. A,B are the two length-two Vermas in the order of the question; T is the indicated target, S the other length-one Verma, Z the longest-element Verma. The dimensions supplied by `part` are the Verma character formula: the exponent of the nonsimple negative root ranges from 0 to min of the residual simple-root degrees. The shifts are the differences of the actual highest weights from (0,-1,1). The map from S to the length-zero Verma H is a Verma embedding. The theorem uses these standard BGG and character data rather than matrices for the singular vectors. -/
namespace OMA.S_mo_368947
def part (m n s t : ℕ) : ℕ := if s ≤ m ∧ t ≤ n then min (m-s) (n-t) + 1 else 0
open LinearMap Module
theorem main : ∀ (m n : ℕ) (Z A B T S H : Type*) [AddCommGroup Z] [Module ℂ Z] [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B] [AddCommGroup T] [Module ℂ T] [AddCommGroup S] [Module ℂ S] [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ A] [FiniteDimensional ℂ B] [FiniteDimensional ℂ T]
    (d₃ : Z →ₗ[ℂ] A × B) (d₂ : A × B →ₗ[ℂ] T × S) (d₁ : T × S →ₗ[ℂ] H),
    Function.Injective d₃ → range d₃ = ker d₂ → d₁.comp d₂ = 0 → Function.Injective (fun y : S => d₁ (0,y)) →
    finrank ℂ Z = part m n 2 1 → finrank ℂ A = part m n 2 0 → finrank ℂ B = part m n 1 1 → finrank ℂ T = part m n 0 0 →
    let f := (fst ℂ T S).comp d₂
    let r := part m n 2 0 + part m n 1 1 - part m n 2 1
    finrank ℂ (ker f) = part m n 2 1 ∧ finrank ℂ (range f) = r ∧ finrank ℂ (T ⧸ range f) = part m n 0 0 - r := by sorry
end OMA.S_mo_368947
