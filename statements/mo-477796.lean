import Mathlib

open scoped BigOperators Matrix

namespace OMA.S_mo_477796

abbrev SpinMatrix := Matrix (Fin 8) (Fin 8) ℂ

abbrev EvenSets := {s : Finset (Fin 7) // Even s.card}

def word (c : Fin 7 → SpinMatrix) : List (Fin 7) → SpinMatrix
  | [] => 1
  | i :: l => c i * word c l

def phase (k : ℕ) : ℂ := if k = 2 ∨ k = 6 then Complex.I else 1

def spinWord (c : Fin 7 → SpinMatrix) (s : EvenSets) : SpinMatrix :=
  phase s.val.card • word c (s.val.sort (· ≤ ·))

noncomputable def spinCoord (c : Fin 7 → SpinMatrix) (A : SpinMatrix) (s : EvenSets) : ℂ :=
  Matrix.trace ((spinWord c s)ᴴ * A) / 8

def emptySet : EvenSets := ⟨∅, by simp⟩

/- Trace projections onto the even Clifford monomials in the complex spin representation
in dimension seven, with the Hermitian phases in degrees two and six. -/
theorem main : ∀ (c : Fin 7 → SpinMatrix),
    (∀ i, c i * c i = -1) →
    (∀ i, (c i)ᴴ = -(c i)) →
    (∀ i j, i ≠ j → c i * c j = -(c j * c i)) →
    (∀ s : EvenSets, (spinWord c s)ᴴ = spinWord c s) ∧
    (∀ s t : EvenSets,
      Matrix.trace ((spinWord c s)ᴴ * spinWord c t) = if s = t then 8 else 0) ∧
    (∀ A : SpinMatrix, A = ∑ s : EvenSets, spinCoord c A s • spinWord c s) ∧
    (∀ (A : SpinMatrix) (a : EvenSets → ℂ),
      A = (∑ s : EvenSets, a s • spinWord c s) ↔ a = spinCoord c A) ∧
    (∀ A : SpinMatrix, Aᴴ = A → ∀ s : EvenSets, (spinCoord c A s).im = 0) ∧
    (∀ A : SpinMatrix, spinCoord c A emptySet = Matrix.trace A / 8) := by
  sorry

end OMA.S_mo_477796
