import Mathlib

namespace OMA.S_mo_212760

abbrev Cube (n : ℕ) := Finset (Fin n)

def degreeAtMost {n : ℕ} (f : Cube n → ZMod 2) (d : ℕ) : Prop :=
  ∃ a : Cube n → ZMod 2, (∀ I, d < I.card → a I = 0) ∧
    ∀ x, f x = ∑ I ∈ x.powerset, a I

def fiberParity {n m : ℕ} (p : Cube n → Cube m) (I : Cube n) (y : Cube m) : ZMod 2 :=
  ((I.powerset.filter fun x => p x = y).card : ZMod 2)

theorem main : ∀ (n m d : ℕ) (p : Cube n → Cube m) (s : Cube m → ZMod 2),
    degreeAtMost (s ∘ p) d ↔
      ∀ I : Cube n, d < I.card → ∑ y : Cube m, fiberParity p I y * s y = 0 := by
  sorry

end OMA.S_mo_212760
