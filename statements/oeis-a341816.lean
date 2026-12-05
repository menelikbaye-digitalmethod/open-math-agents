import Mathlib

/-!
# Coverage of the greedy sequence constrained by its own decimal digits

Source: https://oeis.org/A341816.
The target digit is counted from the start of the entire concatenation.
The source's one-based digit number is represented by a zero-based offset.
Compare complete infinite sequences for the lexicographic choice.
-/

namespace OMA.S_oeis_a341816

def digits (n : ℕ) : List ℕ := (Nat.digits 10 n).reverse

def startOf (a : ℕ → ℕ) (i : ℕ) : ℕ :=
  (Finset.range i).sum fun j => (digits (a j)).length

def DigitAt (a : ℕ → ℕ) (k d : ℕ) : Prop :=
  ∃ (i : ℕ) (j : Fin (digits (a i)).length),
    startOf a i + j.val = k ∧ (digits (a i)).get j = d

def Allowed (a : ℕ → ℕ) : Prop :=
  Function.Injective a ∧ (∀ i, 0 < a i) ∧
    ∀ i, ∃ d ∈ digits (a (i + 1)), DigitAt a (a i - 1) d

def Earlier (a b : ℕ → ℕ) : Prop :=
  ∃ i, (∀ j < i, a j = b j) ∧ a i < b i

theorem main :
    ∃ a : ℕ → ℕ, Allowed a ∧ (∀ b, Allowed b → a = b ∨ Earlier a b) ∧
      ∀ m : ℕ, 0 < m → ∃ i, a i = m := by
  sorry

end OMA.S_oeis_a341816
