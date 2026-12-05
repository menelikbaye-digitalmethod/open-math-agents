import Mathlib

/-!
# Repeated decimal blocks at a forward offset

Source: https://oeis.org/A322467.
The duplicate starts at the `a i`-th digit after the end of term `a i`.
Compare complete infinite sequences for the lexicographic choice.
-/

namespace OMA.S_oeis_a322467

def digits (n : ℕ) : List ℕ := (Nat.digits 10 n).reverse

def startOf (a : ℕ → ℕ) (i : ℕ) : ℕ :=
  (Finset.range i).sum fun j => (digits (a j)).length

def DigitAt (a : ℕ → ℕ) (k d : ℕ) : Prop :=
  ∃ (i : ℕ) (j : Fin (digits (a i)).length),
    startOf a i + j.val = k ∧ (digits (a i)).get j = d

def Allowed (a : ℕ → ℕ) : Prop :=
  Function.Injective a ∧ (∀ i, 0 < a i) ∧
    ∀ i (j : Fin (digits (a i)).length),
      DigitAt a (startOf a (i + 1) + a i - 1 + j.val) ((digits (a i)).get j)

def Earlier (a b : ℕ → ℕ) : Prop :=
  ∃ i, (∀ j < i, a j = b j) ∧ a i < b i

theorem main :
    ∃ a : ℕ → ℕ, Allowed a ∧ (∀ b, Allowed b → a = b ∨ Earlier a b) ∧
      ∀ m : ℕ, 0 < m → ∃ i, a i = m := by
  sorry

end OMA.S_oeis_a322467
