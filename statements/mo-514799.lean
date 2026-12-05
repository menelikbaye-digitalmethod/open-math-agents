import Mathlib

/-! Source: https://mathoverflow.net/questions/514799 -/

namespace OMA.S_mo_514799

open Finset

def choices : ℕ → ℕ → Finset ℕ
  | 0, budget => {budget}
  | _ + 1, budget => range (budget + 1)

def choices_nonempty (k budget : ℕ) : (choices k budget).Nonempty := by
  cases k <;> simp [choices]

def payoff (a b : List ℕ) : ℤ :=
  (b.map fun y => ((a.map fun x => if x < y then (1 : ℤ) else if y < x then -1 else 0).sum)).sum

/-- The rest of the game consists of k rounds, with Alice to move first in each
round. The payoff is measured in units of one ordered pair of die faces. -/
def lower (z : ℤ) : ℕ → List ℕ → List ℕ → ℕ → ℕ → Prop
  | 0, a, b, _, _ => z ≤ payoff a b
  | k + 1, a, b, p, q => ∀ i ∈ choices k p, ∃ j ∈ choices k q,
      lower z k (i :: a) (j :: b) (p - i) (q - j)

def upper (z : ℤ) : ℕ → List ℕ → List ℕ → ℕ → ℕ → Prop
  | 0, a, b, _, _ => payoff a b ≤ z
  | k + 1, a, b, p, q => ∃ i ∈ choices k p, ∀ j ∈ choices k q,
      upper z k (i :: a) (j :: b) (p - i) (q - j)

/-- An integer recurrence gives the exact numerator V(n,m) * n². -/
def numerator : ℕ → List ℕ → List ℕ → ℕ → ℕ → ℤ
  | 0, a, b, _, _ => payoff a b
  | k + 1, a, b, p, q =>
      (choices k p).inf' (choices_nonempty k p) fun i =>
        (choices k q).sup' (choices_nonempty k q) fun j =>
          numerator k (i :: a) (j :: b) (p - i) (q - j)

theorem main : (∀ n m : ℕ, 2 ≤ n → 2 ≤ m →
    lower (numerator n [] [] m m) n [] [] m m ∧
    upper (numerator n [] [] m m) n [] [] m m) ∧
    numerator 4 [] [] 9 9 = 1 := by sorry

end OMA.S_mo_514799
