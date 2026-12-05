import Mathlib

/-!
# The minimum weight in the decimal digram puzzle

The digits of zero are written as a single zero. The trace counts adjacent pairs across
term boundaries as well as inside individual decimal expansions. The displayed list is the
47-term construction of Geoff Bailey, Richard Tucker, Alex and Eric Angelini (OEIS A102167).
-/
namespace OMA.S_oeis_a102167

def digits (n : ℕ) : List ℕ := if n = 0 then [0] else (Nat.digits 10 n).reverse

def trace : ℕ → List ℕ → List ℕ
  | _, [] => []
  | prev, d :: ds => if prev < 10 then (10*prev+d) :: trace d ds else trace d ds

def Valid (xs : List ℕ) : Prop :=
  xs.Pairwise (· < ·) ∧ (trace 10 (xs.flatMap digits)).Perm (List.range 100)

def witness : List ℕ :=
  [7,19,20,23,24,25,26,27,28,29,30,34,35,36,37,38,39,40,45,46,47,48,49,50,
   56,57,58,59,60,67,68,69,70,78,79,80,88,90,99,100,118,122,133,144,155,166,177]

theorem main : Valid witness ∧ witness.sum = 2995 ∧ ∀ xs, Valid xs → 2995 ≤ xs.sum := by
  sorry

end OMA.S_oeis_a102167
