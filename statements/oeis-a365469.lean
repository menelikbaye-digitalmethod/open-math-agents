import Mathlib

/-!
# OEIS A365469: n X n arrays with corner 0, opposite corner n - 6, within 5 of king-move distance

Source: https://oeis.org/A365469
Credit: @max-otc

Conjecture: a(n) ~ (2^4 / (3^23 * Pi^2)) * 1024^n / n^10.
Offset 1. Arrays are indexed by Fin n x Fin n (rows, columns from 0). Entries are taken in Fin (n+5);
this loses nothing, since the within-5 condition forces every entry to be at most n+4.
The king-move distance from the upper left to (i, j) is max i j.
-/

namespace OMA.S_oeis_a365469

/-- Arrays counted by A365469: upper left entry 0, lower right entry n - 6, every entry
within 5 of max i j, and each step right, down or diagonally southeast raises the entry by 0 or 1. -/
def good (n : ℕ) (f : Fin n → Fin n → Fin (n + 5)) : Prop :=
  (∀ i j : Fin n, i.val = 0 → j.val = 0 → (f i j : ℤ) = 0) ∧
  (∀ i j : Fin n, i.val + 1 = n → j.val + 1 = n → (f i j : ℤ) = (n : ℤ) - 6) ∧
  (∀ i j : Fin n, |(f i j : ℤ) - (max i.val j.val : ℕ)| ≤ 5) ∧
  (∀ i j i' j' : Fin n,
    ((i'.val = i.val + 1 ∧ j'.val = j.val) ∨ (i'.val = i.val ∧ j'.val = j.val + 1) ∨
      (i'.val = i.val + 1 ∧ j'.val = j.val + 1)) →
    ((f i' j' : ℤ) = f i j ∨ (f i' j' : ℤ) = f i j + 1))

instance (n : ℕ) (f : Fin n → Fin n → Fin (n + 5)) : Decidable (good n f) := by
  unfold good; infer_instance

/-- A365469: number of such n X n arrays. -/
def a (n : ℕ) : ℕ :=
  Fintype.card {f : Fin n → Fin n → Fin (n + 5) // good n f}

theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => (2 ^ 4 / (3 ^ 23 * Real.pi ^ 2)) * (1024 : ℝ) ^ n / (n : ℝ) ^ 10) := by
  sorry

end OMA.S_oeis_a365469
