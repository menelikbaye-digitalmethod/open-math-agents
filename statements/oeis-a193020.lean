import Mathlib

/-!
# OEIS A193020. Distinct self-shuffles of the binary representation of a number

Source: https://oeis.org/A193020 (OEIS Foundation, CC BY-SA 4.0).
Credit: @darylmartis

John W. Layman conjectures nine formulas for exponents above an unspecified
lower bound in each case. Since there are finitely many formulas, we may use
one common bound by taking the maximum of the nine bounds.
-/

namespace OMA.S_oeis_a193020

/-- Standard binary digits, starting with the most significant digit. -/
def binaryWord (n : ℕ) : List ℕ :=
  if n = 0 then [0] else (Nat.digits 2 n).reverse

/-- All distinct interleavings of two words that preserve the order in each.
The union counts an output word once even when both branches produce it. -/
def shuffles : List ℕ → List ℕ → Finset (List ℕ)
  | [], ys => {ys}
  | x :: xs, [] => {x :: xs}
  | x :: xs, y :: ys =>
    (shuffles xs (y :: ys)).image (List.cons x) ∪
    (shuffles (x :: xs) ys).image (List.cons y)
termination_by xs ys => xs.length + ys.length

/-- The number of distinct self-shuffles of the binary word for n. -/
def a (n : ℕ) : ℕ := (shuffles (binaryWord n) (binaryWord n)).card

theorem main : ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    a (2 ^ k - 5) = 3 * k - 6 ∧
    a (2 ^ k - 4) = k * (k - 1) / 2 ∧
    a (2 ^ k - 3) = 2 * k - 2 ∧
    a (2 ^ k - 2) = k ∧
    a (2 ^ k - 1) = 1 ∧
    a (2 ^ k) = k + 1 ∧
    a (2 ^ k + 1) = k ^ 2 ∧
    a (2 ^ k + 2) = 2 * (k - 1) ^ 2 ∧
    a (2 ^ k + 3) = k * (k - 1) ^ 2 / 2 := by
  sorry

end OMA.S_oeis_a193020
