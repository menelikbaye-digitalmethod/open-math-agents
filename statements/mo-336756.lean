import Mathlib

/-!
# Maximal coefficients of the Poincare polynomial of the Weyl group D_n (first terms)

The Poincare polynomial (growth series) of the Weyl group D_n is the product of
(1 + q + ... + q^(d-1)) over the degrees d = 2, 4, ..., 2(n-1) and d = n. Let M(n) be its largest
coefficient. The question lists M(n) = 1, 2, 6, 30, 212, 1924, 21280, ... (OEIS A162206) and asks
why M(n+1)/M(n) is about 2n - 1; the asymptotics are NOT formalized. This file formalizes only the
listed first values M(1), ..., M(6), computing the coefficient lists of the product above
explicitly (coefficient list of index i = coefficient of q^i).

Source: https://mathoverflow.net/questions/336756
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_336756

/-- Sum of two coefficient lists (lists indexed by the exponent of `q`). -/
def addL : List ℕ → List ℕ → List ℕ
  | [], b => b
  | a, [] => a
  | x :: xs, y :: ys => (x + y) :: addL xs ys

/-- Product of two coefficient lists. -/
def mulL : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | x :: xs, b => addL (b.map (x * ·)) (0 :: mulL xs b)

/-- Coefficients of the Poincare polynomial of the Weyl group `D_n`:
the product of `1 + q + ... + q^(d-1)` over `d ∈ {2, 4, ..., 2(n-1)} ∪ {n}`. -/
def poincare (n : ℕ) : List ℕ :=
  ((List.range (n - 1)).map (fun i => List.replicate (2 * (i + 1)) 1)).foldl mulL
    (List.replicate n 1)

/-- Largest coefficient of the Poincare polynomial of `D_n`. -/
def M (n : ℕ) : ℕ := (poincare n).foldl max 0

theorem main : M 1 = 1 ∧ M 2 = 2 ∧ M 3 = 6 ∧ M 4 = 30 ∧ M 5 = 212 ∧ M 6 = 1924 := by sorry

end OMA.S_mo_336756
