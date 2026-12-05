import Mathlib

/-!
# Lagneau's iterated reversed run lengths

The source starts with a singleton. Each new row appends the lengths of
the maximal constant runs of the old row, from right to left. Thus each
row is a prefix of the next. Since the rows are nonempty, their lengths
increase strictly. A bound or position rule for their infinite limit is
equivalently the same rule at every position of every row.

List indices below start at zero. The source's odd position corresponds to
an even index. The final clause is the source's conjecture for initial 1.
Michel Lagneau, OEIS A306346 (2019).
Source: https://oeis.org/A306346 (OEIS Foundation, CC BY-SA 4.0).
Credit: @RoaringRagnar
-/

namespace OMA.S_oeis_a306346

def runs (w : List ℕ) : List ℕ := (w.splitBy (· == ·)).map List.length

def grow (w : List ℕ) : List ℕ := w ++ (runs w).reverse

def row (seed : ℕ) : ℕ → List ℕ
  | 0 => [seed]
  | n+1 => grow (row seed n)

theorem main :
    (∀ n x, x ∈ row 0 n → x ≤ 7) ∧
    (∀ n i x, (row 0 n)[i]? = some x →
      (0 < i → Odd x) ∧ (x = 3 ∨ x = 5 ∨ x = 7 → Even i)) ∧
    (∀ n x, x ∈ row 1 n → x ≤ 7) := by
  sorry

end OMA.S_oeis_a306346
