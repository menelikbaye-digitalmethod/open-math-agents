import Mathlib

/-!
# OEIS A323288: the largest number reachable in one Choix de Bruxelles step

A323288(n) is the largest number that can be obtained from `n` by one Choix de Bruxelles
(version 2, A323460) operation: take a substring of the decimal expansion of `n` that does not
begin with 0 (or the empty substring, which leaves `n` unchanged), and replace it by the decimal
expansion of twice its value, or of half its value when that value is even.

Conjecture (Charlie Neder, Jan 19 2019): if `n` contains no digit `≥ 5`, then `a(n) = 2n`;
otherwise `a(n)` is obtained from `n` by doubling the substring that runs from the last digit
`≥ 5` to the last digit of `n`.

Formalization: digit lists are least significant digit first, as returned by `Nat.digits 10`.
Writing `Nat.digits 10 n = L ++ M ++ H`, the block `M` is the chosen substring, `L` holds the
digits to its right and `H` the digits to its left; `M` does not begin with 0 means its last entry
(its most significant digit) is not 0. In the second part, `Nat.digits 10 n = L ++ d :: H` with
all digits of `L` below 5 and `d ≥ 5` says that `d` is the last digit `≥ 5` of `n` (reading left
to right), so the substring from `d` to the end is `L ++ [d]`.
-/

namespace OMA.S_oeis_a323288

/-- The numbers reachable from `n` in one Choix de Bruxelles (version 2) step. -/
def step (n : ℕ) : Set ℕ :=
  {m | m = n ∨ ∃ L M H : List ℕ, Nat.digits 10 n = L ++ M ++ H ∧ M ≠ [] ∧
      M.getLast? ≠ some 0 ∧ ∃ t : ℕ,
        (t = 2 * Nat.ofDigits 10 M ∨ (Even (Nat.ofDigits 10 M) ∧ t = Nat.ofDigits 10 M / 2)) ∧
        m = Nat.ofDigits 10 (L ++ Nat.digits 10 t ++ H)}

/-- A323288(n): the largest number reachable from `n` in one step. -/
noncomputable def a (n : ℕ) : ℕ := sSup (step n)

theorem main : ∀ n : ℕ, 0 < n →
    ((∀ d ∈ Nat.digits 10 n, d < 5) → a n = 2 * n) ∧
    (∀ (L H : List ℕ) (d : ℕ), Nat.digits 10 n = L ++ d :: H → (∀ x ∈ L, x < 5) → 5 ≤ d →
      a n = Nat.ofDigits 10 (Nat.digits 10 (2 * Nat.ofDigits 10 (L ++ [d])) ++ H)) := by
  sorry

end OMA.S_oeis_a323288
