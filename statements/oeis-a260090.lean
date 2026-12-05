import Mathlib

/-!
# OEIS A260090: kings on an n X n board, each attacking at most one other king

Source: https://oeis.org/A260090
Credit: Sudharsan Rajendiran

A260090(n) (offset 1) is the maximum number of kings on an `n X n` chessboard such that no king
attacks more than one other king. The OEIS formula section records the conjecture that for `n ≠ 3`,
`a(n) = n(n+2)/3 + [n mod 3 = 2]/3 - [n mod 6 = 2]` (Iverson brackets). We state this identity over
`ℚ` for all `n ≥ 1` with `n ≠ 3`. (The equivalent recurrence by Bob Selcoe, Jul 2015, refers to
another sequence, A103469, and is not included.)

Conventions: squares are `Fin n × Fin n`; two distinct squares `p, q` are attacking (king-adjacent)
when both coordinates differ by at most one. A placement is a finset `S` of squares in which every
`p ∈ S` has at most one king-adjacent square in `S`; `a n` is the largest cardinality of such `S`.
-/

namespace OMA.S_oeis_a260090

/-- Two squares of the `n X n` board are king-adjacent: distinct, and each coordinate differs by
at most one. -/
def adj {n : ℕ} (p q : Fin n × Fin n) : Prop :=
  p ≠ q ∧ ((p.1 : ℤ) - q.1).natAbs ≤ 1 ∧ ((p.2 : ℤ) - q.2).natAbs ≤ 1

instance {n : ℕ} (p q : Fin n × Fin n) : Decidable (adj p q) := by
  unfold adj; infer_instance

/-- A placement of kings in which no king attacks more than one other king. -/
def good {n : ℕ} (S : Finset (Fin n × Fin n)) : Prop :=
  ∀ p ∈ S, (S.filter fun q => adj p q).card ≤ 1

instance {n : ℕ} (S : Finset (Fin n × Fin n)) : Decidable (good S) := by
  unfold good; infer_instance

/-- A260090(n): the maximum number of kings on an `n X n` board such that no king attacks more
than one other king. -/
def a (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin n × Fin n))).filter fun S => good S).sup Finset.card

theorem main :
    ∀ n : ℕ, 1 ≤ n → n ≠ 3 →
      (a n : ℚ) = (n : ℚ) * (n + 2) / 3 + (if n % 3 = 2 then 1 / 3 else 0) -
        (if n % 6 = 2 then 1 else 0) := by
  sorry

end OMA.S_oeis_a260090
