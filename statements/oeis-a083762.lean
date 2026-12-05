import Mathlib

/-!
# A083762: Rearrangement of natural numbers such that concatenation of terms beginning with the first one with a 1 as the least significant digit is prime.

Source: https://oeis.org/A083762
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Drafted in an earlier generic agent run; audited against the source statement before submission.

Conjecture: every natural number belongs to this sequence.
-/

namespace OMA.S_oeis_a083762

def concat10 (x y : ℕ) : ℕ :=
  x * 10 ^ (Nat.digits 10 y).length + y

def concatList (L : List ℕ) : ℕ :=
  L.foldl concat10 0

noncomputable def seqRev : ℕ → List ℕ
  | 0 => [sInf {m : ℕ | 0 < m ∧ Nat.Prime (10 * m + 1)}]
  | n + 1 =>
    let prev := seqRev n
    let pref := concatList prev.reverse
    let next := sInf {m : ℕ | 0 < m ∧ m ∉ prev ∧ Nat.Prime (10 * concat10 pref m + 1)}
    next :: prev

noncomputable def a (n : ℕ) : ℕ :=
  (seqRev n).headD 0

theorem main :
    ∀ m : ℕ, 0 < m → ∃ n : ℕ, a n = m := by
  sorry

end OMA.S_oeis_a083762
