import Mathlib

/-!
# OEIS A357990: The first column and the number of permutations with given excedances

Sources: https://oeis.org/A357990 and https://oeis.org/A329369

A357990 gives a recurrence for a table T. Its conjecture identifies T(n, 1)
with A329369(n), the number of permutations with the excedance set encoded
by the binary digits of n. Use the shortest binary representation for
positive n, and the empty set of excedances on one point for n = 0.
-/

namespace OMA.S_oeis_a357990

/-- A053645 deletes the leading 1 in the binary expansion of a positive integer. -/
def tail (n : ℕ) : ℕ := n - 2 ^ n.log2

/-- A290255 counts the zeros immediately after the leading 1. -/
def leadingZeros (n : ℕ) : ℕ :=
  if tail n = 0 then n.log2 else n.log2 - ((tail n).log2 + 1)

def table (n k : ℕ) : ℤ :=
  if _hn : 0 < n then
    table (tail n) (k + 1) * (k + 1 : ℤ) ^ (leadingZeros n + 1) -
      table (tail n) k * (k : ℤ) ^ (leadingZeros n + 1)
  else 1
termination_by n
decreasing_by all_goals exact Nat.sub_lt _hn (pow_pos (by decide) _)

noncomputable def excedanceCount (n : ℕ) : ℕ :=
  let m := if n = 0 then 1 else n.log2 + 2
  Nat.card {π : Equiv.Perm (Fin m) |
    ∀ i, i < π i ↔ i.val + 1 < m ∧ n.testBit (m - (i.val + 2)) = true}

theorem main : ∀ n : ℕ, table n 1 = (excedanceCount n : ℤ) := by
  sorry

end OMA.S_oeis_a357990
