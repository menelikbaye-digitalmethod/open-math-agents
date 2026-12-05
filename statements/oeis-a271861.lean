import Mathlib

/-!
# OEIS A271861: Permutation defined by successive reversals

Source: https://oeis.org/A271861
Addresses: https://oeis.org/A002260

Start with the list of positive integers. At step n, reverse the block
immediately following position n whose length is the current value at
position A002260(n). The prefix through position n is already fixed.
-/

namespace OMA.S_oeis_a271861

def address (n : ℕ) : ℕ :=
  let completed := (Nat.sqrt (8 * n - 7) - 1) / 2
  n - completed * (completed + 1) / 2

def state : ℕ → ℕ → ℕ
  | 0 => id
  | n + 1 =>
    let previous := state n
    let start := n + 2
    let width := previous (address (n + 1))
    fun i =>
      if start ≤ i ∧ i < start + width then
        previous (2 * start + width - 1 - i)
      else previous i

def term (i : ℕ) : ℕ :=
  state i (i + 1)

theorem main :
    Function.Injective term ∧ Set.range term = {k : ℕ | 0 < k} := by
  sorry

end OMA.S_oeis_a271861

