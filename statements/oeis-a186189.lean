import Mathlib

/-!
# Iterating the count of twos in the Kolakoski sequence

Sources: https://oeis.org/A186189 and https://oeis.org/A074286.

The word is generated from [1, 2, 2] by reading successive entries as
run lengths and appending alternating runs of 1 and 2, as in the
Formal Conjectures construction for A000002. The PARI code for A186189
counts the first positive iterate at most one, which agrees with the
first hit of one for n at least two and gives the published value at one.
-/

namespace OMA.S_oeis_a186189

def kolakoskiPrefix : ℕ → List ℕ
  | 0 => [1, 2, 2]
  | n + 1 =>
    let word := kolakoskiPrefix n
    let runLength := word.getD (n + 2) 1
    let symbol := if n % 2 = 0 then 1 else 2
    word ++ List.replicate runLength symbol

def countTwos (n : ℕ) : ℕ :=
  ((kolakoskiPrefix n).take n).count 2

theorem main :
    ∀ n : ℕ, 0 < n →
      ∃ k : ℕ, IsLeast {j : ℕ | 0 < j ∧ (countTwos^[j]) n ≤ 1} k ∧
        (k = Nat.log 2 n ∨ k = Nat.log 2 n + 1) := by
  sorry

end OMA.S_oeis_a186189
