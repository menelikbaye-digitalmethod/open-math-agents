import Mathlib

/-!
# OEIS A271863: Permutation by successive reversals

Source: https://oeis.org/A271863

Start with the positive integers. At stage n, reverse the block
immediately after position n, using zero-based positions. Its length is the
current entry in the position specified by A004736, whose rows are
1; 2, 1; 3, 2, 1; and so on. Earlier positions remain fixed. The
conjecture says the resulting sequence is a permutation of the positives.
-/

namespace OMA.S_oeis_a271863

noncomputable def reversalIndex (n : ℕ) : ℕ :=
  let row := sInf {r : ℕ | n < r * (r + 1) / 2}
  row * (row + 1) / 2 - (n + 1)

noncomputable def arrangement : ℕ → ℕ → ℕ
  | 0 => fun i => i + 1
  | n + 1 => fun i =>
    let previous := arrangement n
    let length := previous (reversalIndex n)
    if n < i ∧ i ≤ n + length then previous (n + n + length + 1 - i)
    else previous i

noncomputable def a (n : ℕ) : ℕ :=
  arrangement n n

theorem main :
    Function.Injective a ∧ (∀ i, 0 < a i) ∧ ∀ m : ℕ, 0 < m → ∃ i, a i = m := by
  sorry

end OMA.S_oeis_a271863
