import Mathlib

/-!
# A158704: lights-out style conjecture on binary vectors of length 4n+3

Source: https://oeis.org/A158704
Credit: @LordMike

A158704 lists the nonnegative integers with an even number of even powers of 2 in their base-2
representation. Comment (Mikhail Kurkov, Jun 01 2021): "Conjecture: take any binary vector of length
4n+3 with n >= 0. We can activate any bits. When a bit is activated, neighboring bits change their
values 0 -> 1, 1 -> 0. Our goal is to turn the original binary vector into a vector of only ones by
activating the bits. If the value of the binary vector belongs to this sequence, this is possible for
a maximum of 4n+3 activations."

Reading used here: the vector is the binary expansion of `v < 2^(4n+3)` (bit `j` is `v.testBit j`);
activating bit `i` flips bits `i - 1` and `i + 1` (those inside the vector) and not bit `i` itself
(with the other reading the conjecture fails already for length 11). Activating a bit twice cancels,
so a plan with at most `4n+3` activations is the same as a set `S` of positions: the bit `j` ends as
`1` iff its number of activated neighbours has the parity opposite to `v.testBit j`.
-/

namespace OMA.S_oeis_a158704

theorem main : ∀ n v : ℕ, v < 2 ^ (4 * n + 3) →
    Even ((Finset.range (4 * n + 3)).filter (fun i => Even i ∧ v.testBit i)).card →
    ∃ S : Finset ℕ, S ⊆ Finset.range (4 * n + 3) ∧ ∀ j < 4 * n + 3,
      (Odd (S.filter (fun i => i + 1 = j ∨ j + 1 = i)).card ↔ ¬ v.testBit j) := by
  sorry

end OMA.S_oeis_a158704
