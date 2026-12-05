import Mathlib

/-!
# Non averaging sequences in finite groups

Source: https://mathoverflow.net/questions/214373
Credit: @yhay81

The question calls a sequence `x_1, ..., x_n` in a group `G` non averaging when
`x_i ^ 2 ≠ x_j x_k` for all indices `i, j, k` of which at least two are distinct, and asks for
the smallest group having a non averaging sequence of length `n`.

A comment on the question gives an easy example: the `2 ^ n` vectors of `{0, 1} ^ n`, inside the
group `(ℤ / 3) ^ n`, form a non averaging sequence. That example is stated here. The group
`(ℤ / 3) ^ n` is written additively as `Fin n → ZMod 3`, so `x_i ^ 2` becomes `x i + x i` and
`x_j x_k` becomes `x j + x k`; "at least two indices are distinct" is `¬ (i = j ∧ j = k)`.
The sequence is indexed by `Fin (2 ^ n)`, its terms are pairwise different, and every term has
all coordinates in `{0, 1}`.

Not stated here: the question itself, the smallest order of a group with a non averaging
sequence of a given length, which the source leaves open.
-/

namespace OMA.S_mo_214373

theorem main :
    ∀ n : ℕ, ∃ x : Fin (2 ^ n) → (Fin n → ZMod 3),
      Function.Injective x ∧
      (∀ i m, x i m = 0 ∨ x i m = 1) ∧
      ∀ i j k : Fin (2 ^ n), ¬ (i = j ∧ j = k) → x i + x i ≠ x j + x k := by
  sorry

end OMA.S_mo_214373
