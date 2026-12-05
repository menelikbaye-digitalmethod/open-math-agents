import Mathlib

/-!
# An optimal (8, 5, 2) covering design

Source: https://mathoverflow.net/questions/67334
Credit: @yhay81

A `(v, k, t)` covering design is a family of `k`-point blocks from a `v`-point set such that any
`t` points lie in a common block; optimal means with the fewest blocks. The question, about a
generalization related to lottery wheels, relaxes the definition to allow blocks with fewer than
`k` points and illustrates this with an example: `B = {12345, 12678, 13458, 34567}` is an optimal
`(8, 5, 2)` covering design under the usual definition, while under the relaxed definition the
first block can be reduced to `2345` and all pairs stay covered.

That example is stated here, on the points `1, …, 8`: `B` consists of `5`-point blocks and covers
every pair; every family of `5`-point blocks covering every pair has at least `4` blocks; and the
family obtained by replacing `12345` with `2345` still covers every pair.

Not stated here: the question's problem about the relaxed designs and lottery wheels.
-/

namespace OMA.S_mo_67334

/-- The point set `{1, …, 8}`. -/
def V : Finset ℕ := Finset.Icc 1 8

/-- Every pair of distinct points of `V` lies in a common block of `F`. -/
def CoversPairs (F : Finset (Finset ℕ)) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, x ≠ y → ∃ b ∈ F, x ∈ b ∧ y ∈ b

/-- The example: an optimal `(8, 5, 2)` covering design whose first block can be shrunk. -/
theorem main :
    (∀ b ∈ ({{1, 2, 3, 4, 5}, {1, 2, 6, 7, 8}, {1, 3, 4, 5, 8}, {3, 4, 5, 6, 7}} :
        Finset (Finset ℕ)), b.card = 5 ∧ b ⊆ V) ∧
    CoversPairs {{1, 2, 3, 4, 5}, {1, 2, 6, 7, 8}, {1, 3, 4, 5, 8}, {3, 4, 5, 6, 7}} ∧
    (∀ F : Finset (Finset ℕ), (∀ b ∈ F, b.card = 5 ∧ b ⊆ V) → CoversPairs F → 4 ≤ F.card) ∧
    CoversPairs {{2, 3, 4, 5}, {1, 2, 6, 7, 8}, {1, 3, 4, 5, 8}, {3, 4, 5, 6, 7}} := by
  sorry

end OMA.S_mo_67334
