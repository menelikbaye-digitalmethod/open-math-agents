import Mathlib

/-! # The Weyl dimension formula for fundamental weights
Source: https://mathoverflow.net/questions/424029 -/

namespace OMA.S_mo_424029

/-- In simple-coroot coordinates, `c a i` is the coefficient of the `i`-th
simple coroot in the positive coroot `a`. A fundamental weight pairs to `1`
with its own simple coroot and `0` with the others; `ρ` pairs to `1` with
all simple coroots. Only coroots with nonzero selected coefficient contribute.
In type A, after these unit factors are discarded, the positive roots crossing
the selected node can be indexed by their distances `i,j` to that node on
its two sides. Their heights are `i+j+1` and their selected coefficients are `1`.
Here the two blocks of coordinates have sizes `k` and `m`. -/
theorem main :
    (∀ {R I : Type} [Fintype R] [Fintype I] [DecidableEq I]
      (c : R → I → ℕ) (x : I),
      let h := fun a : R => ∑ i : I, (c a i : ℚ)
      (∀ a, h a ≠ 0) →
      (∏ a : R, ∑ i : I, (c a i : ℚ) * (1 + if i = x then 1 else 0)) /
        (∏ a : R, h a) =
      ∏ a ∈ Finset.univ.filter (fun a => c a x ≠ 0), (h a + c a x) / h a) ∧
    (∀ k m : ℕ,
      (∏ i ∈ Finset.range k, ∏ j ∈ Finset.range m,
        ((i : ℚ) + j + 2) / ((i : ℚ) + j + 1)) = ((k + m).choose k : ℚ)) := by
  sorry

end OMA.S_mo_424029
