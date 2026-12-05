import Mathlib

/-!
# Largest cap set in 𝔽₃⁸

Source: https://doi.org/10.1038/s41586-023-06924-6 (Romera-Paredes et al., FunSearch, Nature
2023); question collected by Marcello Pichini's AI Science Tracker.

The problem, as stated in the catalogue: a cap set in `𝔽₃ⁿ` is a set with no three distinct
points on a line (equivalently, no three distinct `x, y, z` with `x + y + z = 0`). Let `r₃(n)`
be the largest size of a cap set in `𝔽₃ⁿ`. Determine `r₃(8)`. Known: `r₃(8) ≥ 512` (FunSearch,
Romera-Paredes et al., Nature 2023, improving 496; not improved by later searches). Exact
values are known only for `n ≤ 6` (`r₃(6) = 112`, Potechin 2008).

Modelling choices:
* The problem asks to determine `r₃(8)`, and the source gives no conjectured value and no
  upper bound. Statement files here cannot carry an answer placeholder, so, as in the merged
  statement `aist-difference-bases-constant`, `main` records the state of knowledge the
  catalogue gives: `512 ≤ r₃(8)`. Determining `r₃(8)` itself is not expressible without a
  conjectured value.
* `𝔽₃ⁿ` is `Fin n → ZMod 3`. `IsCap` uses the catalogue's algebraic form: no three pairwise
  distinct points `x, y, z` of the set with `x + y + z = 0`. In `𝔽₃ⁿ` three distinct points
  are collinear exactly when they sum to zero, which is the equivalence the catalogue states.
* `r₃ n` is the supremum of the sizes of cap sets. The set of sizes is nonempty (the empty
  set) and bounded by `3ⁿ`, so this supremum is a maximum and `512 ≤ r₃ 8` says that a cap
  set of size at least 512 exists.
-/

namespace OMA.S_aist_cap_set_dimension_8

/-- A cap set in `𝔽₃ⁿ`: no three pairwise distinct points sum to zero (equivalently, no three
distinct points lie on a line). -/
def IsCap {n : ℕ} (S : Finset (Fin n → ZMod 3)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x ≠ y → y ≠ z → x ≠ z → x + y + z ≠ 0

/-- `r₃(n)`: the largest size of a cap set in `𝔽₃ⁿ`. -/
noncomputable def r₃ (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ S : Finset (Fin n → ZMod 3), IsCap S ∧ S.card = k}

/-- The state of knowledge recorded by the catalogue: `r₃(8) ≥ 512` (FunSearch). -/
theorem main : 512 ≤ r₃ 8 := by
  sorry

end OMA.S_aist_cap_set_dimension_8
