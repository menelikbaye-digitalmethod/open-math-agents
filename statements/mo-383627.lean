import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi

/-!
# Relation between root subgroups and the root system in unitary groups

Source: https://mathoverflow.net/questions/383627
Credit: @yhay81

The question starts: consider a 4-dimensional non-degenerate unitary space over a field of
order 4; it can be shown that there are 45 isotropic lines. It then asks how the 45 root
subgroups attached to these lines relate to the root system `²A₃`.

The count is stated here. `F` is any field with 4 elements, `σ(x) = x^2` its involution
(the Frobenius), and the unitary space is `F^4` with the standard Hermitian form
`h(v, w) = ∑ v_i σ(w_i)`; every non-degenerate Hermitian form on `F^4` is equivalent to this one
(this standard fact is not formalized). A line `F v` (`v ≠ 0`) is isotropic when `h(v, v) = 0`,
and each line contains exactly `|F| - 1 = 3` nonzero vectors. The statement counts the nonzero
isotropic vectors: there are `45 · 3 = 135` of them, i.e. 45 isotropic lines.

Not stated here: the transvections and root subgroups, and the question itself (their relation
to the root system `²A₃`).
-/

namespace OMA.S_mo_383627

/-- `F^4` over a field of order 4 has `45 · 3` nonzero vectors with `h(v, v) = 0`. -/
theorem main :
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F], Fintype.card F = 4 →
      Fintype.card {v : Fin 4 → F // v ≠ 0 ∧ ∑ i, v i * v i ^ 2 = 0} = 45 * 3 := by
  sorry

end OMA.S_mo_383627
