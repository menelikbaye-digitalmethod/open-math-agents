import Mathlib

/-!
# MathOverflow 249668: free subgroups of SL_2(Z[i])

Source: https://mathoverflow.net/questions/249668
Credit: @YevhenDiachenko0

`SL_2(ℤ)` contains free subgroups of finite index (for example the principal congruence
subgroups of level `n ≥ 3`). The question asks whether the same phenomenon holds for
`SL_2(ℤ[i])`, or more generally when `ℤ` is replaced by the ring of integers `O_k` of some number
field `k`; the EDIT makes precise that free subgroups of finite index are what is looked for.

The statement asserts that at least one of the two holds: `SL_2(ℤ[i])` has a free subgroup of
finite index, or `SL_2(O_K)` has one for some number field `K` other than `ℚ`.
Conventions: `ℤ[i]` is `GaussianInt`; a number field other than `ℚ` is a `NumberField K` with
`2 ≤ finrank ℚ K` (for `K = ℚ` the answer is the known positive one); finite index is
`Subgroup.FiniteIndex` and free is `IsFreeGroup` of the subgroup.
-/

namespace OMA.S_mo_249668

theorem main :
    (∃ H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) GaussianInt),
      H.FiniteIndex ∧ IsFreeGroup H) ∨
    (∃ (K : Type) (_ : Field K) (_ : NumberField K), 2 ≤ Module.finrank ℚ K ∧
      ∃ H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (NumberField.RingOfIntegers K)),
        H.FiniteIndex ∧ IsFreeGroup H) := by
  sorry

end OMA.S_mo_249668
