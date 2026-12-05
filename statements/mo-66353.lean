import Mathlib

/-! On generators of the Picard group of a projective smooth surface over a finite field.
Source: https://mathoverflow.net/questions/66353 -/

namespace OMA.S_mo_66353

/-- The descent argument, stated in terms of the abelian groups and maps in the two
sequences. `P` is the group of rational points of the Picard variety, `B` is
the invariant geometric Picard group, and `N` is the geometric Néron–Severi
group. The map to `N` includes the invariant subgroup into the full group. -/
theorem main : ∀ (A B P N : Type*) [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup P] [AddCommGroup N] [Finite P] [AddGroup.FG N]
    (baseChange : A →+ B) (picardVariety : P →+ B) (classMap : B →+ N),
    Function.Injective baseChange → picardVariety.range = classMap.ker → AddGroup.FG A := by sorry

end OMA.S_mo_66353
