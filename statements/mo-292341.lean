import Mathlib

/-!
# Trivial Tate modules

Source: https://mathoverflow.net/questions/292341
Credit: @yhay81

For an abelian group `A` and a prime `p`, the question sets
`T_p(A) := Hom_ℤ(ℚ_p / ℤ_p, A)` and remarks: if `A` is finite, then `T_p(A)` is trivial, but the
converse is not true. It then asks for which abelian groups `T_p(A) = 0`.

The remark is stated here. `ℚ_p / ℤ_p` is the quotient of the additive group of `ℚ_[p]` by the
`p`-adic integers `PadicInt.subring p`, and `T_p(A)` is trivial when every additive group
homomorphism `ℚ_p / ℤ_p →+ A` is zero:

1. for every finite abelian group `A`, every homomorphism `ℚ_p / ℤ_p →+ A` is zero;
2. the converse fails: some infinite abelian group `A` has only the zero homomorphism
   `ℚ_p / ℤ_p →+ A`.

Not stated here: the characterization of all `A` with `T_p(A) = 0` and the question about
complexes, which the source asks (a comment answers the complex version with derived
completions).
-/

namespace OMA.S_mo_292341

theorem main :
    ∀ (p : ℕ) [Fact p.Prime],
      (∀ (A : Type) [AddCommGroup A] [Finite A],
        ∀ f : (ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup) →+ A, f = 0) ∧
      ∃ (A : Type) (_ : AddCommGroup A), Infinite A ∧
        ∀ f : (ℚ_[p] ⧸ (PadicInt.subring p).toAddSubgroup) →+ A, f = 0 := by
  sorry

end OMA.S_mo_292341
