import OMAStatements.S_mo_144545

theorem OMA.solution : type_of% @OMA.S_mo_144545.main := by
  intro H
  haveI : Fact (1 < 4) := ⟨by norm_num⟩
  haveI : IsLocalRing (ZMod 4) := by
    refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
    have key : ∀ a : ZMod 4, (∃ b, a * b = 1) ∨ (∃ b, (1 - a) * b = 1) := by decide
    rcases key a with ⟨b, h⟩ | ⟨b, h⟩
    · exact Or.inl (IsUnit.of_mul_eq_one b h)
    · exact Or.inr (IsUnit.of_mul_eq_one b h)
  obtain ⟨k, hk, n, a, φ, -⟩ := H (ZMod 4)
  let ψ : k →+* ZMod 4 := φ.comp ((Ideal.Quotient.mk _).comp MvPolynomial.C)
  haveI : CharP k 4 := ψ.charP ψ.injective 4
  exact (by decide : ¬ Nat.Prime 4) (CharP.char_is_prime_of_two_le k 4 (by decide))
