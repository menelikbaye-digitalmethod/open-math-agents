import OMAStatements.S_mo_334984

theorem OMA.solution : type_of% @OMA.S_mo_334984.main := by
  intro F _ _ E _ A _ _ _
  dsimp only
  intro n hn hd f g
  let κ := IsLocalRing.ResidueField A
  haveI : FiniteDimensional F κ := Module.finite_of_finrank_pos (by change 0 < Module.finrank F (IsLocalRing.ResidueField A); omega)
  constructor
  · change A.valuation ((f - g : A) : E.FunctionField) < 1 ↔
        Ideal.Quotient.mk (IsLocalRing.maximalIdeal A) f = Ideal.Quotient.mk _ g
    exact (A.valuation_lt_one_iff (f - g)).symm.trans Ideal.Quotient.eq.symm
  · constructor
    · intro h σ
      rw [h]
    · intro h
      haveI : Algebra.IsAlgebraic F κ := Algebra.IsAlgebraic.of_finite F κ
      let σ : κ →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
      exact σ.injective (h σ)
