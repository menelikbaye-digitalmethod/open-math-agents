import OMAStatements.S_mo_79461

/-!
Same cone as before: the positive definite matrices. Retains the idea of @Genbox's complete
positive-definite-cone proof (#32152), pinned at 38b387a71f6e07c1158e3e70d0e9b165a585306b, and of
@iancbaer's earlier full proofs at 6d0c3bfa2dd88c8ac34db221318ab658f6618e61, linked from
statement #18493. Shortened: strict positivity gives both spectrum facts, the four
witnesses X_re^+ + 1, X_re^- + 1, X_im^+ + 1, X_im^- + 1 are inferred from their membership proofs,
and the rank-one obstruction is det (U P U^-1) = det P = 0 for P = diagonal (1, 0, ..., 0).
Original question by spelas: https://mathoverflow.net/questions/79461 (CC BY-SA 3.0).
-/

open Matrix OMA.S_mo_79461
open scoped ComplexOrder ComplexStarModule MatrixOrder Matrix.Norms.L2Operator

theorem OMA.solution : type_of% @OMA.S_mo_79461.main := fun n =>
  have hp (Y : Mat n) : (Y⁺ + 1).PosDef ∧ (Y⁻ + 1).PosDef :=
    ⟨.posSemidef_add (CFC.posPart_nonneg Y).posSemidef .one,
      .posSemidef_add (CFC.negPart_nonneg Y).posSemidef .one⟩
  ⟨{A | A.PosDef}, ⟨fun _ hA _ => hA.add, fun _ hr _ hA => hA.smul hr,
    fun A hA => have p := hA.isStrictlyPositive
      ⟨fun z hz => (p.spectrum_pos hz).le,
        (spectrum.nonempty A).imp fun z hz => ⟨hz, (p.spectrum_pos hz).ne'⟩⟩,
    fun X => ⟨_, (hp (ℜ X)).1, _, (hp (ℜ X)).2, _, (hp (ℑ X)).1, _, (hp (ℑ X)).2,
      (CStarAlgebra.linear_combination_nonneg X).symm.trans (by module)⟩⟩,
    fun U h => (h.ge ⟨_, ⟨.diagonal (d := Pi.single 0 1) (by simp), by simp⟩, rfl⟩).det_pos.ne'
      (by rw [det_units_conj, det_diagonal]; exact Finset.prod_eq_zero_iff.2 ⟨1, by simp⟩)⟩
