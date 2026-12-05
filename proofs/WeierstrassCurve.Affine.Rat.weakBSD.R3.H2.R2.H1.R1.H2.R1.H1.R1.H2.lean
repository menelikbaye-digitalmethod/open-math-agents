import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H2_R1_H1_R1

-- Credit: @eltociear
-- By rank-nullity over the domain ℤ, rank A = rank (A ⧸ ⟨P⟩) + rank ⟨P⟩. The finite quotient is torsion (|Q| kills it), so its rank is 0, and the span of one element has rank at most 1.

namespace EltQ_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H2_R1_H1_R1

theorem t2 : ∀ (A : Type) [AddCommGroup A] (P : A),
    Finite (A ⧸ Submodule.span ℤ ({P} : Set A)) → Module.rank ℤ A ≤ 1 := by
  intro A _ P hfin
  have h := rank_quotient_add_rank_of_isDomain (Submodule.span ℤ ({P} : Set A))
  have h0 : Module.rank ℤ (A ⧸ Submodule.span ℤ ({P} : Set A)) = 0 := by
    rw [_root_.rank_eq_zero_iff]
    intro x
    refine ⟨(Nat.card (A ⧸ Submodule.span ℤ ({P} : Set A)) : ℤ), by exact_mod_cast Nat.card_pos.ne', ?_⟩
    rw [natCast_zsmul]
    exact card_nsmul_eq_zero'
  rw [← h, h0, zero_add]
  have := rank_span_le (R := ℤ) ({P} : Set A)
  simpa using this

end EltQ_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H2_R1_H1_R1.H2 := EltQ_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H2_R1_H1_R1.t2
