import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3

/-! A fixed-prime parity reduction for the analytic-rank-one implication.
For finitely generated Mordell--Weil groups, the mod-three index of the
torsion-free quotient is exactly three to the algebraic rank. Multiplying by
the cardinality of Sha[3] gives the finite-level descent count after removing
visible rational torsion. The two hypotheses are the analytic parity input
at order one and the arithmetic square-class input at three. -/

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R3.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R3.H2
-- Credit: @yuyongsh

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1

/-- The normalized mod-three descent count has odd three-adic exponent at
analytic order one, expressed without logarithms as a nonsquare cardinality. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 1 →
    let F := E.Point ⧸ Submodule.torsion ℤ E.Point
    ¬IsSquare (Nat.card (F ⧸ (nsmulAddMonoidHom (α := F) 3).range) *
      Nat.card {x : E.tateShafarevich // (3 : ℕ) • x = 0})

/-- Square order of the three-torsion in Sha. A finite three-primary Sha and
the alternating Cassels pairing imply this input. In general the pairing is
nondegenerate on the quotient by the maximal divisible subgroup. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    IsSquare (Nat.card {x : E.tateShafarevich // (3 : ℕ) • x = 0})

/-- Removing torsion identifies the exact Mordell--Weil factor in the parity test. -/
theorem card_three_quotient (A : Type*) [AddCommGroup A] [Module.Finite ℤ A] :
    let F := A ⧸ Submodule.torsion ℤ A
    Nat.card (F ⧸ (nsmulAddMonoidHom (α := F) 3).range) = 3 ^ Module.finrank ℤ A := by
  dsimp only
  change (nsmulAddMonoidHom (α := A ⧸ Submodule.torsion ℤ A) 3).range.index = _
  rw [AddSubgroup.index_range_nsmul, finrank_quotient_eq_of_le_torsion (le_refl _)]

/-- A nonsquare mass after a square correction forces an infinite-order point.
The implication itself needs no finite-generation or finiteness hypotheses. -/
theorem point_of_nonsquare (A : Type*) [AddCommGroup A] (m : ℕ) (hm : IsSquare m)
    (test : let F := A ⧸ Submodule.torsion ℤ A
      ¬IsSquare (Nat.card (F ⧸ (nsmulAddMonoidHom (α := F) 3).range) * m)) :
    ∃ P : A, ∀ n : ℕ, n ≠ 0 → n • P ≠ 0 := by
  classical
  by_contra! killed
  let T := Submodule.torsion ℤ A
  have all (x : A) : x ∈ T := by
    obtain ⟨n, hn, hx⟩ := killed x
    have nz : (n : ℤ) ≠ 0 := by exact_mod_cast hn
    exact ⟨⟨(n : ℤ), mem_nonZeroDivisors_of_ne_zero nz⟩, by simpa using hx⟩
  have : Subsingleton (A ⧸ T) := by
    refine subsingleton_of_forall_eq 0 fun a ↦ ?_
    obtain ⟨x, rfl⟩ := T.mkQ_surjective a
    exact (Submodule.Quotient.mk_eq_zero T).2 (all x)
  let F := A ⧸ T
  let H := (nsmulAddMonoidHom (α := F) 3).range
  have : Subsingleton (F ⧸ H) := by
    constructor
    intro u v
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective H u
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective H v
    exact congrArg (QuotientAddGroup.mk' H) (Subsingleton.elim x y)
  change ¬IsSquare (Nat.card (F ⧸ H) * m) at test
  rw [show Nat.card (F ⧸ H) = 1 from Nat.card_unique, one_mul] at test
  exact test hm

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3.H2 := by
  intro odd square K _ _ _ E _ L cont order
  exact point_of_nonsquare E.Point _ (square K E) (odd K E L cont order)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1
