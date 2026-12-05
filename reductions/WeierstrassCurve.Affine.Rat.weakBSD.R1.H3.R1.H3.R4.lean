import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R4 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3
-- Credit: @PetrouilFan
--
-- H1 is the analytic half: a coefficient-matched weight-two cusp form has a finite
-- first nonzero Taylor order of its Hecke L-function at one. H2 is the arithmetic
-- half: once that order is fixed, the dyadic point/Sha layer product has the matching
-- eventual growth. Neither assertion contains the other or the target, and main simply
-- composes them.

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ∃ a : ℕ,
      (∀ j : ℕ, j < a → iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) ∧
      iteratedDeriv a (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) (a : ℕ),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    (∀ j : ℕ, j < a → iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) →
    iteratedDeriv a (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
    let D : ℕ → ℕ := fun n ↦
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)
    let s : ℕ → ℕ := fun n ↦ Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∃ M, ∀ n, M ≤ n → D n * s n ≠ 0 ∧ D (n + 1) * s (n + 1) = 2 ^ a * (D n * s n)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1.H3 := by
  intro h1 h2 E hE N hN f hc
  obtain ⟨a, hlow, hne⟩ := h1 E N f hc
  obtain ⟨M, hM⟩ := h2 E N f a hc hlow hne
  exact ⟨a, hlow, hne, M, hM⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4
