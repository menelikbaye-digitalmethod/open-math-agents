import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R2

/-! Separate Selmer parity and the low-corank converse from the bound at central order at least four. -/

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R2.H3.R2.H4.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R2.H3.R2.H4
-- Credit: @theopavlove

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R2_H4_R1

/-- Identify the descent product as a power of two with the parity of the
central order, as predicted by the two-primary Selmer parity comparison. -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let U := (nsmulAddMonoidHom (α := E.Point) 2).range ⊔
      ⨆ n : ℕ, (nsmulAddMonoidHom (α := E.Point) (2^n)).ker
    let V := (nsmulAddMonoidHom (α := E.tateShafarevich) 2).ker ⊓
      ⨅ n : ℕ, (nsmulAddMonoidHom (α := E.tateShafarevich) (2^n)).range
    ∃ c : ℕ, Nat.card (E.Point ⧸ U) * Nat.card V = 2^c ∧
      ∀ a : ℕ, analyticOrderAt (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = a →
        a % 2 = c % 2

/-- The low-Selmer-corank converse excludes multiple central vanishing when
this descent exponent is zero or one. -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let U := (nsmulAddMonoidHom (α := E.Point) 2).range ⊔
      ⨆ n : ℕ, (nsmulAddMonoidHom (α := E.Point) (2^n)).ker
    let V := (nsmulAddMonoidHom (α := E.tateShafarevich) 2).ker ⊓
      ⨅ n : ℕ, (nsmulAddMonoidHom (α := E.tateShafarevich) (2^n)).range
    ∀ c : ℕ, c ≤ 1 → Nat.card (E.Point ⧸ U) * Nat.card V = 2^c →
      iteratedDeriv 0 (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 ∨
      iteratedDeriv 1 (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0

/-- The residual arithmetic assertion: with descent exponent at least two,
a central order of the same parity cannot exceed it by two or more. In
particular, this hypothesis does not concern analytic order two or three. -/
def H3 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let U := (nsmulAddMonoidHom (α := E.Point) 2).range ⊔
      ⨆ n : ℕ, (nsmulAddMonoidHom (α := E.Point) (2^n)).ker
    let V := (nsmulAddMonoidHom (α := E.tateShafarevich) 2).ker ⊓
      ⨅ n : ℕ, (nsmulAddMonoidHom (α := E.tateShafarevich) (2^n)).range
    ∀ c a : ℕ, 2 ≤ c → c + 2 ≤ a → a % 2 = c % 2 →
      Nat.card (E.Point ⧸ U) * Nat.card V = 2^c →
      analyticOrderAt (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ a

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R2.H4 := by
  intro hpar hsmall hlarge E _ N _ f hmatch U V a ha hvan hne
  obtain ⟨c, hc, hp⟩ := hpar E N f hmatch
  change Nat.card (E.Point ⧸ U) * Nat.card V = 2^c at hc
  have hc₂ : 2 ≤ c := by
    by_contra! h₂
    rcases hsmall E N f hmatch c (by omega) hc with h₀ | h₁
    · exact h₀ (hvan 0 (by omega))
    · exact h₁ (hvan 1 (by omega))
  have hAn := (CuspForm.differentiable_L (two_pos : (0 : ℤ) < 2) f).analyticAt (1 : ℂ)
  have horder := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hAn).mpr ⟨hvan, hne⟩
  have hpa := hp a horder
  have hle : a ≤ c := by
    by_contra! hg
    exact hlarge E N f hmatch c a hc₂ (by omega) hpa hc horder
  rw [hc]
  exact Nat.pow_le_pow_right (by decide) hle

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R2_H4_R1
