import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R2.H4.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R2.H3.R2.H4
-- Credit: @theopavlove

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R2

/-- The parity input: identify the parity of the finite central order with
that of the corrected rank. This is the two-primary Selmer parity comparison
(Dokchitser–Dokchitser, Annals of Mathematics 172, Theorem 1.4). -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    let b := Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V)
    ∃ a : ℕ, analyticOrderAt (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = a ∧
      a % 2 = b % 2

/-- The low-corank input: the two-primary converse at Selmer corank zero or
one excludes simultaneous vanishing of the first two Taylor coefficients.
This uses the identification of the corrected rank with Selmer corank. -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V) ≤ 1 →
      iteratedDeriv 0 (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 ∨
      iteratedDeriv 1 (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0

/-- The open comparison after parity and low corank: exclude orders at least
four with a same-parity gap of at least two and corrected rank at least two. -/
def H3 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let V := {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ j : ℕ, ∃ y : E.tateShafarevich, (2 ^ j : ℕ) • y = x}
    let b := Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V)
    ∀ a : ℕ, 2 ≤ b → b + 2 ≤ a → a % 2 = b % 2 →
      analyticOrderAt (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ a

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2.H4 := by
  intro hpar hsmall hlarge E _ N _ f hmatch V
  obtain ⟨a, ha, hp⟩ := hpar E N f hmatch
  have hAn := (CuspForm.differentiable_L (two_pos : (0 : ℤ) < 2) f).analyticAt (1 : ℂ)
  obtain ⟨hzero, hne⟩ := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hAn).mp ha
  let b := Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V)
  change a % 2 = b % 2 at hp
  have hle : a ≤ b := by
    by_contra! hgt
    have hgap : b + 2 ≤ a := by omega
    by_cases hlow : b ≤ 1
    · rcases hsmall E N f hmatch hlow with h₀ | h₁
      · exact h₀ (hzero 0 (by omega))
      · exact h₁ (hzero 1 (by omega))
    · exact hlarge E N f hmatch a (show 2 ≤ b by omega) hgap hp ha
  exact ⟨a, hle, hne⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R2_H3_R2_H4_R2
