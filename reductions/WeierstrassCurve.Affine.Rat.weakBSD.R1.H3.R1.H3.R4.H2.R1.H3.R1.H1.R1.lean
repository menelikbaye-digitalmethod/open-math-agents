import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1_H3_R1
import Mathlib


namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1_H3_R1_H1_R1

-- standard: Heegner nonvanishing and Kolyvagin over a quadratic field
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N] (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2), (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) → (ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 ≠ 0 ∨ deriv (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0) → ∃ (K : Type) (_ : Field K) (_ : NumberField K), Module.finrank ℚ K = 2 ∧ Finite (E.baseChange K).toAffine.tateShafarevich ∧ Module.finrank ℤ E.Point ≤ 1

-- standard: finite two-descent and quadratic restriction
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 →
    Finite (E.baseChange K).toAffine.tateShafarevich → Finite E.tateShafarevich

-- standard: Mordell–Weil
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], Module.Finite ℤ E.Point

-- two-primary:Lemma 2.1 and the functional equation
def H4 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N] (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2), (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) → Finite E.tateShafarevich → Module.finrank ℤ E.Point % 2 = analyticOrderNatAt (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 % 2

theorem main : H1 → H2 → H3 → H4 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1_H3_R1.H1  := by
  intro hbound hres hmw hpar E _ N _ f hc F j hj hlo hne
  have hn : F 1 ≠ 0 ∨ deriv F 1 ≠ 0 := by
    interval_cases j
    · exact Or.inl (by simpa using hne)
    · exact Or.inr (by simpa using hne)
  obtain ⟨K,_,_,hd,hK,hr⟩ := hbound E N f hc hn
  have hs := hres E K hd hK
  letI := hs
  have hp := hpar E N f hc hs
  have ho : analyticOrderAt F 1 = (j : ℕ∞) :=
    (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (CuspForm.differentiable_L _ f |>.analyticAt 1)).mpr ⟨hlo,hne⟩
  change Module.finrank ℤ E.Point % 2 = analyticOrderNatAt F 1 % 2 at hp
  simp [analyticOrderNatAt,ho] at hp
  exact ⟨hmw E,by omega,inferInstance⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1_H3_R1_H1_R1
