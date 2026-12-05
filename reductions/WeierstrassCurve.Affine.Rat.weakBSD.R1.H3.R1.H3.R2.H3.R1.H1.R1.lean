import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R1
import Mathlib

open scoped Topology
namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R1_H1_R1

-- standard: finiteness in two-descent
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    Finite (E.Point ⧸ (nsmulAddMonoidHom (α := E.Point) 2).range) ∧
    Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0}

-- two-primary:Lemma 2.1; completed modular functional equation
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let U := (nsmulAddMonoidHom (α := E.Point) 2).range ⊔
      ⨆ n : ℕ, (nsmulAddMonoidHom (α := E.Point) (2 ^ n)).ker
    let V := (nsmulAddMonoidHom (α := E.tateShafarevich) 2).ker ⊓
      ⨅ n : ℕ, (nsmulAddMonoidHom (α := E.tateShafarevich) (2 ^ n)).range
    let r := Nat.log 2 (Nat.card (E.Point ⧸ U) * Nat.card V)
    let F := ModularForm.L (two_pos : (0 : ℤ) < 2) f
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 1 ∧ u 1 ≠ 0 ∧
      ∀ᶠ z in 𝓝 (1 : ℂ), (u * F) (2 - z) = (-1 : ℂ) ^ r * (u * F) z

-- Adapted from weakBSD.R1.H3.R1.H3.R4.H2.R1 (Apache-2.0).
theorem stable_size (A B : Type*) [AddCommGroup A] [AddCommGroup B]
    (hA : Finite (A ⧸ (nsmulAddMonoidHom (α := A) 2).range))
    (hB : Finite {x : B // (2:ℕ) • x = 0}) :
    let U := (nsmulAddMonoidHom (α := A) 2).range ⊔
      ⨆ n : ℕ, (nsmulAddMonoidHom (α := A) (2^n)).ker
    let V := (nsmulAddMonoidHom (α := B) 2).ker ⊓
      ⨅ n : ℕ, (nsmulAddMonoidHom (α := B) (2^n)).range
    2 ^ Nat.log 2 (Nat.card (A ⧸ U) * Nat.card V) = Nat.card (A ⧸ U) * Nat.card V := by
  intro U V
  have hU : (nsmulAddMonoidHom (α := A) 2).range ≤ U := le_sup_left
  have hV : V ≤ (nsmulAddMonoidHom (α := B) 2).ker := inf_le_left
  have hidx : 0 < U.index := Nat.pos_of_dvd_of_pos (AddSubgroup.index_dvd_of_le hU)
    (@Nat.card_pos (A ⧸ (nsmulAddMonoidHom (α := A) 2).range) _ hA)
  let _ : Finite (A ⧸ U) := (Nat.card_pos_iff.mp hidx).2
  let _ : Finite (nsmulAddMonoidHom (α := B) 2).ker := hB
  let _ : Finite V := Finite.of_injective _ (AddSubgroup.inclusion_injective hV)
  let _ : Module (ZMod 2) (A ⧸ U) :=
    QuotientAddGroup.zmodModule (fun x => hU ⟨x, rfl⟩)
  let _ : Module (ZMod 2) V := AddCommGroup.zmodModule (fun x => Subtype.ext (hV x.property))
  have hcard : Nat.card (A ⧸ U) * Nat.card V =
      2 ^ (Module.finrank (ZMod 2) (A ⧸ U) + Module.finrank (ZMod 2) V) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := A ⧸ U),
      Module.natCard_eq_pow_finrank (K := ZMod 2) (V := V), Nat.card_zmod, pow_add]
  rw [hcard, Nat.log_pow (by decide : 1 < 2)]


lemma reflection_parity (G : ℂ → ℂ) (r a : ℕ)
    (hfun : ∀ᶠ z in 𝓝 (1 : ℂ), G (2 - z) = (-1 : ℂ)^r * G z) (hn : iteratedDeriv a G 1 ≠ 0) :
    r % 2 = a % 2 := by
  have hfg : (fun z => G (2-z)) =ᶠ[𝓝 (1 : ℂ)] (fun z => (-1 : ℂ)^r * G z) := hfun
  have h := hfg.iteratedDeriv_eq a
  change iteratedDeriv a (fun z => G (2-z)) 1 = iteratedDeriv a (fun z => (-1 : ℂ)^r * G z) 1 at h
  rw [iteratedDeriv_comp_const_sub, iteratedDeriv_const_mul_field] at h
  norm_num only [show (2:ℂ)-1 = 1 by norm_num, smul_eq_mul] at h
  have hs := mul_right_cancel₀ hn h
  rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two r] at hs
  have hr : r%2 < 2 := Nat.mod_lt _ (by decide)
  have ha : a%2 < 2 := Nat.mod_lt _ (by decide)
  by_contra hh
  rcases (show (r%2=0 ∧ a%2=1) ∨ (r%2=1 ∧ a%2=0) by omega) with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> norm_num [h1,h2] at hs

lemma completion_nonzero (u F : ℂ → ℂ) (hu : AnalyticAt ℂ u 1) (hF : AnalyticAt ℂ F 1)
    (hu' : u 1 ≠ 0) (a : ℕ) (hlow : ∀ i < a, iteratedDeriv i F 1 = 0)
    (hne : iteratedDeriv a F 1 ≠ 0) : iteratedDeriv a (u * F) 1 ≠ 0 := by
  have he : analyticOrderAt (u * F) 1 = analyticOrderAt F 1 := by
    rw [analyticOrderAt_mul hu hF, hu.analyticOrderAt_eq_zero.mpr hu', zero_add]
  have hl : ∀ i < a, iteratedDeriv i (u * F) 1 = 0 := by
    rw [← natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hu.mul hF),he]
    exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hF).mpr hlow
  intro hc
  have hall : ∀ i < a+1, iteratedDeriv i (u*F) 1 = 0 := by
    intro i hi
    rcases Nat.lt_or_eq_of_le (by omega : i ≤ a) with hi | rfl
    · exact hl i hi
    · exact hc
  rw [← natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hu.mul hF),he,
    natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hF] at hall
  exact hne (hall a (by omega))

lemma parity_of_completion (F u : ℂ → ℂ) (a r : ℕ)
    (hF : AnalyticAt ℂ F 1) (hu : AnalyticAt ℂ u 1) (hu' : u 1 ≠ 0)
    (hlow : ∀ i < a, iteratedDeriv i F 1 = 0) (hne : iteratedDeriv a F 1 ≠ 0)
    (hfun : ∀ᶠ z in 𝓝 (1 : ℂ), (u*F) (2-z) = (-1 : ℂ)^r * (u*F) z) : r%2 = a%2 :=
  reflection_parity (u*F) r a hfun (completion_nonzero u F hu hF hu' a hlow hne)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R1.H1 := by
  intro hfin hsign E _ N _ f hc
  obtain ⟨hm,hs⟩ := hfin E
  obtain ⟨u,hu,hu0,hfun⟩ := hsign E N f hc
  refine ⟨_, (stable_size E.Point E.tateShafarevich hm hs).symm, ?_⟩
  intro a ha
  have hF := (CuspForm.differentiable_L (two_pos : (0:ℤ)<2) f).analyticAt (1:ℂ)
  obtain ⟨hl,hn⟩ := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hF).mp ha
  exact (parity_of_completion _ u a _ hF hu hu0 hl hn hfun).symm

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R1_H1_R1
