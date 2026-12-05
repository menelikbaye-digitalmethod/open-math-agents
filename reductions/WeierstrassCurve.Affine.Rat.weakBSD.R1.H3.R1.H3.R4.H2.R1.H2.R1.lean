import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1
import Mathlib

open scoped Topology
namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1_H2_R1

-- two-primary:Lemma 2.1; modular functional equation
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let V := (nsmulAddMonoidHom (α := E.tateShafarevich) 2).ker ⊓
      ⨅ n : ℕ, (nsmulAddMonoidHom (α := E.tateShafarevich) (2 ^ n)).range
    let r := Module.finrank ℤ E.Point + Nat.log 2 (Nat.card V)
    let F := ModularForm.L (two_pos : (0 : ℤ) < 2) f
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u 1 ∧ u 1 ≠ 0 ∧
      ∀ᶠ z in 𝓝 (1 : ℂ), (u * F) (2 - z) = (-1 : ℂ) ^ r * (u * F) z

-- standard: elementary divisors of a finitely generated abelian group
def H2 : Prop :=
  ∀ (A B : Type) [AddCommGroup A] [AddCommGroup B] [Module.Finite ℤ A], Finite {x : B // (2 : ℕ) • x = 0} →
    let U := (nsmulAddMonoidHom (α := A) 2).range ⊔
      ⨆ n : ℕ, (nsmulAddMonoidHom (α := A) (2 ^ n)).ker
    let V := (nsmulAddMonoidHom (α := B) 2).ker ⊓
      ⨅ n : ℕ, (nsmulAddMonoidHom (α := B) (2 ^ n)).range
    Nat.log 2 (Nat.card (A ⧸ U) * Nat.card V) = Module.finrank ℤ A + Nat.log 2 (Nat.card V)

-- standard: Mordell–Weil and finite two-descent
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], Module.Finite ℤ E.Point ∧ Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0}

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1.H2 := by
  intro hsign hgroup hfin E _ N _ f hc
  obtain ⟨hm,hs⟩ := hfin E
  letI := hm
  obtain ⟨u,hu,hne,hfun⟩ := hsign E N f hc
  refine ⟨u,hu,hne,?_⟩
  simpa only [hgroup E.Point E.tateShafarevich hs] using hfun

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1_H2_R1
