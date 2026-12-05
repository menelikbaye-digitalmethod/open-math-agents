import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R4
import Mathlib


namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R4_H2_R1

-- exact-bsd:Theorem 2.3
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 ≠ 0 →
    Module.finrank ℤ E.Point = 0 ∧ Finite E.tateShafarevich

-- standard: Mordell–Weil theorem
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], Module.Finite ℤ E.Point

-- standard: structure theorem for finitely generated abelian groups
def H3 : Prop :=
  ∀ (A B : Type) [AddCommGroup A] [AddCommGroup B] [Module.Finite ℤ A] [Finite B], let D := Nat.card (A ⧸ (nsmulAddMonoidHom (α := A) 2).range)
    let T := Nat.card (nsmulAddMonoidHom (α := A) 2).ker
    let s (n : ℕ) := Nat.card {x : B // (2^n : ℕ) • x = 0}
    ∀ r c m : ℕ, 0 < T → D = 2^r * T →
      (∀ n ≥ m, 0 < s n ∧ s (n+1) = 2^c * s n) → r+c = Module.finrank ℤ A

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R4.H2 := by
  intro hkol hmw hcount E _ N _ f hc
  dsimp only
  intro ha
  obtain ⟨hr,hfin⟩ := hkol E N f hc ha
  letI := hmw E
  letI := hfin
  intro r c m ht hd hs
  exact (hcount E.Point E.tateShafarevich r c m ht hd hs).trans hr

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R4_H2_R1
