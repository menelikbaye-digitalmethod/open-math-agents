import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H2_R1
import Mathlib

open WeierstrassCurve
namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H2_R1_H2_R1

-- standard: functoriality of Tate–Shafarevich under curve automorphisms and inversion
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic],
    ∃ ρ : MulAction.stabilizer (VariableChange K) W → (W.toAffine.tateShafarevich ≃+ W.toAffine.tateShafarevich),
    (∀ C D x, ρ (C*D) x = ρ C (ρ D x)) ∧
    ∀ C, C.val = ⟨-1,0,-W.a₁,-W.a₃⟩ → ∀ x, ρ C x = -x

-- standard: complex multiplication by a fourth root of unity on the quartic twist
def H2 : Prop :=
  ∀ b : CyclotomicField 4 ℚ, let W : WeierstrassCurve (CyclotomicField 4 ℚ) := ⟨0,0,0,b,0⟩;
    ∃ C : MulAction.stabilizer (VariableChange (CyclotomicField 4 ℚ)) W,
      (C*C).val = ⟨-1,0,-W.a₁,-W.a₃⟩

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H2_R1.H2 := by
  intro hfun hcm z hz _ _ F S
  let K := CyclotomicField 4 ℚ
  let W := F.baseChange K
  letI : W.IsElliptic := by
    have hz' : (z : K) ≠ 0 := by exact_mod_cast hz
    refine ⟨isUnit_iff_ne_zero.mpr ?_⟩
    simp [W,F,WeierstrassCurve.Affine.baseChange,WeierstrassCurve.baseChange,WeierstrassCurve.map,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈,hz']
  obtain ⟨ρ,hmul,hneg⟩ := hfun K W
  have hs : ∃ C : MulAction.stabilizer (VariableChange K) W,
      (C*C).val = ⟨-1,0,-W.a₁,-W.a₃⟩ := by
    have hw : W = (⟨0,0,0,(z : K),0⟩ : WeierstrassCurve K) := by
      ext <;> simp [W,F,WeierstrassCurve.Affine.baseChange,WeierstrassCurve.baseChange,WeierstrassCurve.map]
    rw [hw]
    exact hcm (z : K)
  obtain ⟨C,hC⟩ := hs
  refine ⟨ρ C,fun x ↦ ?_⟩
  exact (hmul C C x).symm.trans (hneg (C*C) hC x)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H2_R1_H2_R1
