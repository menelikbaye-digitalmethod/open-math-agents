import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R1

/-! Split the factor-three Mellin ratio window into separately provable lower
and upper bounds on the Taylor index, each with one exponent of slack. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R1_H2_R1

open Complex Filter Topology UpperHalfPlane
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R1

/-- Lower analytic bound with one exponent of slack: M ≤ 2^(a+1).
Here M is the exact product of the two descent factors. -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let U := (nsmulAddMonoidHom (α := E.Point) 2).range ⊔
      ⨆ n : ℕ, (nsmulAddMonoidHom (α := E.Point) (2^n)).ker
    let V := (nsmulAddMonoidHom (α := E.tateShafarevich) 2).ker ⊓
      ⨅ n : ℕ, (nsmulAddMonoidHom (α := E.tateShafarevich) (2^n)).range
    let M := Nat.card (E.Point ⧸ U) * Nat.card V
    ∃ a : ℕ, analyticOrderAt (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = a ∧
      M ≤ 2 * 2^a

/-- Upper analytic bound with one exponent of slack: 2^a ≤ 2M. -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    let U := (nsmulAddMonoidHom (α := E.Point) 2).range ⊔
      ⨆ n : ℕ, (nsmulAddMonoidHom (α := E.Point) (2^n)).ker
    let V := (nsmulAddMonoidHom (α := E.tateShafarevich) 2).ker ⊓
      ⨅ n : ℕ, (nsmulAddMonoidHom (α := E.tateShafarevich) (2^n)).range
    let M := Nat.card (E.Point ⧸ U) * Nat.card V
    ∀ a : ℕ, analyticOrderAt (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = a →
      2^a ≤ 2 * M

private lemma window_of_two_bounds {A : ℂ → ℂ} {a M : ℕ} (hAn : AnalyticAt ℂ A 1)
    (ha : analyticOrderAt A 1 = a) (hl : M ≤ 2 * 2^a) (hh : 2^a ≤ 2 * M) :
    ∃ᶠ t : ℝ in 𝓝[>] 0,
      let R := ‖A (1 + 2 * (t : ℂ)) / A (1 + (t : ℂ))‖
      (M : ℝ) ≤ 3 * R ∧ R ≤ 3 * (M : ℝ) := by
  have ht := central_doubling_limit hAn ha
  have hp : 0 < (2 : ℝ)^a := by positivity
  have hl' : (M : ℝ) ≤ 2 * (2 : ℝ)^a := by exact_mod_cast hl
  have hh' : (2 : ℝ)^a ≤ 2 * (M : ℝ) := by exact_mod_cast hh
  have hL : (M : ℝ) < 3 * (2 : ℝ)^a := by linarith
  have hR : (2 : ℝ)^a < 3 * (M : ℝ) := by linarith
  have eL := tendsto_const_nhds.eventually_lt (ht.const_mul (3 : ℝ)) hL
  have eR := ht.eventually_lt tendsto_const_nhds hR
  exact (eL.and eR).frequently.mono (fun _ h => ⟨h.1.le, h.2.le⟩)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R1.H2 := by
  intro h1 h2 E _ N _ f hm
  obtain ⟨a, ha, hl⟩ := h1 E N f hm
  have hh := h2 E N f hm a ha
  let A := mellin (fun y : ℝ ↦ f (ofComplex (Complex.I * y)))
  have hA : AnalyticAt ℂ A 1 := by
    simpa only [A, ← CuspForm.Λ_eq_mellin (two_pos : (0 : ℤ) < 2) f] using
      (CuspForm.differentiable_Λ (two_pos : (0 : ℤ) < 2) f).analyticAt (1 : ℂ)
  exact window_of_two_bounds hA ((central_mellin_order f).symm.trans ha) hl hh

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R1_H2_R1
