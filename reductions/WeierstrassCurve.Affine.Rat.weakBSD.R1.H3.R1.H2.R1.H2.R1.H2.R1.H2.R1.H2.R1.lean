import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Tactic

/-! To obtain all residue-pair reflections, check the kernel identities on a finite
set of generators. The weight-two slash stabilizer is a subgroup. -/

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @theopavlove

open Matrix Complex UpperHalfPlane
open scoped MatrixGroups ModularForm
open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- Absolute summability sufficient for the analytic q-series criterion. -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
  Summable fun n : ℕ ↦ ‖(E.LFunction n : ℂ)‖ / (n : ℝ) ^ (2 : ℝ)

/-- Finitely many vertical identities, on generators covering a congruence subgroup. -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
  let a : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
  ∃ (N : ℕ) (S : Finset (SL(2, ℤ))), 0 < N ∧
    CongruenceSubgroup.Gamma0 N ≤ Subgroup.closure (S : Set (SL(2, ℤ))) ∧
    ∀ γ ∈ S, γ 1 0 ≠ 0 → ∀ t : ℝ, 0 < t →
      additiveKernel_ex.choose a (-((γ 1 1 : ℤ) : ℝ) / ((γ 1 0 : ℤ) : ℝ)) t =
        reflectKernel_ex.choose (((γ 1 0 : ℤ) : ℝ) ^ 2)
          (additiveKernel_ex.choose a (((γ 0 0 : ℤ) : ℝ) / ((γ 1 0 : ℤ) : ℝ))) t

lemma slash_mem_closure {f : ℍ → ℂ} {S : Set (SL(2, ℤ))}
    (hS : ∀ γ ∈ S, f ∣[(2 : ℤ)] γ = f) {γ : SL(2, ℤ)} (hγ : γ ∈ Subgroup.closure S) :
    f ∣[(2 : ℤ)] γ = f := by
  let G : Subgroup (SL(2, ℤ)) :=
    { carrier := {g | f ∣[(2 : ℤ)] g = f}
      one_mem' := SlashAction.slash_one _ _
      mul_mem' := by
        intro a b ha hb
        change f ∣[(2 : ℤ)] a = f at ha
        change f ∣[(2 : ℤ)] b = f at hb
        change f ∣[(2 : ℤ)] (a * b) = f
        rw [SlashAction.slash_mul, ha, hb]
      inv_mem' := by
        intro a ha
        change f ∣[(2 : ℤ)] a = f at ha
        change f ∣[(2 : ℤ)] a⁻¹ = f
        have he := congrArg (fun g : ℍ → ℂ ↦ g ∣[(2 : ℤ)] a⁻¹) ha
        simpa only [← SlashAction.slash_mul, mul_inv_cancel, SlashAction.slash_one] using he.symm }
  exact (Subgroup.closure_le (K := G)).mpr (show S ⊆ G from hS) hγ

/-- The diagonal entries give the chosen representatives, with no shift by an integer. -/
lemma lift_residue_pair {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) :
    ∃ γ : SL(2, ℤ), γ 0 0 = (u.val.val : ℤ) ∧ γ 1 0 = (q : ℤ) ∧
      γ 1 1 = -(((-1 : (ZMod q)ˣ) * u⁻¹).val.val : ℤ) := by
  let a : ℤ := u.val.val
  let d : ℤ := -(((-1 : (ZMod q)ˣ) * u⁻¹).val.val : ℤ)
  have ha : (a : ZMod q) = u.val := by simp [a]
  have hd : (d : ZMod q) = (u⁻¹).val := by simp [d]
  have had : ((a * d - 1 : ℤ) : ZMod q) = 0 := by
    rw [Int.cast_sub, Int.cast_mul, ha, hd, Int.cast_one]
    simp
  obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp had
  let γ : SL(2, ℤ) := ⟨!![a, b; (q : ℤ), d], by
    rw [Matrix.det_fin_two]
    change a * d - b * (q : ℤ) = 1
    linarith [mul_comm b (q : ℤ)]⟩
  exact ⟨γ, rfl, rfl, rfl⟩

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hA hGen E _
  let a := fun n : ℕ ↦ (E.LFunction n : ℂ)
  have ha0 : a 0 = 0 := by simp [a]
  obtain ⟨N, S, hN, hG, hK⟩ := hGen E
  have hs : ∀ γ ∈ (S : Set (SL(2, ℤ))), qSeries_ex.choose a ∣[(2 : ℤ)] γ = qSeries_ex.choose a := by
    intro γ hγ
    rcases eq_or_ne (γ 1 0) 0 with h0 | h0
    · exact qSeries_slash_of_lowerLeft_eq_zero a γ h0
    · apply (qSeries_slash_eq_iff_kernelIdentity ha0 (by norm_num : (0 : ℝ) ≤ 2) le_rfl (hA E) γ h0).mpr
      exact (kernelIdentity_iff_reflectKernel a γ h0).mpr (hK γ hγ h0)
  refine ⟨N, hN, ?_⟩
  intro q _ hq
  dsimp only
  intro u t ht
  obtain ⟨γ, hA₀, hC, hD⟩ := lift_residue_pair u
  have hC₀ : γ 1 0 ≠ 0 := by
    rw [hC]
    exact_mod_cast NeZero.ne q
  have hγ : γ ∈ CongruenceSubgroup.Gamma0 N := by
    apply CongruenceSubgroup.Gamma0_mem.mpr
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mpr
    rw [hC]
    exact_mod_cast hq
  have hinv := slash_mem_closure hs (hG hγ)
  have hR := (kernelIdentity_iff_reflectKernel a γ hC₀).mp
    ((qSeries_slash_eq_iff_kernelIdentity ha0 (by norm_num : (0 : ℝ) ≤ 2) le_rfl (hA E) γ hC₀).mp hinv) t ht
  simpa only [hA₀, hC, hD, Int.cast_natCast, Int.cast_neg, neg_neg] using hR

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
