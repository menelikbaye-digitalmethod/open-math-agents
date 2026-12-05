import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R1
import Mathlib

/-! Prime depletion at raised level Γ₀(Np²). -/

open Matrix SpecialLinearGroup GeneralLinearGroup CongruenceSubgroup UpperHalfPlane ModularForm Filter
open scoped MatrixGroups ModularForm

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R1.H2 := by
  classical
  intro N p _ hN hp f
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero N := ⟨hN.ne'⟩
  have : NeZero (N * p ^ 2) := ⟨mul_ne_zero hN.ne' (pow_ne_zero _ hp.ne_zero)⟩
  let H : Subgroup (GL (Fin 2) ℝ) := Gamma0 (N * p ^ 2)
  have hle : H ≤ (Gamma0 N : Subgroup (GL (Fin 2) ℝ)) := Subgroup.map_mono fun γ hγ => by
    rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at hγ ⊢
    exact (Int.natCast_dvd_natCast.mpr (dvd_mul_right N _)).trans hγ
  let U (j : ZMod p) := upperRightHom ((j.val : ℚ) / p)
  let u (j : ZMod p) := (U j).map (Rat.castHom ℝ)
  have hu (j : ZMod p) : u j = upperRightHom (j.val / (p : ℝ)) := by
    apply Units.ext; ext a b; fin_cases a <;> fin_cases b <;> simp [u, U, upperRightHom]
    simp only [ZMod.cast_eq_val]; push_cast; rfl
  let F (j : ZMod p) := ⇑f ∣[(2 : ℤ)] u j
  let avg : CuspForm H 2 :=
    { toFun := ∑ j, F j
      slash_action_eq' := by
        rintro _ ⟨γ, hγ, rfl⟩
        have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := (det_fin_two γ.val).symm.trans γ.property
        obtain ⟨w, hw⟩ : ((N : ℤ) * p ^ 2) ∣ γ 1 0 := by
          simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hγ)
        have had : (γ 0 0 : ZMod p) * (γ 1 1 : ZMod p) = 1 := by
          simpa [hw] using congrArg (Int.cast : ℤ → ZMod p) hdet
        let e := Equiv.mulRight₀ ((γ 1 1 : ZMod p) ^ 2) (pow_ne_zero _ fun h => by simp [h] at had)
        rw [SlashAction.sum_slash]
        refine (Finset.sum_congr rfl fun j _ => ?_).trans (Equiv.sum_comp e F)
        let i : ℤ := j.val; let k : ℤ := (e j).val
        have hik : ((i * γ 1 1 - γ 0 0 * k : ℤ) : ZMod p) = 0 := by
          simp only [Int.cast_sub, Int.cast_mul, i, k, Int.cast_natCast, ZMod.natCast_zmod_val]
          change j * _ - _ * (j * (_ : ZMod p) ^ 2) = 0
          linear_combination -(j * (γ 1 1 : ZMod p)) * had
        obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hik
        let δ : SL(2, ℤ) :=
          ⟨!![γ 0 0 + i * N * p * w, γ 0 1 + t - i * k * N * w;
              γ 1 0, γ 1 1 - k * N * p * w], by
            simp only [det_fin_two, of_apply, cons_val_zero, cons_val_one]
            rw [hw] at hdet ⊢; linear_combination hdet + (N : ℤ) * p * w * ht⟩
        have hδ : δ ∈ Gamma0 N := by
          rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
          exact hw ▸ dvd_mul_of_dvd_left (dvd_mul_right _ _) _
        have hd : u j * mapGL ℝ γ = mapGL ℝ δ * u (e j) := by
          have : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
          have ht' : (j.val : ℝ) * γ 1 1 - γ 0 0 * (e j).val = p * t := by exact_mod_cast ht
          have hc' : (γ 1 0 : ℝ) = N * p ^ 2 * w := by exact_mod_cast hw
          have ent (g : SL(2, ℤ)) l m : (mapGL ℝ g).val l m = (g.val l m : ℝ) := rfl
          rw [hu, hu]; apply Units.ext; ext l m
          simp only [Units.val_mul, mul_apply, Fin.sum_univ_two, ent]
          fin_cases l <;> fin_cases m <;> simp [upperRightHom, δ, i, k] <;>
            simp only [ZMod.cast_eq_val] <;> try field_simp
          all_goals try rw [hc']
          all_goals first | (solve | ring) | linear_combination ht'
        change (⇑f ∣[(2 : ℤ)] u j) ∣[(2 : ℤ)] mapGL ℝ γ = _
        rw [← SlashAction.slash_mul, hd, SlashAction.slash_mul,
          SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _ hδ)]
      holo' := .sum fun j _ => f.holo'.slash 2 (u j)
      zero_at_cusps' := by
        intro c hc γ hγ
        obtain ⟨q, rfl⟩ := isCusp_SL2Z_iff.mp <| (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z H).mp hc
        change IsZeroAtImInfty ((∑ j, F j) ∣[(2 : ℤ)] γ)
        rw [SlashAction.sum_slash]
        simp only [IsZeroAtImInfty, ZeroAtFilter, Finset.sum_fn]
        rw [show (0 : ℂ) = ∑ _ : ZMod p, 0 by simp]
        refine tendsto_finsetSum _ fun j _ => ?_
        change IsZeroAtImInfty ((⇑f ∣[(2 : ℤ)] u j) ∣[(2 : ℤ)] γ)
        rw [← SlashAction.slash_mul, ← OnePoint.isZeroAt_infty_iff, ← OnePoint.IsZeroAt.smul_iff]
        exact CuspFormClass.zero_at_cusps f <| (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mpr <|
          isCusp_SL2Z_iff.mpr ⟨U j • q, by rw [mul_smul, hγ, ← Rat.coe_castHom, OnePoint.map_smul]⟩ }
  refine ⟨⟨⟨f, fun g hg => f.slash_action_eq' g (hle hg)⟩, f.holo',
    fun hc => f.zero_at_cusps' (hc.mono hle)⟩ - (p : ℂ)⁻¹ • avg, fun z => ?_⟩
  change f z - (p : ℂ)⁻¹ * (∑ j, F j) z = _
  rw [Finset.sum_apply]; congr 2; refine Finset.sum_congr rfl fun j _ => ?_
  have h : upperRightHom (j.val / (p : ℝ)) • z = (j.val / (p : ℝ)) +ᵥ z := by
    ext; simp [σ, num, denom, coe_vadd, UpperHalfPlane.coe_smul, add_comm]
  dsimp [F]; rw [hu, slash_def]; dsimp only; rw [h]; simp [σ, denom, GeneralLinearGroup.val_det_apply]
