import OMAStatements.S_mo_470412

open UpperHalfPlane Matrix Matrix.SpecialLinearGroup
open scoped Manifold MatrixGroups

namespace MO470412Proof

private lemma dvd_four_of_I_zpow_eq_one {k : ℤ} (hIk : (Complex.I : ℂ) ^ k = 1) : (4 : ℤ) ∣ k := by
  have hdiv : k = 4 * (k / 4) + k % 4 := by omega
  have hmod_nonneg : 0 ≤ k % 4 := Int.emod_nonneg k (by norm_num)
  have hmod_lt : k % 4 < 4 := Int.emod_lt_of_pos k (by norm_num)
  have hI4 : (Complex.I : ℂ) ^ (4 : ℤ) = 1 := by norm_num [Complex.I_pow_four]
  have h_rem : (Complex.I : ℂ) ^ (k % 4) = 1 := by
    calc (Complex.I : ℂ) ^ (k % 4)
        = (1 : ℂ) * (Complex.I : ℂ) ^ (k % 4) := (one_mul _).symm
      _ = ((Complex.I : ℂ) ^ (4 : ℤ)) ^ (k / 4) * (Complex.I : ℂ) ^ (k % 4) := by
          rw [hI4, _root_.one_zpow]
      _ = (Complex.I : ℂ) ^ (4 * (k / 4) + k % 4) := by
          rw [← _root_.zpow_mul, ← zpow_add₀ Complex.I_ne_zero]
      _ = 1 := by rw [← hdiv, hIk]
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le hmod_nonneg
  rw [hr, zpow_natCast] at h_rem
  have hr_lt : r < 4 := by omega
  interval_cases r
  · exact Int.dvd_of_emod_eq_zero (by omega)
  · exfalso
    have : Complex.I = 1 := by simpa using h_rem
    have := congr_arg Complex.im this
    simp at this
  · exfalso
    norm_num [Complex.I_sq] at h_rem
  · exfalso
    have h3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by
      rw [pow_succ, Complex.I_sq]
      ring
    rw [h3] at h_rem
    have := congr_arg Complex.im h_rem
    simp at this

private lemma rho_ne_zero : (UpperHalfPlane.ρ : ℂ) ≠ 0 := by
  intro h
  have := UpperHalfPlane.ρ.coe_im_pos
  rw [h] at this
  simp at this

private lemma rho_cube : (UpperHalfPlane.ρ : ℂ) ^ 3 = 1 := by
  calc (UpperHalfPlane.ρ : ℂ) ^ 3
      = (UpperHalfPlane.ρ : ℂ) * (UpperHalfPlane.ρ : ℂ) ^ 2 := by ring
    _ = (UpperHalfPlane.ρ : ℂ) * (-(UpperHalfPlane.ρ : ℂ) - 1) := by
        rw [UpperHalfPlane.ρ_sq]
    _ = -((UpperHalfPlane.ρ : ℂ) ^ 2) - UpperHalfPlane.ρ := by ring
    _ = -(-(UpperHalfPlane.ρ : ℂ) - 1) - UpperHalfPlane.ρ := by
        rw [UpperHalfPlane.ρ_sq]
    _ = 1 := by ring

private lemma dvd_three_of_rho_zpow_eq_one {m : ℤ} (hm : (UpperHalfPlane.ρ : ℂ) ^ m = 1) :
    (3 : ℤ) ∣ m := by
  have hdiv : m = 3 * (m / 3) + m % 3 := by omega
  have hmod_nonneg : 0 ≤ m % 3 := Int.emod_nonneg m (by norm_num)
  have hmod_lt : m % 3 < 3 := Int.emod_lt_of_pos m (by norm_num)
  have hρ3 : (UpperHalfPlane.ρ : ℂ) ^ (3 : ℤ) = 1 := by
    simpa using rho_cube
  have h_rem : (UpperHalfPlane.ρ : ℂ) ^ (m % 3) = 1 := by
    calc (UpperHalfPlane.ρ : ℂ) ^ (m % 3)
        = (1 : ℂ) * (UpperHalfPlane.ρ : ℂ) ^ (m % 3) := (one_mul _).symm
      _ = ((UpperHalfPlane.ρ : ℂ) ^ (3 : ℤ)) ^ (m / 3) * (UpperHalfPlane.ρ : ℂ) ^ (m % 3) := by
          rw [hρ3, _root_.one_zpow]
      _ = (UpperHalfPlane.ρ : ℂ) ^ (3 * (m / 3) + m % 3) := by
          rw [← _root_.zpow_mul, ← zpow_add₀ rho_ne_zero]
      _ = 1 := by rw [← hdiv, hm]
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le hmod_nonneg
  rw [hr, zpow_natCast] at h_rem
  have hr_lt : r < 3 := by omega
  interval_cases r
  · exact Int.dvd_of_emod_eq_zero (by omega)
  · exfalso
    have hre := congr_arg Complex.re h_rem
    simp [UpperHalfPlane.ρ] at hre
    norm_num at hre
  · exfalso
    rw [UpperHalfPlane.ρ_sq] at h_rem
    have hre := congr_arg Complex.re h_rem
    simp [UpperHalfPlane.ρ] at hre
    norm_num at hre

private lemma S_smul_I : ModularGroup.S • UpperHalfPlane.I = UpperHalfPlane.I := by
  ext
  rw [UpperHalfPlane.modular_S_smul]
  simp [UpperHalfPlane.I]

private lemma ST_coe :
    ((ModularGroup.S * ModularGroup.T : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, 1] := by
  have hmul : ((ModularGroup.S * ModularGroup.T : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) * (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) :=
    rfl
  rw [hmul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ModularGroup.S, ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two]

private lemma ST_smul_rho :
    (ModularGroup.S * ModularGroup.T) • UpperHalfPlane.ρ = UpperHalfPlane.ρ := by
  have h00 : (ModularGroup.S * ModularGroup.T) 0 0 = 0 := by rw [ST_coe]; rfl
  have h01 : (ModularGroup.S * ModularGroup.T) 0 1 = -1 := by rw [ST_coe]; rfl
  have h10 : (ModularGroup.S * ModularGroup.T) 1 0 = 1 := by rw [ST_coe]; rfl
  have h11 : (ModularGroup.S * ModularGroup.T) 1 1 = 1 := by rw [ST_coe]; rfl
  have hρ_plus_one : (UpperHalfPlane.ρ : ℂ) + 1 = -(UpperHalfPlane.ρ : ℂ) ^ 2 := by
    rw [UpperHalfPlane.ρ_sq]
    ring
  have hden : (UpperHalfPlane.ρ : ℂ) + 1 ≠ 0 := by
    rw [hρ_plus_one]
    exact neg_ne_zero.mpr (pow_ne_zero 2 rho_ne_zero)
  ext
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [h00, h01, h10, h11]
  rw [div_eq_iff hden]
  calc (-1 : ℂ) = -(UpperHalfPlane.ρ : ℂ) ^ 3 := by rw [rho_cube]
    _ = UpperHalfPlane.ρ * (UpperHalfPlane.ρ + 1) := by
        rw [hρ_plus_one]; ring

end MO470412Proof

theorem OMA.solution : type_of% @OMA.S_mo_470412.main := by
  intro k _hk
  constructor
  · rintro ⟨a, _ha_diff, ha_ne, ha_eq⟩
    let a' : ℍ → ℂ := fun z => a (z : ℂ)
    have ha'_ne : ∀ z : ℍ, a' z ≠ 0 := fun z => ha_ne z z.coe_im_pos
    have ha'_eq : ∀ (g : SL(2, ℤ)) (z : ℍ),
        a' (g • z) = (((g 1 0 : ℤ) : ℂ) * (z : ℂ) + ((g 1 1 : ℤ) : ℂ)) ^ k * a' z := by
      intro g z
      change a ((g • z : ℍ) : ℂ) = _
      rw [UpperHalfPlane.coe_specialLinearGroup_apply]
      simpa using ha_eq g z z.coe_im_pos
    have hS : a' (ModularGroup.S • UpperHalfPlane.I) =
        (((ModularGroup.S 1 0 : ℤ) : ℂ) * (UpperHalfPlane.I : ℂ) +
          ((ModularGroup.S 1 1 : ℤ) : ℂ)) ^ k * a' UpperHalfPlane.I :=
      ha'_eq ModularGroup.S UpperHalfPlane.I
    rw [MO470412Proof.S_smul_I] at hS
    have hS10 : ModularGroup.S 1 0 = 1 := by simp [ModularGroup.S]
    have hS11 : ModularGroup.S 1 1 = 0 := by simp [ModularGroup.S]
    rw [hS10, hS11] at hS
    have hIk : (Complex.I : ℂ) ^ k = 1 := by
      have h' : (Complex.I : ℂ) ^ k * a' UpperHalfPlane.I = 1 * a' UpperHalfPlane.I := by
        simpa [UpperHalfPlane.I] using hS.symm
      exact mul_right_cancel₀ (ha'_ne UpperHalfPlane.I) h'
    have h4 : (4 : ℤ) ∣ k := MO470412Proof.dvd_four_of_I_zpow_eq_one hIk
    have hST10 : (ModularGroup.S * ModularGroup.T) 1 0 = 1 := by
      rw [MO470412Proof.ST_coe]; rfl
    have hST11 : (ModularGroup.S * ModularGroup.T) 1 1 = 1 := by
      rw [MO470412Proof.ST_coe]; rfl
    have hST := ha'_eq (ModularGroup.S * ModularGroup.T) UpperHalfPlane.ρ
    rw [MO470412Proof.ST_smul_rho, hST10, hST11] at hST
    have h_rho1_k : ((UpperHalfPlane.ρ : ℂ) + 1) ^ k = 1 := by
      have h' : ((UpperHalfPlane.ρ : ℂ) + 1) ^ k * a' UpperHalfPlane.ρ = 1 * a' UpperHalfPlane.ρ := by
        simpa using hST.symm
      exact mul_right_cancel₀ (ha'_ne UpperHalfPlane.ρ) h'
    obtain ⟨m, rfl⟩ := h4
    have h_sq_rho : ((UpperHalfPlane.ρ : ℂ) + 1) ^ (2 : ℤ) = (UpperHalfPlane.ρ : ℂ) := by
      have h1 : (UpperHalfPlane.ρ : ℂ) + 1 = -(UpperHalfPlane.ρ : ℂ) ^ 2 := by
        rw [UpperHalfPlane.ρ_sq]; ring
      rw [zpow_two, h1]
      calc (-(UpperHalfPlane.ρ : ℂ) ^ 2) * (-(UpperHalfPlane.ρ : ℂ) ^ 2)
          = (UpperHalfPlane.ρ : ℂ) ^ 3 * (UpperHalfPlane.ρ : ℂ) := by ring
        _ = 1 * (UpperHalfPlane.ρ : ℂ) := by rw [MO470412Proof.rho_cube]
        _ = (UpperHalfPlane.ρ : ℂ) := one_mul _
    have hρ_2m : (UpperHalfPlane.ρ : ℂ) ^ (2 * m) = 1 := by
      calc (UpperHalfPlane.ρ : ℂ) ^ (2 * m)
          = (((UpperHalfPlane.ρ : ℂ) + 1) ^ (2 : ℤ)) ^ (2 * m) := by rw [h_sq_rho]
        _ = ((UpperHalfPlane.ρ : ℂ) + 1) ^ (2 * (2 * m)) := by rw [← _root_.zpow_mul]
        _ = ((UpperHalfPlane.ρ : ℂ) + 1) ^ (4 * m) := by ring_nf
        _ = 1 := h_rho1_k
    have h3 : (3 : ℤ) ∣ 2 * m := MO470412Proof.dvd_three_of_rho_zpow_eq_one hρ_2m
    obtain ⟨n, hn⟩ := h3
    refine ⟨2 * n - m, by omega⟩
  · rintro ⟨m, rfl⟩
    let F : ℍ → ℂ := fun z => (CuspForm.discriminant z) ^ m
    have hF_mdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F := by
      intro z
      have h_anal : AnalyticAt ℂ (· ^ m) (CuspForm.discriminant z) :=
        (differentiableOn_zpow m _ (by tauto)).analyticOnNhd isOpen_compl_singleton _
          (ModularForm.discriminant_ne_zero z)
      exact (h_anal.contDiffAt.contMDiffAt.mdifferentiableAt one_ne_zero).comp z
        (CuspFormClass.holo CuspForm.discriminant z)
    refine ⟨F ∘ UpperHalfPlane.ofComplex, ?_, ?_, ?_⟩
    · exact UpperHalfPlane.mdifferentiable_iff.mp hF_mdiff
    · intro z hz
      simp only [Function.comp_apply, F, UpperHalfPlane.ofComplex_apply_of_im_pos hz]
      exact zpow_ne_zero m (ModularForm.discriminant_ne_zero ⟨z, hz⟩)
    · intro g z hz
      let τ : ℍ := ⟨z, hz⟩
      have hgz : (((g 0 0 : ℤ) : ℂ) * z + ((g 0 1 : ℤ) : ℂ)) /
          (((g 1 0 : ℤ) : ℂ) * z + ((g 1 1 : ℤ) : ℂ)) = ((g • τ : ℍ) : ℂ) := by
        simpa [τ] using (UpperHalfPlane.coe_specialLinearGroup_apply g τ).symm
      rw [hgz]
      simp only [Function.comp_apply, F, UpperHalfPlane.ofComplex_apply_of_im_pos (g • τ).coe_im_pos,
        UpperHalfPlane.ofComplex_apply_of_im_pos hz]
      have hg_mem : Matrix.SpecialLinearGroup.mapGL ℝ g ∈ 𝒮ℒ := ⟨g, rfl⟩
      have h_eq := SlashInvariantForm.slash_action_eqn' CuspForm.discriminant hg_mem τ
      have h_smul : (Matrix.SpecialLinearGroup.mapGL ℝ g) • τ = g • τ := rfl
      have h10 : ((Matrix.SpecialLinearGroup.mapGL ℝ g) 1 0 : ℂ) = ((g 1 0 : ℤ) : ℂ) := by simp
      have h11 : ((Matrix.SpecialLinearGroup.mapGL ℝ g) 1 1 : ℂ) = ((g 1 1 : ℤ) : ℂ) := by simp
      rw [h_smul, h10, h11] at h_eq
      change (CuspForm.discriminant (g • τ)) ^ m = _
      rw [h_eq, mul_zpow, ← _root_.zpow_mul]
