import OMAStatements.S_mo_496432

open Complex Module Submodule
open OMA.S_mo_496432

namespace MO496432

private noncomputable def axisRe : Submodule ℤ ℂ :=
  span ℤ ({1} : Set ℂ)

private noncomputable def axisIm : Submodule ℤ ℂ :=
  span ℤ ({I} : Set ℂ)

private noncomputable def gammaBasis : Basis (Fin 2) ℝ ℂ :=
  .ofEquivFun
    { toFun := fun z => ![z.re, (z.im - z.re) / 2]
      invFun := fun c => (c 0 : ℂ) + ((c 0 + 2 * c 1 : ℝ) : ℂ) * I
      left_inv := by
        intro z
        apply Complex.ext
        · simp
        · simp
          ring
      right_inv := by
        intro c
        funext i
        fin_cases i <;> simp
      map_add' := by
        intro z w
        funext i
        fin_cases i
        · simp
        · simp
          ring
      map_smul' := by
        intro r z
        funext i
        fin_cases i
        · simp [smul_eq_mul]
        · simp [smul_eq_mul]
          ring }

private noncomputable abbrev lambda : Submodule ℤ ℂ :=
  span ℤ (Set.range basisOneI)

private noncomputable abbrev gamma : Submodule ℤ ℂ :=
  span ℤ (Set.range gammaBasis)

private lemma lambda_eq_pair : lambda = span ℤ ({1, I} : Set ℂ) := by
  simp [lambda, Set.pair_comm]

private lemma gamma_eq_pair : gamma = span ℤ ({1 + I, 2 * I} : Set ℂ) := by
  have hb : ⇑gammaBasis = ![1 + I, 2 * I] := by
    rw [gammaBasis, Basis.coe_ofEquivFun]
    funext i
    let c : Fin 2 → ℝ := Pi.single i 1
    change (c 0 : ℂ) + ((c 0 + 2 * c 1 : ℝ) : ℂ) * I = _
    fin_cases i <;> norm_num [c, Pi.single_apply]
  simp [gamma, hb, Set.pair_comm]

private lemma gamma_le_lambda : gamma ≤ lambda := by
  rw [gamma_eq_pair, lambda_eq_pair]
  apply span_le.mpr
  intro z hz
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl
  · exact mem_span_pair.mpr ⟨1, 1, by simp⟩
  · exact mem_span_pair.mpr ⟨0, 2, by simp [zsmul_eq_mul]⟩

private lemma form_coordinates (x y : ℂ) :
    alternatingForm x y = x.im * y.re - x.re * y.im := by
  rw [alternatingForm, RCLike.inner_apply]
  simp [Complex.mul_im, sub_eq_add_neg]
  ring

private lemma lambda_integral :
    ∀ x ∈ lambda, ∀ y ∈ lambda, ∃ n : ℤ, alternatingForm x y = (n : ℝ) := by
  intro x hx y hy
  rw [lambda_eq_pair] at hx hy
  obtain ⟨a, b, rfl⟩ := mem_span_pair.mp hx
  obtain ⟨c, d, rfl⟩ := mem_span_pair.mp hy
  refine ⟨b * c - a * d, ?_⟩
  simp [form_coordinates]

private lemma re_axis_isotropic : IsIsotropic axisRe := by
  intro x hx y hy
  obtain ⟨a, rfl⟩ := mem_span_singleton.mp hx
  obtain ⟨b, rfl⟩ := mem_span_singleton.mp hy
  simp [form_coordinates]

private lemma im_axis_isotropic : IsIsotropic axisIm := by
  intro x hx y hy
  obtain ⟨a, rfl⟩ := mem_span_singleton.mp hx
  obtain ⟨b, rfl⟩ := mem_span_singleton.mp hy
  simp [form_coordinates]

private lemma axes_inf : axisRe ⊓ axisIm = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ :=
    And.intro (mem_span_singleton.mp hx.1) (mem_span_singleton.mp hx.2)
  rw [Submodule.mem_bot]
  apply Complex.ext
  · rw [← hb]
    simp
  · rw [← ha]
    simp

private lemma axes_sup : axisRe ⊔ axisIm = lambda := by
  rw [lambda_eq_pair, Submodule.span_insert]
  rfl

private lemma splitting_impossible (A B : Submodule ℤ ℂ)
    (hA : A ≤ axisRe) (hB : B ≤ axisIm) (hsup : A ⊔ B = gamma) : False := by
  have hmem : (1 + I : ℂ) ∈ A ⊔ B := by
    rw [hsup, gamma_eq_pair]
    exact subset_span (by simp)
  obtain ⟨x, hx, y, hy, hxy⟩ := mem_sup.mp hmem
  have hxGamma : x ∈ gamma := hsup ▸ mem_sup_left hx
  rw [gamma_eq_pair] at hxGamma
  obtain ⟨a, ha⟩ := mem_span_singleton.mp (hA hx)
  obtain ⟨b, hb⟩ := mem_span_singleton.mp (hB hy)
  obtain ⟨m, n, hmn⟩ := mem_span_pair.mp hxGamma
  have hreal : (a : ℝ) = 1 := by
    rw [← ha, ← hb] at hxy
    simpa using congrArg Complex.re hxy
  have hm : (m : ℝ) = (a : ℝ) := by
    rw [← ha] at hmn
    simpa [Complex.re_zsmul, Complex.mul_re, zsmul_eq_mul] using congrArg Complex.re hmn
  have hparity : (m : ℝ) + 2 * (n : ℝ) = 0 := by
    rw [← ha] at hmn
    simpa [Complex.im_zsmul, Complex.mul_im, zsmul_eq_mul, mul_comm] using
      congrArg Complex.im hmn
  have hmInt : m = 1 := by exact_mod_cast hm.trans hreal
  have hparityInt : m + 2 * n = 0 := by exact_mod_cast hparity
  omega

end MO496432

open MO496432

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496432.main) := by
  intro h
  have hIndex : gamma.toAddSubgroup.relIndex lambda.toAddSubgroup ≠ 0 := by
    have hPos : 0 < (gamma.toAddSubgroup.relIndex lambda.toAddSubgroup : ℝ) := by
      rw [← ZLattice.covolume_div_covolume_eq_relIndex' gamma lambda gamma_le_lambda]
      exact div_pos (ZLattice.covolume_pos gamma) (ZLattice.covolume_pos lambda)
    exact_mod_cast hPos.ne'
  obtain ⟨A, B, hA, hB, _, hsup⟩ :=
    h ℂ lambda gamma gamma_le_lambda hIndex lambda_integral axisRe axisIm
      re_axis_isotropic im_axis_isotropic axes_inf axes_sup
  exact splitting_impossible A B hA hB hsup
