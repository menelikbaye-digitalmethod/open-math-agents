import OMAStatements.S_mo_447433

open CategoryTheory MonoidalCategory OMA.S_mo_447433

namespace OMA.Twist447433

private abbrev C := FGModuleCat.{0} ℚ
private noncomputable def dim (X : C) := Module.finrank ℚ X
private noncomputable def sign (X : C) : ℚ := (-1) ^ (dim X).factorization 2

private theorem sign_sq (X : C) : sign X * sign X = 1 := by
  unfold sign
  rw [← mul_pow]
  norm_num

private noncomputable def twist (X : C) : X ≅ X where
  hom := sign X • 𝟙 X
  inv := sign X • 𝟙 X
  hom_inv_id := by rw [Linear.smul_comp, Linear.comp_smul, smul_smul, sign_sq]; simp
  inv_hom_id := by rw [Linear.smul_comp, Linear.comp_smul, smul_smul, sign_sq]; simp

private theorem dim_tensor (X Y : C) : dim (X ⊗ Y) = dim X * dim Y := by
  exact Module.finrank_tensorProduct

private theorem dim_dual (X : C) : dim (HasRightDual.rightDual X) = dim X :=
  Subspace.dual_finrank_eq

private theorem dim_unit : dim (𝟙_ C) = 1 := Module.finrank_self ℚ

private theorem mate_smul (X : C) (r : ℚ) :
    rightAdjointMate (r • 𝟙 X) = r • 𝟙 (HasRightDual.rightDual X) := by
  rw [← rightAdjointMate_id]
  simp only [rightAdjointMate, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul]

private theorem tensor_smul (X Y : C) (r s : ℚ) :
    (r • 𝟙 X) ⊗ₘ (s • 𝟙 Y) = (r*s) • 𝟙 (X ⊗ Y) := by
  rw [MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul, smul_smul]
  simp

private theorem twist_laws : IsTwist twist := by
  refine ⟨?_,?_,?_⟩
  · change sign (𝟙_ C) • 𝟙 _ = _
    simp [sign, dim_unit]
  · intro X Y
    rw [SymmetricCategory.symmetry, Category.comp_id]
    change sign (X ⊗ Y) • 𝟙 _ = (sign X • 𝟙 X) ⊗ₘ (sign Y • 𝟙 Y)
    rw [tensor_smul]
    by_cases hx : dim X = 0
    · have h : dim (X ⊗ Y) = 0 := by simp [dim_tensor, hx]
      have : Subsingleton (↑(X ⊗ Y) : Type) := Module.finrank_zero_iff.mp h
      exact FGModuleCat.hom_ext (LinearMap.ext (fun x => Subsingleton.elim _ _))
    by_cases hy : dim Y = 0
    · have h : dim (X ⊗ Y) = 0 := by simp [dim_tensor, hy]
      have : Subsingleton (↑(X ⊗ Y) : Type) := Module.finrank_zero_iff.mp h
      exact FGModuleCat.hom_ext (LinearMap.ext (fun x => Subsingleton.elim _ _))
    · simp [sign, dim_tensor, Nat.factorization_mul hx hy, Finsupp.add_apply, pow_add]
  · intro X
    change sign (HasRightDual.rightDual X) • 𝟙 _ = rightAdjointMate (sign X • 𝟙 X)
    rw [mate_smul]
    simp [sign, dim_dual]

end OMA.Twist447433

open OMA.Twist447433

theorem OMA.solution : type_of% @OMA.S_mo_447433.main := by
  intro h
  let X : C := FGModuleCat.of ℚ ℚ
  let Y : C := FGModuleCat.of ℚ (Fin 2 → ℚ)
  let φ : X ⟶ Y := FGModuleCat.ofHom ((LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight (fun _ : Fin 2 => (1 : ℚ)))
  have hx : dim X = 1 := Module.finrank_self ℚ
  have hy : dim Y = 2 := by
    change Module.finrank ℚ (Fin 2 → ℚ) = 2
    simp [Module.finrank_fintype_fun_eq_card]
  have hsx : sign X = 1 := by simp [sign, hx]
  have hsy : sign Y = -1 := by simp [sign, hy, Nat.prime_two.factorization_self]
  have hn := h C twist twist_laws X Y φ
  change φ ≫ (sign Y • 𝟙 Y) = (sign X • 𝟙 X) ≫ φ at hn
  rw [hsy,hsx,Linear.comp_smul,Linear.smul_comp] at hn
  simp only [Category.comp_id, Category.id_comp, one_smul] at hn
  have bad := congrArg (fun f : X ⟶ Y => f.hom.hom (1 : ℚ) (0 : Fin 2)) hn
  change ((-1 : ℚ) • φ.hom).hom (1 : ℚ) (0 : Fin 2) = φ.hom.hom 1 0 at bad
  rw [ModuleCat.hom_smul] at bad
  rw [LinearMap.smul_apply, Pi.smul_apply] at bad
  change (-1 : ℚ) * φ.hom.hom 1 0 = φ.hom.hom 1 0 at bad
  have eval : φ.hom.hom 1 0 = 1 := by
    change ((LinearMap.id : ℚ →ₗ[ℚ] ℚ).smulRight (fun _ : Fin 2 => (1 : ℚ))) 1 0 = 1
    simp [LinearMap.smulRight_apply]
  rw [eval] at bad
  norm_num at bad
