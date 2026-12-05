import OMAStatements.S_mo_252867

namespace OMA.S_mo_252867

open scoped Matrix.Norms.L2Operator

private theorem joined_one_of_finite_spectrum {A : Type*} [CStarAlgebra A] (u : unitary A)
    (hfin : (spectrum ℂ (u : A)).Finite) : Joined (1 : unitary A) u := by
  have harg : ContinuousOn Complex.arg (spectrum ℂ (u : A)) :=
    hfin.continuousOn _
  have hend : selfAdjoint.expUnitary (Unitary.argSelfAdjoint u) = u := by
    apply Subtype.ext
    rw [selfAdjoint.expUnitary_coe, Unitary.argSelfAdjoint_coe,
      ← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ), ← cfc_comp_smul .., ← cfc_comp' ..]
    conv_rhs => rw [← cfc_id' ℂ (u : A)]
    apply cfc_congr
    intro z hz
    have hz₁ : ‖z‖ = 1 := spectrum.norm_eq_one_of_unitary u.2 hz
    have hlog : Complex.I * z.arg = Complex.log z :=
      Complex.ext (by simp [Complex.log_re, hz₁]) (by simp [Complex.log_im])
    have hz₀ : z ≠ 0 := by
      intro hz₀
      simp [hz₀] at hz₁
    simpa [← Complex.exp_eq_exp_ℂ, hlog] using Complex.exp_log hz₀
  rw [← hend]
  exact selfAdjoint.joined_one_expUnitary _

variable (G : Type*) [Group G] [Fintype G] [DecidableEq G]

private noncomputable def shearUnitary : unitary (Target G) :=
  ⟨⟨(shear G).permMatrix ℂ, by
    intro g i j
    simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_some]
    have h (i : G × G) : shear G (blockRight G g i) = blockRight G g (shear G i) := by
      exact Prod.ext rfl (mul_assoc i.1 i.2 g).symm
    simp only [h i, (blockRight G g).injective.eq_iff]⟩, by
    rw [Unitary.mem_iff]
    constructor <;> apply Subtype.ext
    · change (star ((shear G).permMatrix ℂ)) * (shear G).permMatrix ℂ = 1
      simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
        ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]
    · change (shear G).permMatrix ℂ * (star ((shear G).permMatrix ℂ)) = 1
      simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
        ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]⟩

private theorem shearUnitary_conj (A : Source G) :
    Unitary.conjStarAlgAut ℂ (Target G) (shearUnitary G) (beta G A) = alpha G A := by
  apply Subtype.ext
  change ((shear G).permMatrix ℂ * (beta G A).val) *
    star ((shear G).permMatrix ℂ) = (beta G A).val.submatrix (shear G) (shear G)
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix]
  change ((shear G).toPEquiv.toMatrix * (beta G A).val) *
    (shear G).symm.toPEquiv.toMatrix = (beta G A).val.submatrix (shear G) (shear G)
  rw [PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul]
  rfl

private theorem shearUnitary_joined : Joined (shearUnitary G) (1 : unitary (Target G)) := by
  let _ : IsClosed (Target G : Set (Matrix (G × G) (G × G) ℂ)) :=
    (Target G).toSubalgebra.toSubmodule.closed_of_finiteDimensional
  apply Joined.symm
  apply joined_one_of_finite_spectrum
  rw [StarSubalgebra.spectrum_eq (Target G)]
  exact Matrix.finite_spectrum _

end OMA.S_mo_252867

open OMA.S_mo_252867 in
open scoped Matrix.Norms.L2Operator in
theorem OMA.solution : type_of% @OMA.S_mo_252867.main := by
  intro G _ _ _
  obtain ⟨γ⟩ := shearUnitary_joined G
  let H (t : unitInterval) : Source G →⋆ₙₐ[ℂ] Target G :=
    ((Unitary.conjStarAlgAut ℂ (Target G) (γ t)).toNonUnitalStarAlgHom).comp (beta G)
  have h₀ : H 0 = alpha G := by
    apply NonUnitalStarAlgHom.ext
    intro A
    change Unitary.conjStarAlgAut ℂ (Target G) (γ 0) (beta G A) = alpha G A
    rw [γ.source, shearUnitary_conj]
  have h₁ : H 1 = beta G := by
    apply NonUnitalStarAlgHom.ext
    intro A
    change Unitary.conjStarAlgAut ℂ (Target G) (γ 1) (beta G A) = beta G A
    rw [γ.target]
    simp
  have hc (A : Source G) : Continuous (fun t => H t A) := by
    change Continuous (fun t : unitInterval =>
      (γ t : Target G) * beta G A * star (γ t : Target G))
    have hγ : Continuous (fun t : unitInterval => (γ t : Target G)) :=
      continuous_subtype_val.comp γ.continuous
    exact (hγ.mul continuous_const).mul hγ.star
  refine ⟨⟨H, h₀, h₁, hc⟩, ?_⟩
  have hp : IsStarProjection (1 : Source G) := by simp
  exact ⟨1, hp, (fun t => H t 1), hc 1, congrFun (congrArg DFunLike.coe h₀) 1,
    congrFun (congrArg DFunLike.coe h₁) 1, fun t => hp.map (H t)⟩
