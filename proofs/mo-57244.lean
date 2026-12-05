import OMAStatements.S_mo_57244

open OMA.S_mo_57244
namespace Westbury

private theorem tensor_one (k r : ℕ) : tensorMatrix (k:=k) r 1=1 := by
  classical
  ext I J
  by_cases he : I=J
  · subst J
    simp [tensorMatrix]
  · obtain ⟨t,ht⟩ : ∃ t, I t≠J t := Function.ne_iff.mp he
    rw [Matrix.one_apply_ne he]
    apply Finset.prod_eq_zero (Finset.mem_univ t)
    simp [ht]

private theorem tensor_mul {k : ℕ} (r : ℕ) (A B : Matrix (Fin (2^k)) (Fin (2^k)) ℂ) :
    tensorMatrix r (A*B) = tensorMatrix r A * tensorMatrix r B := by
  classical
  ext I J
  simp only [tensorMatrix, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

private theorem tensor_star {k : ℕ} (r : ℕ) (A : Matrix (Fin (2^k)) (Fin (2^k)) ℂ) :
    tensorMatrix r (star A) = star (tensorMatrix r A) := by
  ext I J
  simp [tensorMatrix]

private noncomputable def isometry {k : ℕ} (r : ℕ) (S : SpinorModel k) (g : Spin k) :
    Tensors k r ≃ₗᵢ[ℂ] Tensors k r := by
  let A := S (g : CliffordAlgebra (form k))
  have hu : A ∈ unitary (Matrix (Fin (2^k)) (Fin (2^k)) ℂ) := by
    constructor
    · dsimp [A]
      rw [←map_star,←map_mul,spinGroup.star_mul_self_of_mem g.property,map_one]
    · dsimp [A]
      rw [←map_star,←map_mul,spinGroup.mul_star_self_of_mem g.property,map_one]
  let B := tensorMatrix r A
  have hB : B ∈ unitary (Matrix (Index k r) (Index k r) ℂ) := by
    constructor
    · change star (tensorMatrix r A)*tensorMatrix r A=1
      rw [←tensor_star,←tensor_mul, hu.1,tensor_one]
    · change tensorMatrix r A*star (tensorMatrix r A)=1
      rw [←tensor_star,←tensor_mul, hu.2,tensor_one]
  let E := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Index k r)
  let D : unitary (Tensors k r →L[ℂ] Tensors k r) :=
    ⟨E B, by
      constructor
      · rw [←map_star, ←map_mul, hB.1, map_one]
      · rw [←map_star, ←map_mul, hB.2, map_one]⟩
  exact Unitary.linearIsometryEquiv D

private theorem fixed_apply {k r : ℕ} {S : SpinorModel k} (g : Spin k)
    (x : fixedTensors r S) : tensorOp r S g x.val=x.val := by
  have h := (iInf_le (fun a : Spin k => LinearMap.ker ((tensorOp r S a).toLinearMap - LinearMap.id)) g) x.property
  exact sub_eq_zero.mp (show tensorOp r S g x.val-x.val=0 from h)

private theorem extend_fixed (k r : ℕ) (S : SpinorModel k)
    (σ : Sp r →* (fixedTensors r S ≃ₗ[ℂ] fixedTensors r S)) :
    ∃ τ : Sp r →* (Tensors k r ≃ₗ[ℂ] Tensors k r),
      (∀ h (v : fixedTensors r S), τ h (v : Tensors k r) = (σ h v : Tensors k r)) ∧
      CommutesWithSpin S τ := by
  let K := fixedTensors r S
  let E := K.prodEquivOfIsCompl Kᗮ K.isCompl_orthogonal
  let τ : Sp r →* (Tensors k r ≃ₗ[ℂ] Tensors k r) :=
    { toFun := fun h => (E.symm.trans ((σ h).prodCongr (LinearEquiv.refl ℂ Kᗮ))).trans E
      map_one' := by
        ext x
        obtain ⟨⟨w,y⟩,rfl⟩ := E.surjective x
        simp only [map_one,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
        rfl
      map_mul' := by
        intro a b
        ext x
        obtain ⟨⟨w,y⟩,rfl⟩ := E.surjective x
        simp only [map_mul,LinearEquiv.mul_apply,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
        rfl }
  have he (w : K) (y : Kᗮ) : E (w,y) = (w : Tensors k r)+y := rfl
  have run (h : Sp r) (w : K) (y : Kᗮ) : τ h (E (w,y))=E (σ h w,y) := by
    simp only [τ, MonoidHom.coe_mk, OneHom.coe_mk, LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
    rfl
  refine ⟨τ,?_,?_⟩
  · intro h w
    simpa [he] using run h w 0
  · intro h g x
    obtain ⟨⟨w,y⟩,rfl⟩ := E.surjective x
    let U := Westbury.isometry r S g
    have hu (z : Tensors k r) : U z=tensorOp r S g z := rfl
    have ho : U (y : Tensors k r) ∈ Kᗮ := by
      apply (K.mem_orthogonal _).2
      intro z hz
      have hfix : U z=z := (hu z).trans (Westbury.fixed_apply g ⟨z,hz⟩)
      rw [←hfix]
      exact (U.inner_map_map _ _).trans ((K.mem_orthogonal _).1 y.property z hz)
    let y' : Kᗮ := ⟨U y,ho⟩
    have hg (a : K) : tensorOp r S g (E (a,y))=E (a,y') := by
      rw [he, map_add, Westbury.fixed_apply, he]
      rfl
    rw [hg,run,run,hg]

end Westbury

theorem OMA.solution : type_of% @OMA.S_mo_57244.main := by
  intro k r S
  constructor
  · obtain ⟨τ,_,hc⟩ := Westbury.extend_fixed k r S 1
    exact ⟨τ,hc⟩
  · intro W _ _ _ σ hd
    let e := LinearEquiv.ofFinrankEq W (fixedTensors r S) hd
    let action : Sp r →* (fixedTensors r S ≃ₗ[ℂ] fixedTensors r S) :=
      { toFun := fun h => (e.symm.trans (σ h)).trans e
        map_one' := by ext x; simp
        map_mul' := by intro a b; ext x; simp }
    obtain ⟨τ,ht,hc⟩ := Westbury.extend_fixed k r S action
    refine ⟨e,τ,hc,?_⟩
    intro h w
    simpa [action] using ht h (e w)
