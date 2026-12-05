import OMAStatements.S_mo_285676


namespace D8Dirac
open scoped BigOperators
abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)
noncomputable def e (n : ℕ) := EuclideanSpace.basisFun (Fin n) ℝ

lemma repr (n : ℕ) (v : V n) : ∑ j : Fin n, v j • e n j=v := by
  simpa only [e,EuclideanSpace.basisFun_repr] using (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v

lemma coeff {n : ℕ} (q : V n ≃ₗᵢ[ℝ] V n) (i j : Fin n) :
    (q.symm (e n i)) j=(q (e n j)) i := by
  have hh := q.inner_map_map (e n j) (q.symm (e n i))
  simpa only [LinearIsometryEquiv.apply_symm_apply,e,EuclideanSpace.inner_basisFun_real,
    EuclideanSpace.basisFun_inner] using hh.symm

lemma contraction {n : ℕ} {W : Type*} [AddCommGroup W] [Module ℝ W]
    (q : V n ≃ₗᵢ[ℝ] V n) (c : V n →ₗ[ℝ] Module.End ℝ W) (L : V n →ₗ[ℝ] W) :
    (∑ i : Fin n, c (q.symm (e n i)) (L (q.symm (e n i)))) =
      ∑ j : Fin n, c (e n j) (L (e n j)) := by
  classical
  have hc (v : V n) : c v=∑ j : Fin n, v j • c (e n j) := by
    conv_lhs => rw [← repr n v]
    simp only [map_sum,map_smul]
  have hi (j : Fin n) : (∑ i : Fin n, (q (e n j)) i • q.symm (e n i))=e n j := by
    calc
      _ = q.symm (∑ i : Fin n, (q (e n j)) i • e n i) := by
        simp only [map_sum,map_smul]
      _ = q.symm (q (e n j)) := by rw [repr]
      _ = e n j := q.symm_apply_apply _
  calc
    _ = ∑ i : Fin n, ∑ j : Fin n, (q (e n j)) i • c (e n j) (L (q.symm (e n i))) := by
      apply Finset.sum_congr rfl
      intro i hmem
      rw [hc]
      simp only [LinearMap.sum_apply,LinearMap.smul_apply,coeff]
    _ = ∑ j : Fin n, ∑ i : Fin n, (q (e n j)) i • c (e n j) (L (q.symm (e n i))) := by
      rw [Finset.sum_comm]
    _ = ∑ j : Fin n, c (e n j) (L (∑ i : Fin n, (q (e n j)) i • q.symm (e n i))) := by
      simp only [map_sum,map_smul]
    _ = _ := by simp_rw [hi]

end D8Dirac

namespace D8Dirac
open OMA.S_mo_285676

lemma full (n : ℕ) (ρ : Representation n) (g : spinGroup (euclideanQuadratic n))
    (q : Base n ≃ₗᵢ[ℝ] Base n)
    (h : ∀ v : Base n, CliffordAlgebra.ι (euclideanQuadratic n) (q v) * (g : CliffordAlgebra _) =
      (g : CliffordAlgebra _) * CliffordAlgebra.ι (euclideanQuadratic n) v)
    (f : Base n → Spinors n) (hf : ContDiff ℝ ⊤ f) (x : Base n) :
      dirac ρ (fun y => ρ (g : CliffordAlgebra _) (f (q.symm y))) x =
        ρ (g : CliffordAlgebra _) (dirac ρ f (q.symm x)) := by
  let C : Base n →ₗ[ℝ] Module.End ℝ (Spinors n) := {
    toFun := fun v => (ρ (CliffordAlgebra.ι (euclideanQuadratic n) v)).restrictScalars ℝ
    map_add' := by
      intro v w
      apply LinearMap.ext
      intro z
      simp only [map_add,LinearMap.restrictScalars_apply,LinearMap.add_apply]
    map_smul' := by
      intro a v
      apply LinearMap.ext
      intro z
      simp only [map_smul,LinearMap.restrictScalars_apply,LinearMap.smul_apply,RingHom.id_apply] }
  let R : Spinors n →L[ℝ] Spinors n :=
    (LinearMap.toContinuousLinearMap (ρ (g : CliffordAlgebra _))).restrictScalars ℝ
  let L := fderiv ℝ f (q.symm x)
  have hfd : DifferentiableAt ℝ f (q.symm x) := (hf.differentiable (by norm_num)) _
  have hq := q.symm.toContinuousLinearEquiv.hasFDerivAt (x := x)
  have hd := (R.hasFDerivAt.comp x (hfd.hasFDerivAt.comp x hq)).fderiv
  have hs (i : Fin n) (z : Spinors n) : C (e n i) (R z)=R (C (q.symm (e n i)) z) := by
    have hh := congrArg (fun a : CliffordAlgebra (euclideanQuadratic n) => ρ a z) (h (q.symm (e n i)))
    change ρ (CliffordAlgebra.ι (euclideanQuadratic n) (e n i)) (ρ (g : CliffordAlgebra _) z) =
      ρ (g : CliffordAlgebra _) (ρ (CliffordAlgebra.ι (euclideanQuadratic n) (q.symm (e n i))) z)
    simpa only [LinearIsometryEquiv.apply_symm_apply,map_mul,Module.End.mul_apply] using hh
  change (∑ i : Fin n, C (e n i) (fderiv ℝ (fun y => R (f (q.symm y))) x (e n i))) =
    R (∑ i : Fin n, C (e n i) (L (e n i)))
  simp only [Function.comp_def] at hd
  rw [hd]
  simp only [ContinuousLinearMap.comp_apply]
  simp_rw [hs]
  rw [← map_sum]
  congr 1
  exact contraction q C L.toLinearMap

end D8Dirac

theorem OMA.solution : type_of% @OMA.S_mo_285676.main := by
  exact D8Dirac.full
