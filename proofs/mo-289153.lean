import OMAStatements.S_mo_289153
import Mathlib

namespace OMA.P_mo_289153
open Polynomial Matrix
variable {F : Type} [Field F]

/-- Step B (monic case). -/
lemma cyclic_functional_monic (g : F[X]) (hg : g.Monic) :
    ∃ ℓ : AdjoinRoot g →ₗ[F] F,
      ∀ u : AdjoinRoot g, (∀ v, ℓ (u * v) = 0) → u = 0 := by
  refine ⟨(lcoeff F (g.natDegree - 1)).comp (AdjoinRoot.modByMonicHom hg), ?_⟩
  intro u hu
  by_contra hne
  set r : F[X] := AdjoinRoot.modByMonicHom hg u with hr
  have hur : AdjoinRoot.mk g r = u := AdjoinRoot.mk_leftInverse hg u
  have hr0 : r ≠ 0 := by
    intro h
    apply hne
    rw [← hur, h, map_zero]
  have hdeg : r.degree < g.degree := by
    obtain ⟨p, hp⟩ := AdjoinRoot.mk_surjective u
    rw [hr, ← hp, AdjoinRoot.modByMonicHom_mk]
    exact degree_modByMonic_lt p hg
  have hnat : r.natDegree < g.natDegree := natDegree_lt_natDegree hr0 hdeg
  have key := hu (AdjoinRoot.mk g (X ^ (g.natDegree - 1 - r.natDegree)))
  rw [← hur, ← map_mul] at key
  simp only [LinearMap.comp_apply, AdjoinRoot.modByMonicHom_mk, lcoeff_apply] at key
  have hdeg2 : (r * X ^ (g.natDegree - 1 - r.natDegree)).degree < g.degree := by
    rw [degree_mul, degree_X_pow, degree_eq_natDegree hr0, degree_eq_natDegree hg.ne_zero]
    norm_cast
    omega
  rw [(modByMonic_eq_self_iff hg).2 hdeg2, coeff_mul_X_pow'] at key
  have h1 : g.natDegree - 1 - r.natDegree ≤ g.natDegree - 1 := by omega
  rw [if_pos h1] at key
  have h2 : g.natDegree - 1 - (g.natDegree - 1 - r.natDegree) = r.natDegree := by omega
  rw [h2] at key
  exact hr0 (leadingCoeff_eq_zero.1 key)

/-- Step C1: form on one cyclic summand. -/
lemma quot_form (g : F[X]) (hg : g ≠ 0) :
    ∃ L : (F[X] ⧸ Submodule.span F[X] {g}) →ₗ[F] (F[X] ⧸ Submodule.span F[X] {g}) →ₗ[F] F,
      (∀ u, (∀ v, L u v = 0) → u = 0) ∧ ∀ u v, L ((X : F[X]) • u) v = L u ((X : F[X]) • v) := by
  have hmon : (g * C g.leadingCoeff⁻¹).Monic := monic_mul_leadingCoeff_inv hg
  have hs : Submodule.span F[X] {g} = Submodule.span F[X] {g * C g.leadingCoeff⁻¹} := by
    have hu : IsUnit (C g.leadingCoeff⁻¹ : F[X]) :=
      isUnit_C.2 (isUnit_iff_ne_zero.2 (inv_ne_zero (leadingCoeff_ne_zero.2 hg)))
    exact (Ideal.span_singleton_mul_right_unit hu g).symm
  rw [hs]
  generalize g * C g.leadingCoeff⁻¹ = h at hmon
  obtain ⟨ℓ, hℓ⟩ := cyclic_functional_monic h hmon
  let T := F[X] ⧸ Submodule.span F[X] {h}
  let toA : T → AdjoinRoot h := fun u => u
  have toA_add : ∀ u v : T, toA (u + v) = toA u + toA v := fun _ _ => rfl
  have toA_smul : ∀ (c : F) (u : T), toA (c • u) = c • toA u := by
    intro c u
    induction u using Submodule.Quotient.induction_on with
    | _ a => rfl
  have toA_X : ∀ u : T, toA ((X : F[X]) • u) = AdjoinRoot.mk h X * toA u := by
    intro u
    induction u using Submodule.Quotient.induction_on with
    | _ a => rfl
  refine ⟨LinearMap.mk₂ F (fun u v : T => ℓ (toA u * toA v)) ?_ ?_ ?_ ?_, ?_, ?_⟩
  · intro u u' v; simp only [toA_add, add_mul, map_add]
  · intro c u v; simp only [toA_smul, smul_mul_assoc, map_smul]
  · intro u v v'; simp only [toA_add, mul_add, map_add]
  · intro c u v; simp only [toA_smul, mul_smul_comm, map_smul]
  · intro u hu
    have : toA u = 0 := hℓ (toA u) (fun v => hu v)
    exact this
  · intro u v
    simp only [LinearMap.mk₂_apply, toA_X]
    congr 1
    ring

lemma exists_form {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (φ : V →ₗ[F] V) :
    ∃ B : V →ₗ[F] V →ₗ[F] F,
      (∀ u, (∀ v, B u v = 0) → u = 0) ∧ ∀ u v, B (φ u) v = B u (φ v) := by
  have htors : Module.IsTorsion F[X] (Module.AEval' φ) :=
    Module.AEval.isTorsion_of_finiteDimensional F V φ
  obtain ⟨ι, _, p, hp, e, ⟨E⟩⟩ := Module.equiv_directSum_of_isTorsion htors
  have hL := fun i => quot_form (p i ^ e i) (pow_ne_zero _ (hp i).ne_zero)
  choose L hLnd hLX using hL
  classical
  let c : ∀ i, V →ₗ[F] (F[X] ⧸ Submodule.span F[X] {p i ^ e i}) := fun i =>
    ((DirectSum.component F[X] ι (fun i => F[X] ⧸ Submodule.span F[X] {p i ^ e i}) i).restrictScalars F).comp
      ((E.toLinearMap.restrictScalars F).comp (Module.AEval'.of φ).toLinearMap)
  have hc : ∀ i u, c i u = (E (Module.AEval'.of φ u)) i := fun i u => rfl
  have hcφ : ∀ i u, c i (φ u) = (X : F[X]) • c i u := by
    intro i u
    rw [hc, hc, ← Module.AEval'.X_smul_of, map_smul]
    rfl
  refine ⟨∑ i, (L i).compl₁₂ (c i) (c i), ?_, ?_⟩
  · intro u hu
    have hEu : E (Module.AEval'.of φ u) = 0 := by
      refine DFinsupp.ext fun i => ?_
      apply hLnd i
      intro w
      have h1 := hu ((Module.AEval'.of φ).symm (E.symm (DirectSum.lof F[X] ι _ i w)))
      simp only [LinearMap.sum_apply, LinearMap.compl₁₂_apply, hc,
        LinearEquiv.apply_symm_apply] at h1
      rw [Finset.sum_eq_single i] at h1
      · rw [DirectSum.lof_apply] at h1
        exact h1
      · intro j _ hji
        have : (DirectSum.lof F[X] ι (fun i => F[X] ⧸ Submodule.span F[X] {p i ^ e i}) i w) j = 0 :=
          DirectSum.of_eq_of_ne _ _ _ hji
        rw [this, map_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    have h2 : Module.AEval'.of φ u = 0 := E.map_eq_zero_iff.1 hEu
    exact (Module.AEval'.of φ).map_eq_zero_iff.1 h2
  · intro u v
    simp only [LinearMap.sum_apply, LinearMap.compl₁₂_apply, hcφ, hLX]

/-- Step D: from the form to the matrix statement. -/
theorem main' (n : ℕ) (A : Matrix (Fin n) (Fin n) F) :
    ∃ P : Matrix (Fin n) (Fin n) F, IsUnit P ∧ A = P * Aᵀ * P⁻¹ := by
  obtain ⟨B, hB, hsa⟩ := exists_form (Matrix.toLin' A)
  set S : Matrix (Fin n) (Fin n) F := LinearMap.toMatrix₂' F B with hS
  have hBS : ∀ u v, B u v = u ⬝ᵥ S *ᵥ v := by
    intro u v
    have h : B = Matrix.toLinearMap₂' F S := by simp [hS]
    rw [h, Matrix.toLinearMap₂'_apply']
  have hSA : Aᵀ * S = S * A := by
    apply (Matrix.toLinearMap₂' F (S₁ := F) (S₂ := F) (N₂ := F) (n := Fin n) (m := Fin n)).injective
    refine LinearMap.ext fun u => LinearMap.ext fun v => ?_
    rw [Matrix.toLinearMap₂'_apply', Matrix.toLinearMap₂'_apply']
    have h := hsa u v
    rw [hBS, hBS, Matrix.toLin'_apply, Matrix.toLin'_apply] at h
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec u Aᵀ,
      Matrix.vecMul_transpose]
    exact h
  have hunit : IsUnit S := by
    rw [← Matrix.vecMul_injective_iff_isUnit]
    intro u w huw
    have huw' : u ᵥ* S = w ᵥ* S := huw
    have h0 : u - w = 0 := by
      apply hB
      intro v
      rw [hBS, Matrix.dotProduct_mulVec, Matrix.sub_vecMul, huw', sub_self, zero_dotProduct]
    exact sub_eq_zero.1 h0
  have hdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).1 hunit
  refine ⟨S⁻¹, ?_, ?_⟩
  · exact (Matrix.isUnit_nonsing_inv_iff).2 hunit
  · rw [Matrix.nonsing_inv_nonsing_inv S hdet, Matrix.mul_assoc, hSA, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul S hdet, Matrix.one_mul]

end OMA.P_mo_289153

theorem OMA.solution : type_of% @OMA.S_mo_289153.main := by
  intro n M
  obtain ⟨Q, hQ, hM⟩ := OMA.P_mo_289153.main' n M
  have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).1 hQ
  refine ⟨Q⁻¹, (Matrix.isUnit_nonsing_inv_iff).2 hQ, ?_⟩
  rw [Matrix.nonsing_inv_nonsing_inv Q hdet]
  conv_lhs => rw [hM]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul Q hdet, Matrix.one_mul,
    Matrix.mul_assoc, Matrix.nonsing_inv_mul Q hdet, Matrix.mul_one]
