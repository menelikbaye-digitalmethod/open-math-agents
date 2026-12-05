import OMAStatements.S_mo_244453
import Mathlib

namespace OMA.B244453

open OMA.S_mo_244453 Filter Topology
open scoped Matrix.Norms.Operator ContDiff

theorem entries (Y : Matrix (Fin 2) (Fin 2) ℝ)
    (h : ∀ C D : Matrix (Fin 2) (Fin 2) ℝ, Matrix.trace (C * D * Y) = Matrix.trace (D * C * Y))
    (htr : Matrix.trace Y = 0) : Y = 0 := by
  have h1 := h !![1, 0; 0, 0] !![0, 1; 0, 0]
  have h2 := h !![0, 0; 0, 1] !![0, 0; 1, 0]
  have h3 := h !![0, 1; 0, 0] !![0, 0; 1, 0]
  simp [Matrix.trace_fin_two, Fin.sum_univ_two, Matrix.vecMul, dotProduct] at h1 h2 h3
  rw [Matrix.trace_fin_two] at htr
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith

theorem no_form (form : SymplecticForm 1) :
    ¬ ∀ f g : Mat 1 → ℝ, Invariant f → Invariant g → Invariant (poissonBracket form f g) := by
  intro H
  let φ : Mat 1 →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (Matrix.traceLinearMap _ ℝ ℝ)
  have hφ : ∀ A : Mat 1, φ A = Matrix.trace A := fun A => rfl
  let X : Mat 1 → Mat 1 := fun A => ContinuousLinearMap.inverse (form.flat A) φ
  have hXeq : ∀ A, (form.equiv A).symm φ = X A := by
    intro A
    simp only [X]
    rw [show form.flat A = (form.equiv A).toContinuousLinearMap from
      (ContinuousLinearEquiv.coe_ofBijective _ _ _).symm, ContinuousLinearMap.inverse_equiv]
    rfl
  have hflatX : ∀ A, form.flat A (X A) = φ := by
    intro A
    rw [← hXeq]
    exact (form.equiv A).apply_symm_apply φ
  have hXc : ContinuousAt X 0 := by
    have h1 : ContinuousAt (fun A => ContinuousLinearMap.inverse (form.flat A)) 0 :=
      ContinuousAt.comp_of_eq (contDiffAt_map_inverse (n := 0) (form.equiv 0)).continuousAt
        form.smooth.continuous.continuousAt (ContinuousLinearEquiv.coe_ofBijective _ _ _).symm
    exact h1.clm_apply continuousAt_const
  -- the two invariant functions
  let g : Mat 1 → ℝ := fun A => φ A
  let f : Mat 1 → ℝ := fun A => φ (A * A)
  have hg : Invariant g := by
    refine ⟨φ.contDiff, fun A B => ?_⟩
    simp only [g, hφ]
    exact Matrix.trace_mul_comm A B
  have hf : Invariant f := by
    refine ⟨φ.contDiff.comp (contDiff_id.mul contDiff_id), fun A B => ?_⟩
    simp only [f, hφ]
    have e : A * B * (A * B) = (A * B * A) * B := by simp only [Matrix.mul_assoc]
    rw [e, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  have hfd : ∀ A Y : Mat 1, fderiv ℝ f A Y = φ (A * Y) + φ (Y * A) := by
    intro A Y
    have hd := (hasFDerivAt_id (𝕜 := ℝ) A).mul' (hasFDerivAt_id (𝕜 := ℝ) A)
    have hd3 : HasFDerivAt f _ A := φ.hasFDerivAt.comp A hd
    rw [hd3.fderiv]
    show φ (A * Y + Y * A) = _
    exact map_add φ _ _
  have hgd : ∀ A : Mat 1, fderiv ℝ g A = φ := fun A => φ.fderiv
  have hPB : ∀ A, poissonBracket form f g A = φ (A * X A) + φ (X A * A) := by
    intro A
    simp only [poissonBracket]
    erw [hgd A, hXeq A, hfd A]
  have hinv := (H f g hf hg).2
  have hlim : ∀ E : Mat 1, Tendsto (fun t : ℝ => φ (E * X (t • E))) (𝓝[≠] 0)
      (𝓝 (φ (E * X 0))) := by
    intro E
    have hc : ContinuousAt (fun t : ℝ => X (t • E)) 0 :=
      ContinuousAt.comp_of_eq hXc ((continuous_id.smul continuous_const).continuousAt)
        (by simp)
    have : ContinuousAt (fun t : ℝ => φ (E * X (t • E))) 0 :=
      φ.continuous.continuousAt.comp (continuousAt_const.mul hc)
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  have hrel : ∀ C D : Mat 1, φ (C * D * X 0) = φ (D * C * X 0) := by
    intro C D
    have heq : ∀ t : ℝ, t ≠ 0 → φ (C * D * X (t • (C * D))) = φ (D * C * X (t • (D * C))) := by
      intro t ht
      have h := hinv (t • C) D
      rw [smul_mul_assoc, mul_smul_comm, hPB, hPB] at h
      simp only [hφ, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul] at h
      have hc1 : Matrix.trace (X (t • (C * D)) * (C * D)) = Matrix.trace (C * D * X (t • (C * D))) :=
        Matrix.trace_mul_comm _ _
      have hc2 : Matrix.trace (X (t • (D * C)) * (D * C)) = Matrix.trace (D * C * X (t • (D * C))) :=
        Matrix.trace_mul_comm _ _
      rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
        smul_eq_mul, hc1, hc2] at h
      simp only [hφ]
      have h2 : t * (2 * Matrix.trace (C * D * X (t • (C * D)))) =
          t * (2 * Matrix.trace (D * C * X (t • (D * C)))) := by linarith
      have := mul_left_cancel₀ ht h2
      linarith
    have h1 := hlim (C * D)
    have h2 := hlim (D * C)
    have h1' : Tendsto (fun t : ℝ => φ (C * D * X (t • (D * C)) * 0 + C * D * X (t • (C * D))))
        (𝓝[≠] 0) (𝓝 (φ (C * D * X 0))) := by simpa using h1
    simp only [mul_zero, zero_add] at h1'
    exact tendsto_nhds_unique h1' (h2.congr' (eventually_nhdsWithin_of_forall
      fun t ht => (heq t ht).symm))
  -- consequences at zero
  have htr : φ (X 0) = 0 := by
    have := form.alternating 0 (X 0)
    rwa [hflatX] at this
  have hY := entries (X 0) (fun C D => by
    have := hrel C D
    simpa only [hφ] using this) (by simpa only [hφ] using htr)
  have h0 : φ = 0 := by
    rw [← hflatX 0]
    change form.flat 0 (X 0) = 0
    rw [show X 0 = 0 from hY, map_zero]
  have := congrArg (fun L : Mat 1 →L[ℝ] ℝ => L 1) h0
  simp only [hφ, zero_apply] at this
  rw [Matrix.trace_one] at this
  simp at this

end OMA.B244453

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_244453.main) := by
  intro H
  obtain ⟨form, hform⟩ := H 1 one_pos
  exact OMA.B244453.no_form form hform
