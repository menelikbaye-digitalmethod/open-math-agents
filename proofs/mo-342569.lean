import OMAStatements.S_mo_342569

open OMA.S_mo_342569
open scoped Matrix BigOperators

private theorem mulVec_mono {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : Nonnegative M) {x y : Fin n → ℝ} (h : x ≤ y) : M *ᵥ x ≤ M *ᵥ y := by
  intro i
  change (∑ j : Fin n, M i j * x j) ≤ ∑ j : Fin n, M i j * y j
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hM i j)

private theorem basis_nonneg {n : ℕ} (j : Fin n) : (0 : Fin n → ℝ) ≤ Pi.single j 1 := by
  intro i
  by_cases h : i = j <;> simp [h]

private theorem residual_solve {m b : ℕ} (A W B : Matrix (Fin m) (Fin m) ℝ)
    (C : Matrix (Fin m) (Fin b) ℝ) (hAW : A * W = 1)
    (p r : Fin m → ℝ) (g : Fin b → ℝ) :
    stepResidual A B C p (W *ᵥ (r + B *ᵥ p + C *ᵥ g)) g = r := by
  unfold stepResidual
  rw [Matrix.mulVec_mulVec, hAW, Matrix.one_mulVec]
  abel

private theorem solve_residual {m b : ℕ} (A W B : Matrix (Fin m) (Fin m) ℝ)
    (C : Matrix (Fin m) (Fin b) ℝ) (hWA : W * A = 1)
    (p q : Fin m → ℝ) (g : Fin b → ℝ) :
    q = W *ᵥ stepResidual A B C p q g + (W * B) *ᵥ p + (W * C) *ᵥ g := by
  rw [← Matrix.mulVec_mulVec p W B, ← Matrix.mulVec_mulVec g W C,
    ← Matrix.mulVec_add, ← Matrix.mulVec_add]
  have h : stepResidual A B C p q g + B *ᵥ p + C *ᵥ g = A *ᵥ q := by
    unfold stepResidual
    abel
  rw [h, Matrix.mulVec_mulVec, hWA, Matrix.one_mulVec]

private theorem step_criterion (m b : ℕ) (A W B : Matrix (Fin m) (Fin m) ℝ)
    (C : Matrix (Fin m) (Fin b) ℝ) (hWA : W * A = 1) (hAW : A * W = 1) :
    StepCompares A B C ↔ Nonnegative W ∧ Nonnegative (W * B) ∧ Nonnegative (W * C) := by
  constructor
  · intro h
    have hpos (p r : Fin m → ℝ) (g : Fin b → ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r) (hg : 0 ≤ g) :
        0 ≤ W *ᵥ (r + B *ᵥ p + C *ᵥ g) := by
      apply h 0 p 0 (W *ᵥ (r + B *ᵥ p + C *ᵥ g)) 0 g hp hg
      rw [residual_solve A W B C hAW]
      simpa [stepResidual] using hr
    refine ⟨?_, ?_, ?_⟩
    · intro i j
      simpa using hpos 0 (Pi.single j 1) 0 le_rfl (basis_nonneg j) le_rfl i
    · intro i j
      have h' := hpos (Pi.single j 1) 0 0 (basis_nonneg j) le_rfl le_rfl
      rw [zero_add, Matrix.mulVec_zero, add_zero, Matrix.mulVec_mulVec] at h'
      simpa using h' i
    · intro i j
      have h' := hpos 0 0 (Pi.single j 1) le_rfl le_rfl (basis_nonneg j)
      rw [Matrix.mulVec_zero, add_zero, zero_add, Matrix.mulVec_mulVec] at h'
      simpa using h' i
  · rintro ⟨hW, hB, hC⟩ p p' q q' g g' hp hg hr
    calc
      q = W *ᵥ stepResidual A B C p q g + (W * B) *ᵥ p + (W * C) *ᵥ g :=
        solve_residual A W B C hWA p q g
      _ ≤ W *ᵥ stepResidual A B C p' q' g' + (W * B) *ᵥ p' + (W * C) *ᵥ g' :=
        add_le_add (add_le_add (mulVec_mono hW hr) (mulVec_mono hB hp)) (mulVec_mono hC hg)
      _ = q' := (solve_residual A W B C hWA p' q' g').symm

theorem OMA.solution : type_of% @OMA.S_mo_342569.main := by
  refine ⟨step_criterion, ?_, ?_⟩
  · intro m b A W B C u v g h hWA hAW hnonneg h0 hgh hr t
    induction t with
    | zero => exact h0
    | succ t ih =>
      exact (step_criterion m b (A t) (W t) (B t) (C t) (hWA t) (hAW t)).mpr
        (hnonneg t) _ _ _ _ _ _ ih (hgh t) (hr t)
  · let A : Matrix (Fin 1) (Fin 1) ℝ := -1
    have hAA : A * A = 1 := by simp [A]
    refine ⟨A, A, 0, 0, hAA, hAA, ?_⟩
    intro h
    have hnonneg := (step_criterion 1 1 A A 0 0 hAA hAA).mp h
    have h00 := hnonneg.1 0 0
    norm_num [A, Matrix.one_apply] at h00
