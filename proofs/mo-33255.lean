import OMAStatements.S_mo_33255

open Matrix Polynomial OMA.S_mo_33255

private def loadDiag (a b : ℝ) : M := diagonal ![(a : ℂ), (b : ℂ)]

private theorem diagonalSpectrum (a b : ℝ) :
    spectrum₂ (loadDiag a b) (max a b) (min a b) := by
  refine ⟨?_, le_trans (min_le_left _ _) (le_max_left _ _), ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [loadDiag, conjTranspose_apply, diagonal_apply]
  · rw [loadDiag, charpoly_diagonal, Fin.prod_univ_two]
    rcases le_total a b with hab | hba
    · simp [max_eq_right hab, min_eq_left hab, mul_comm]
    · simp [max_eq_left hba, min_eq_right hba]

private theorem schedule (m : ℕ) (w : Fin m → ℝ) (hw : ∀ j, 0 ≤ w j)
    (f : Fin m → Bool) :
    slice w (min (load w f false) (load w f true)) (max (load w f false) (load w f true)) := by
  let u := load w f false
  let v := load w f true
  let A := fun j => loadDiag (if f j = false then w j else 0) (if f j = true then w j else 0)
  refine ⟨A, loadDiag (-u) (-v), ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, loadDiag, u, v, load, Matrix.sum_apply, diagonal_apply, apply_ite]
  · intro j
    cases h : f j <;> simpa [A, h, hw j] using
      diagonalSpectrum (if f j = false then w j else 0) (if f j = true then w j else 0)
  · simpa [u, v, max_neg_neg, min_neg_neg] using diagonalSpectrum (-u) (-v)

private def triple : Fin 3 → M :=
  ![!![3,0;0,0], !![2,2;2,2], !![1,-2;-2,4]]

private theorem tripleSpectrum : ∀ i : Fin 3, spectrum₂ (triple i) (![3,4,5] i) 0 := by
  intro i
  fin_cases i <;> constructor
  all_goals first
    | (ext a b; fin_cases a <;> fin_cases b <;> norm_num [triple, conjTranspose_apply])
    | (constructor
       · norm_num
       · simp [triple, Matrix.charpoly_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two, map_ofNat] <;> ring)

theorem OMA.solution : type_of% @OMA.S_mo_33255.main := by
  refine ⟨schedule, ⟨triple, loadDiag (-6) (-6), ?_, tripleSpectrum, ?_⟩, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_three, triple, loadDiag, diagonal_apply, Matrix.cons_val_two]
  · simpa using diagonalSpectrum (-6) (-6)
  · intro f
    cases h₀ : f 0 <;> cases h₁ : f 1 <;> cases h₂ : f 2 <;>
      norm_num [load, Fin.sum_univ_three, h₀, h₁, h₂, Matrix.cons_val_two]
