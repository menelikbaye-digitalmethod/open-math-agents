import OMAStatements.S_mo_280610
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_280610.main) := by
  intro h
  have hanti : Antitone (![1, 0, 0] : Fin 3 → ℕ) := by
    unfold Antitone; decide
  have hlast : (![1, 0, 0] : Fin 3 → ℕ) (Fin.last 2) = 0 := by simp
  have hgcd : Finset.univ.gcd (OMA.S_mo_280610.exponent (![1, 0, 0] : Fin 3 → ℕ)) = 1 := by
    unfold OMA.S_mo_280610.exponent
    decide
  have hpi := Real.pi_pos
  have hθ : ∀ j, (![0, 2 * Real.pi / 3, 4 * Real.pi / 3] : Fin 3 → ℝ) j ∈ Set.Icc 0 (2 * Real.pi) := by
    intro j
    fin_cases j <;> simp [Set.mem_Icc] <;> (try constructor) <;> linarith
  have key := h 2 _ hanti hlast hgcd _ hθ
  have hL : OMA.S_mo_280610.schur (![1, 0, 0] : Fin 3 → ℕ)
      (fun j => Complex.exp (((![0, 2 * Real.pi / 3, 4 * Real.pi / 3] : Fin 3 → ℝ) j : ℂ) * Complex.I)) = 0 := by
    have hdet : ∀ (k : ℕ) (hk : k = 1) (M : Matrix (Fin k) (Fin k) ℂ),
        M.det = M ⟨0, by omega⟩ ⟨0, by omega⟩ := by
      intro k hk; subst hk; intro M; simp [Matrix.det_unique]
    refine (hdet (![1, 0, 0] 0) rfl _).trans ?_
    have hc : (Finset.univ.filter fun x : Fin 3 => 0 < (![1, 0, 0] : Fin 3 → ℕ) x).card = 1 := by
      decide
    simp only [OMA.S_mo_280610.elementary, OMA.S_mo_280610.columnHeight]
    simp [hc, Finset.powersetCard_one, Fin.sum_univ_three]
    have hprim := (Complex.isPrimitiveRoot_exp 3 (by norm_num)).geom_sum_eq_zero (by norm_num)
    have e1 : Complex.exp (2 * Real.pi / 3 * Complex.I) ^ 2
        = Complex.exp (4 * Real.pi / 3 * Complex.I) := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have e2 : Complex.exp (2 * Real.pi * Complex.I / 3)
        = Complex.exp (2 * Real.pi / 3 * Complex.I) := by
      congr 1; ring
    simp [Finset.sum_range_succ, e2] at hprim
    rw [← e1]; exact hprim
  obtain ⟨i, hi, hk⟩ := key.1 hL
  fin_cases i
  · have h0 := hk 0
    simp [OMA.S_mo_280610.exponent] at h0
    linarith
  · simp at hi
  · simp at hi
