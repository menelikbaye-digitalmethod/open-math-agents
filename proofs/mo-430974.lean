import OMAStatements.S_mo_430974
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Eigenspace.Matrix

open scoped ComplexOrder
open Matrix Module.End Finset

private lemma ev_iff {n} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (μ : ℝ) :
    HasEigenvalue A.toLin' (μ : ℂ) ↔ μ ∈ Set.range hA.eigenvalues := by
  rw [hasEigenvalue_iff_mem_spectrum, spectrum_toLin']
  change algebraMap ℝ ℂ μ ∈ spectrum ℂ A ↔ _
  rw [spectrum.algebraMap_mem_iff, hA.spectrum_real_eq_range_eigenvalues]

private lemma gersh {n} (hn : 0 < n) {A : Matrix (Fin n) (Fin n) ℂ} {r μ : ℝ}
    (hd : ∀ i, A i i = 1) (ho : ∀ i j, i ≠ j → ‖A i j‖ ≤ r)
    (hμ : HasEigenvalue A.toLin' (μ : ℂ)) : 1 - ((n : ℝ) - 1) * r ≤ μ := by
  obtain ⟨i, hi⟩ := eigenvalue_mem_ball hμ
  rw [mem_closedBall_iff_norm', hd, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hi
  have hs : ∑ j ∈ univ.erase i, ‖A i j‖ ≤ ((n : ℝ) - 1) * r :=
    (sum_le_sum fun j hj => ho i j (ne_of_mem_erase hj).symm).trans_eq (by simp [card_erase_of_mem, Nat.cast_sub hn])
  linarith [(le_abs_self (1 - μ)).trans (hi.trans hs)]

theorem OMA.solution : type_of% @OMA.S_mo_430974.main := by
  classical
  refine fun n hn ε hε _ => ⟨fun A ⟨hp, hd, ho⟩ μ hμ => ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := (ev_iff hp.isHermitian μ).mp hμ
    exact max_le (hp.eigenvalues_nonneg i) (gersh hn hd ho hμ)
  · have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    let t := min ε (1 / ((n : ℝ) - 1))
    have ht0 : 0 ≤ t := le_min hε (div_nonneg zero_le_one (by linarith))
    have hsh : 1 - ((n : ℝ) - 1) * t = max 0 (1 - ((n : ℝ) - 1) * ε) := by
      rcases eq_or_lt_of_le hn' with he | hp
      · simp [← he]
      · rw [mul_min_of_nonneg _ _ (by linarith), mul_one_div_cancel (by linarith)]
        rcases le_total (((n : ℝ) - 1) * ε) 1 with h | h
        · rw [min_eq_left h, max_eq_right (by linarith)]
        · rw [min_eq_right h, sub_self, max_eq_left (by linarith)]
    let A : Matrix (Fin n) (Fin n) ℂ := fun i j => if i = j then 1 else -t
    have hd (i) : A i i = 1 := by simp [A]
    have ho (i j) (h : i ≠ j) : ‖A i j‖ ≤ t := by simp [A, h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
    have hH : A.IsHermitian := IsHermitian.ext fun i j => by by_cases h : i = j <;> simp [A, h, eq_comm]
    refine ⟨A, ⟨hH.posSemidef_iff_eigenvalues_nonneg.2 fun i =>
        (le_max_left 0 _).trans (hsh ▸ gersh hn hd ho ((ev_iff hH _).2 ⟨i, rfl⟩)),
      hd, fun i j h => (ho i j h).trans (min_le_left _ _)⟩, hsh ▸ ?_⟩
    refine hasEigenvalue_of_hasEigenvector (x := fun _ => 1) ⟨mem_eigenspace_iff.2 (funext fun i => ?_),
      fun hz => one_ne_zero (congrFun hz ⟨0, hn⟩)⟩
    change (∑ j, A i j * 1) = _ * 1
    have hoff : ∀ j ∈ univ.erase i, A i j = -t := fun j hj => by simp [A, (ne_of_mem_erase hj).symm]
    simp only [mul_one, ← sum_erase_add _ _ (mem_univ i), hd]
    rw [sum_congr rfl hoff]; simp [card_erase_of_mem, Nat.cast_sub hn]; ring
