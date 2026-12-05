import OMAStatements.S_arxiv_2304_12869
import Mathlib

open OMA.S_arxiv_2304_12869 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2304_12869.main := by
  intro G H V W _ _ _ _ _ _ _ _ _ _ ρ σ p n m hp hn hm hpn hnm h
  have hle : cyclotomic (p * n) ≤ cyclotomic (p * m) := by
    unfold cyclotomic
    rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    obtain ⟨j, rfl⟩ := hnm
    have hj : j ≠ 0 := by
      rintro rfl
      simp at hm
    have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have hj0 : (j : ℂ) ≠ 0 := by exact_mod_cast hj
    have key : Complex.exp (2 * Real.pi * Complex.I / ((p * n : ℕ) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I / ((p * (n * j) : ℕ) : ℂ)) ^ j := by
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      field_simp
    rw [key]
    exact pow_mem (IntermediateField.subset_adjoin _ _ (Set.mem_singleton _)) _
  calc cyclotomic (p * m) ⊔ characterField ρ
      = cyclotomic (p * m) ⊔ (cyclotomic (p * n) ⊔ characterField ρ) := by
        rw [← sup_assoc, sup_eq_left.mpr hle]
    _ = cyclotomic (p * m) ⊔ (cyclotomic (p * n) ⊔ characterField σ) := by rw [h]
    _ = cyclotomic (p * m) ⊔ characterField σ := by
        rw [← sup_assoc, sup_eq_left.mpr hle]
