import OMAReductions.R_oeis_a356591_R1
import Mathlib

open OMA.S_oeis_a356591 Filter

theorem OMA.solution : OMA.R_oeis_a356591_R1.H1 := by
  intro h
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hφ : Real.goldenRatio = (1 + Real.sqrt 5) / 2 := rfl
  have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := by
    rw [hφ]; linear_combination h5 / 4
  have hpos : 0 < Real.goldenRatio := by rw [hφ]; positivity
  have hinv : Real.goldenRatio⁻¹ = Real.goldenRatio - 1 :=
    inv_eq_of_mul_eq_one_right (by linear_combination hsq)
  have hval : 1 - Real.goldenRatio⁻¹ = Real.goldenRatio⁻¹ ^ 2 := by
    rw [hinv]; linear_combination -hsq
  have hev : ∀ᶠ N in atTop,
      0 < ({k | k ∈ S ∧ k ≤ N ∧ Odd k}.ncard : ℝ) / {k | k ∈ S ∧ k ≤ N}.ncard :=
    h.eventually (lt_mem_nhds (inv_pos.mpr hpos))
  have key := (tendsto_const_nhds (x := (1 : ℝ))).sub h
  rw [hval] at key
  refine key.congr' ?_
  filter_upwards [hev] with N hN
  have hT : ({k | k ∈ S ∧ k ≤ N}.ncard : ℝ) ≠ 0 := by
    intro h0; rw [h0, div_zero] at hN; exact lt_irrefl _ hN
  have hfinO : {k | k ∈ S ∧ k ≤ N ∧ Odd k}.Finite :=
    (Set.finite_Iic N).subset (fun k hk => hk.2.1)
  have hfinE : {k | k ∈ S ∧ k ≤ N ∧ Even k}.Finite :=
    (Set.finite_Iic N).subset (fun k hk => hk.2.1)
  have hdisj : Disjoint {k | k ∈ S ∧ k ≤ N ∧ Odd k} {k | k ∈ S ∧ k ≤ N ∧ Even k} := by
    rw [Set.disjoint_left]
    intro k hk1 hk2
    exact (Nat.not_even_iff_odd.mpr hk1.2.2) hk2.2.2
  have hunion : {k | k ∈ S ∧ k ≤ N ∧ Odd k} ∪ {k | k ∈ S ∧ k ≤ N ∧ Even k} =
      {k | k ∈ S ∧ k ≤ N} := by
    ext k
    simp only [Set.mem_union, Set.mem_setOf_eq]
    constructor
    · rintro (⟨a, b, _⟩ | ⟨a, b, _⟩) <;> exact ⟨a, b⟩
    · rintro ⟨a, b⟩
      rcases Nat.even_or_odd k with he | ho
      · exact Or.inr ⟨a, b, he⟩
      · exact Or.inl ⟨a, b, ho⟩
  have hsum := Set.ncard_union_eq hdisj hfinO hfinE
  rw [hunion] at hsum
  have hsumR : ({k | k ∈ S ∧ k ≤ N ∧ Odd k}.ncard : ℝ) +
      ({k | k ∈ S ∧ k ≤ N ∧ Even k}.ncard : ℝ) = ({k | k ∈ S ∧ k ≤ N}.ncard : ℝ) := by
    exact_mod_cast hsum.symm
  field_simp
  linarith
