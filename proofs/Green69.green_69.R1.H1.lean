import OMAReductions.R_Green69_green_69_R1
import Mathlib

/-!
At most two points of A on a line means no third point lies on any chord, so the pair count is zero.
A positive multiple of the squared cardinality is then at most zero, so A is empty, and the empty set lies on a cubic.
-/

open Green69
open scoped Finset Classical

theorem OMA.solution : OMA.R_Green69_green_69_R1.H1 := by
  intro k hk δ hδ
  refine ⟨1, by norm_num, ?_⟩
  intro A hline hpairs
  have hnone : numPairsWithThird A = 0 := by
    unfold numPairsWithThird
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p hp ⟨hne, z, hzA, hz1, hz2, hzline⟩
    have h1 : p.1 ∈ A := (Finset.mem_product.mp hp).1
    have h2 : p.2 ∈ A := (Finset.mem_product.mp hp).2
    let S : Finset (ℝ × ℝ) := {p.1, p.2, z}
    have hcardS : #S = 3 :=
      (Finset.card_eq_three).2 ⟨p.1, p.2, z, hne, hz1.symm, hz2.symm, rfl⟩
    have hsub : S ⊆ A := by
      intro a ha
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl
      · exact h1
      · exact h2
      · exact hzA
    have hcol : Collinear ℝ (S : Set (ℝ × ℝ)) := by
      have hset : Collinear ℝ ({z, p.1, p.2} : Set (ℝ × ℝ)) :=
        collinear_insert_of_mem_affineSpan_pair hzline
      have hsame : (S : Set (ℝ × ℝ)) = ({z, p.1, p.2} : Set (ℝ × ℝ)) := by
        ext a
        simp only [S, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
          Set.mem_insert_iff, Set.mem_singleton_iff]
        tauto
      simpa [hsame] using hset
    have hleS : #S ≤ k := hline S hsub hcol
    omega
  have hsq : (#A : ℝ) ^ 2 = 0 := by
    have hle : δ * (#A : ℝ) ^ 2 ≤ (0 : ℝ) := by
      simpa [hnone] using hpairs
    nlinarith [sq_nonneg (#A : ℝ)]
  have hcard : #A = 0 := by
    have : (#A : ℝ) = 0 := sq_eq_zero_iff.mp hsq
    exact_mod_cast this
  refine ⟨∅, Finset.empty_subset A, ?_, ?_⟩
  · simp [hcard, Finset.card_empty]
  · refine ⟨MvPolynomial.C (1 : ℝ), MvPolynomial.C_ne_zero.mpr one_ne_zero, ?_, ?_⟩
    · rw [MvPolynomial.totalDegree_C]
      exact Nat.zero_le _
    · intro a ha
      exact (Finset.notMem_empty a ha).elim
