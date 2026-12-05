import OMAReductions.R_Hilbert5_hilbert_fifth_problem_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Step Hilbert5.hilbert_fifth_problem.R1.H1.R1.H2.R1.H1.R1.H3: a connected locally compact group is
-- sigma-compact. Take a compact neighbourhood V of the identity with V⁻¹ = V. The union U of the powers
-- V ^ n is open (x • V is a neighbourhood of x inside V ^ (n + 1) when x ∈ V ^ n) and closed (a point x of
-- the closure meets U in some x • v, so x ∈ V ^ n * V⁻¹), so U is the whole group by connectedness, and
-- each V ^ n is compact. No separation axiom is needed.

namespace OMAHilbert5H3

open Set Topology Pointwise

theorem sigmaCompact_of_connected (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [ConnectedSpace G] : SigmaCompactSpace G := by
  obtain ⟨K, hK, hK1⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨V, hVc, hV1, hVinv⟩ : ∃ V : Set G, IsCompact V ∧ V ∈ 𝓝 (1 : G) ∧ ∀ v ∈ V, v⁻¹ ∈ V := by
    refine ⟨K ∪ K⁻¹, hK.union hK.inv, Filter.mem_of_superset hK1 subset_union_left, ?_⟩
    intro v hv
    simp only [Set.mem_union, Set.mem_inv, inv_inv] at hv ⊢
    tauto
  have hpow : ∀ n : ℕ, IsCompact (V ^ n) := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, ← Set.singleton_one]
      exact isCompact_singleton
    | succ n ih =>
      rw [pow_succ]
      exact ih.mul hVc
  have hnhds : ∀ x : G, x • V ∈ 𝓝 x := fun x => smul_mem_nhds_self.2 hV1
  have hstep : ∀ n : ℕ, ∀ x ∈ V ^ n, x • V ⊆ V ^ (n + 1) := by
    intro n x hx y hy
    obtain ⟨v, hv, rfl⟩ := hy
    rw [pow_succ]
    exact Set.mul_mem_mul hx hv
  have hopen : IsOpen (⋃ n : ℕ, V ^ n) := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.1 hx
    exact Filter.mem_of_superset (hnhds x)
      ((hstep n x hn).trans (subset_iUnion (fun k : ℕ => V ^ k) (n + 1)))
  have hclosed : IsClosed (⋃ n : ℕ, V ^ n) := by
    rw [← closure_subset_iff_isClosed]
    intro x hx
    obtain ⟨y, hyV, hyU⟩ := mem_closure_iff_nhds.1 hx _ (hnhds x)
    obtain ⟨v, hv, rfl⟩ := hyV
    obtain ⟨n, hn⟩ := mem_iUnion.1 hyU
    refine mem_iUnion.2 ⟨n + 1, ?_⟩
    have key : (x • v) * v⁻¹ ∈ V ^ (n + 1) := by
      rw [pow_succ]
      exact Set.mul_mem_mul hn (hVinv v hv)
    rwa [smul_eq_mul, mul_inv_cancel_right] at key
  have hne : (⋃ n : ℕ, V ^ n).Nonempty := ⟨1, mem_iUnion.2 ⟨0, by simp⟩⟩
  exact ⟨⟨fun n => V ^ n, hpow, IsClopen.eq_univ ⟨hclosed, hopen⟩ hne⟩⟩

end OMAHilbert5H3

theorem OMA.solution : OMA.R_Hilbert5_hilbert_fifth_problem_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro G _ _ _ _ _
  exact OMAHilbert5H3.sigmaCompact_of_connected G
