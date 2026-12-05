import OMAStatements.S_arxiv_2107_04542
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2107_04542.main := by
  intro Ω _ p q _ _ hp hq
  classical
  have hd : ∑ ω, (p ω - q ω) = 0 := by rw [Finset.sum_sub_distrib, hp, hq]; ring
  have key : ∀ E : Finset Ω, (∑ ω ∈ E, p ω) - ∑ ω ∈ E, q ω = ∑ ω ∈ E, (p ω - q ω) := by
    intro E; rw [Finset.sum_sub_distrib]
  have bound : ∀ E : Finset Ω, |(∑ ω ∈ E, p ω) - ∑ ω ∈ E, q ω| ≤ (∑ ω, |p ω - q ω|) / 2 := by
    intro E
    rw [key]
    have h1 := Finset.sum_add_sum_compl E (fun ω => p ω - q ω)
    have h2 := Finset.sum_add_sum_compl E (fun ω => |p ω - q ω|)
    have a1 : |∑ ω ∈ E, (p ω - q ω)| ≤ ∑ ω ∈ E, |p ω - q ω| := Finset.abs_sum_le_sum_abs _ _
    have a2 : |∑ ω ∈ Eᶜ, (p ω - q ω)| ≤ ∑ ω ∈ Eᶜ, |p ω - q ω| := Finset.abs_sum_le_sum_abs _ _
    rw [abs_le] at a1 a2 ⊢
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨E, rfl⟩
    exact bound E
  · set E0 := Finset.univ.filter (fun ω => 0 ≤ p ω - q ω) with hE0
    have hpos : ∑ ω ∈ E0, (p ω - q ω) = ∑ ω ∈ E0, |p ω - q ω| := by
      apply Finset.sum_congr rfl
      intro ω hω
      rw [hE0, Finset.mem_filter] at hω
      rw [abs_of_nonneg hω.2]
    have hneg : ∑ ω ∈ E0ᶜ, (p ω - q ω) = - ∑ ω ∈ E0ᶜ, |p ω - q ω| := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro ω hω
      have hn : ¬ (0 ≤ p ω - q ω) := by
        intro h
        apply Finset.mem_compl.mp hω
        rw [hE0, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, h⟩
      rw [abs_of_neg (not_le.mp hn)]; ring
    have h1 := Finset.sum_add_sum_compl E0 (fun ω => p ω - q ω)
    have h2 := Finset.sum_add_sum_compl E0 (fun ω => |p ω - q ω|)
    have nn : 0 ≤ ∑ ω ∈ E0, (p ω - q ω) := by
      rw [hpos]; exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    have val : |(∑ ω ∈ E0, p ω) - ∑ ω ∈ E0, q ω| = (∑ ω, |p ω - q ω|) / 2 := by
      rw [key, abs_of_nonneg nn]
      linarith
    rw [← val]
    exact le_csSup (Set.finite_range _).bddAbove (Set.mem_range_self E0)
