import OMAReductions.R_Erdos643_erdos_643_parts_ii_R1_H1_R1

namespace OMA.R_Erdos643_erdos_643_parts_ii_R1_H1_R1_H1_R2

open scoped Classical

/-- Intersecting core case: a 3-uniform family in which every pair inside an edge lies in a
second edge, and any two distinct edges meet, has at most as many edges as covered pairs. -/
def H1 : Prop := ∀ n : ℕ, ∀ F : Finset (Finset (Fin n)),
    (∀ e ∈ F, e.card = 3) →
    (∀ e ∈ F, ∀ p ∈ e.powersetCard 2, ∃ e' ∈ F, e' ≠ e ∧ p ⊆ e') →
    (∀ A ∈ F, ∀ B ∈ F, A ≠ B → ¬ Disjoint A B) →
    F.card ≤
      (((Finset.univ : Finset (Fin n)).powersetCard 2).filter
        fun p => ∃ e ∈ F, p ⊆ e).card

/-- Non-intersecting core case: a 3-uniform family without repeated disjoint unions, in which
every pair inside an edge lies in a second edge and some two edges are disjoint, has at most as
many edges as covered pairs. -/
def H2 : Prop := ∀ n : ℕ, ∀ F : Finset (Finset (Fin n)),
    (∀ e ∈ F, e.card = 3) → ¬ F.HasRepeatedDisjointUnion →
    (∀ e ∈ F, ∀ p ∈ e.powersetCard 2, ∃ e' ∈ F, e' ≠ e ∧ p ⊆ e') →
    (∃ A ∈ F, ∃ B ∈ F, Disjoint A B) →
    F.card ≤
      (((Finset.univ : Finset (Fin n)).powersetCard 2).filter
        fun p => ∃ e ∈ F, p ⊆ e).card

/-- Subfamilies inherit the absence of repeated disjoint unions. -/
lemma not_rdu_mono {n : ℕ} {F H : Finset (Finset (Fin n))} (hFH : F ⊆ H)
    (hfree : ¬ H.HasRepeatedDisjointUnion) : ¬ F.HasRepeatedDisjointUnion := by
  rintro ⟨A, hA, B, hB, C, hC, D, hD, hrest⟩
  exact hfree ⟨A, hFH hA, B, hFH hB, C, hFH hC, D, hFH hD, hrest⟩

/-- Removing an edge that is the only one containing one of its pairs loses that pair from
the pair shadow, so the shadow shrinks by at least one. -/
lemma shadow_erase_lt {n : ℕ} {F : Finset (Finset (Fin n))} {e p : Finset (Fin n)}
    (he : e ∈ F) (hp : p ∈ e.powersetCard 2) (huniq : ∀ e' ∈ F, p ⊆ e' → e' = e) :
    (((Finset.univ : Finset (Fin n)).powersetCard 2).filter
        fun q => ∃ f ∈ F.erase e, q ⊆ f).card <
      (((Finset.univ : Finset (Fin n)).powersetCard 2).filter
        fun q => ∃ f ∈ F, q ⊆ f).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨p, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_powersetCard]
      have hp' := Finset.mem_powersetCard.mp hp
      exact ⟨⟨Finset.subset_univ p, hp'.2⟩, e, he, hp'.1⟩
    · rw [Finset.mem_filter]
      rintro ⟨-, f, hf, hpf⟩
      exact (Finset.mem_erase.mp hf).1 (huniq f (Finset.mem_of_mem_erase hf) hpf)
  · intro q hq
    rw [Finset.mem_filter] at hq ⊢
    obtain ⟨hq1, f, hf, hqf⟩ := hq
    exact ⟨hq1, f, Finset.mem_of_mem_erase hf, hqf⟩

theorem main : H1 → H2 → OMA.R_Erdos643_erdos_643_parts_ii_R1_H1_R1.H1 := by
  intro h1 h2 n H hunif hfree F
  induction F using Finset.strongInduction with
  | H F ih =>
    intro hFH
    have hunifF : ∀ e ∈ F, e.card = 3 := fun e he => hunif e (hFH he)
    by_cases hpeel : ∃ e ∈ F, ∃ p ∈ e.powersetCard 2, ∀ e' ∈ F, p ⊆ e' → e' = e
    · obtain ⟨e, he, p, hp, huniq⟩ := hpeel
      have hsub : F.erase e ⊂ F := Finset.erase_ssubset he
      have hIH := ih (F.erase e) hsub (fun x hx => hFH (Finset.mem_of_mem_erase hx))
      have hlt := shadow_erase_lt he hp huniq
      have hcard := Finset.card_erase_add_one he
      omega
    · have hcore : ∀ e ∈ F, ∀ p ∈ e.powersetCard 2, ∃ e' ∈ F, e' ≠ e ∧ p ⊆ e' := by
        intro e he p hp
        by_contra hno
        exact hpeel ⟨e, he, p, hp, fun e' he' hpe' => by
          by_contra hne
          exact hno ⟨e', he', hne, hpe'⟩⟩
      by_cases hint : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → ¬ Disjoint A B
      · exact h1 n F hunifF hcore hint
      · have hdisj : ∃ A ∈ F, ∃ B ∈ F, Disjoint A B := by
          by_contra hno
          exact hint fun A hA B hB _ hAB => hno ⟨A, hA, B, hB, hAB⟩
        exact h2 n F hunifF (not_rdu_mono hFH hfree) hcore hdisj

end OMA.R_Erdos643_erdos_643_parts_ii_R1_H1_R1_H1_R2
