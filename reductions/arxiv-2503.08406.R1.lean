import OMAStatements.S_arxiv_2503_08406

namespace OMA.R_arxiv_2503_08406_R1

open OMA.S_arxiv_2503_08406

private lemma edges_card_le_choose {n : ℕ} (edges : Finset (Finset (Fin n)))
    (h3 : ∀ e ∈ edges, e.card = 3) :
    edges.card ≤ n.choose 3 := by
  have hsub : edges ⊆ (Finset.univ : Finset (Fin n)).powersetCard 3 := by
    intro e he
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ e, h3 e he⟩
  calc
    edges.card ≤ ((Finset.univ : Finset (Fin n)).powersetCard 3).card :=
      Finset.card_le_card hsub
    _ = n.choose 3 := by simp

private lemma matching_zero_empty {n : ℕ} (edges : Finset (Finset (Fin n)))
    (hmatch : HasMatchingNumber edges 0) :
    edges = ∅ := by
  by_contra hne
  obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have hm : IsMatching edges {e} := by
    refine ⟨Finset.singleton_subset_iff.mpr he, ?_⟩
    intro a ha b hb hab
    simp only [Finset.mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) hab
  have h1 : 1 ∈ {m : ℕ | ∃ matching, IsMatching edges matching ∧ matching.card = m} :=
    ⟨{e}, hm, Finset.card_singleton e⟩
  have hle := hmatch.2 h1
  omega

private lemma matching_one_intersecting {n : ℕ} (edges : Finset (Finset (Fin n)))
    (h3 : ∀ e ∈ edges, e.card = 3)
    (hmatch : HasMatchingNumber edges 1) :
    ∀ e ∈ edges, ∀ f ∈ edges, ¬ Disjoint e f := by
  intro e he f hf hdisj
  have hne : e ≠ f := by
    rintro rfl
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [h3 e he]; omega)
    exact Finset.disjoint_left.mp hdisj hx hx
  have hm : IsMatching edges {e, f} := by
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    · intro a ha b hb hab
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact hdisj
      · exact hdisj.symm
      · exact absurd rfl hab
  have h2 : 2 ∈ {m : ℕ | ∃ matching, IsMatching edges matching ∧ matching.card = m} :=
    ⟨{e, f}, hm, Finset.card_pair hne⟩
  have hle := hmatch.2 h2
  omega

def H1 : Prop :=
  ∀ (n : ℕ) (edges : Finset (Finset (Fin n))),
    6 ≤ n →
    (∀ e ∈ edges, e.card = 3) →
    (∀ e ∈ edges, ∀ f ∈ edges, ¬ Disjoint e f) →
    HasMatchingNumber edges 1 →
    IsResilient edges 1 →
    edges.card ≤ (5 : ℕ).choose 3

def H2 : Prop :=
  ∀ (n s : ℕ) (edges : Finset (Finset (Fin n))),
    2 ≤ s →
    3 * s + 3 ≤ n →
    (∀ e ∈ edges, e.card = 3) →
    HasMatchingNumber edges s →
    IsResilient edges s →
    edges.card ≤ (3 * s + 2).choose 3

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2503_08406.main := by
  intro h1 h2 n s edges h3 hmatch hres
  by_cases hs0 : s = 0
  · subst hs0
    have hemp := matching_zero_empty edges hmatch
    simp [hemp]
  · by_cases hn : n ≤ 3 * s + 2
    · exact le_trans (edges_card_le_choose edges h3) (Nat.choose_le_choose 3 hn)
    · have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
      have hn3 : 3 * s + 3 ≤ n := by omega
      by_cases hs_eq1 : s = 1
      · subst hs_eq1
        exact h1 n edges (by omega) h3 (matching_one_intersecting edges h3 hmatch) hmatch hres
      · exact h2 n s edges (by omega) hn3 h3 hmatch hres

end OMA.R_arxiv_2503_08406_R1
