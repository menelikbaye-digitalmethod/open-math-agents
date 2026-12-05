import OMAReductions.R_Erdos1029_erdos_1029_R1_H1_R3

/-!
# Derandomized greedy coloring by a potential function

We color the elements of `E` one at a time. The state is a pair of disjoint subsets `R, B` of
`E`. While `R ∪ B ≠ E`, the hypothesis provides an uncolored `e` such that adding `e` to `R`
or adding `e` to `B` does not increase the potential, so the potential stays below `c`.
By induction on the number `|E \ (R ∪ B)|` of uncolored elements, starting from `(∅, ∅)`,
we reach a state with `R ∪ B = E`; disjointness then forces `B = E \ R`, and
`Φ R (E \ R) < c`.
-/

namespace OMAProof.Erdos1029Greedy

open Finset

theorem greedy {α : Type} [DecidableEq α] (E : Finset α) (Φ : Finset α → Finset α → ℝ) (c : ℝ)
    (hstep : ∀ R B : Finset α, R ⊆ E → B ⊆ E → Disjoint R B → R ∪ B ≠ E →
      ∃ e ∈ E \ (R ∪ B), min (Φ (insert e R) B) (Φ R (insert e B)) ≤ Φ R B) :
    ∀ n : ℕ, ∀ R B : Finset α, (E \ (R ∪ B)).card = n → R ⊆ E → B ⊆ E → Disjoint R B →
      Φ R B < c → ∃ R' : Finset α, R' ⊆ E ∧ Φ R' (E \ R') < c := by
  intro n
  induction n with
  | zero =>
    intro R B hn hR hB hRB hΦ
    have hsub : E ⊆ R ∪ B := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hn)
    have hBeq : B = E \ R := by
      ext x
      rw [mem_sdiff]
      constructor
      · intro hx
        exact ⟨hB hx, fun hxR => disjoint_left.mp hRB hxR hx⟩
      · rintro ⟨hxE, hxR⟩
        rcases mem_union.mp (hsub hxE) with h | h
        · exact absurd h hxR
        · exact h
    refine ⟨R, hR, ?_⟩
    rw [← hBeq]
    exact hΦ
  | succ n ih =>
    intro R B hn hR hB hRB hΦ
    have hne : R ∪ B ≠ E := by
      intro h
      rw [h] at hn
      simp at hn
    obtain ⟨e, he, hmin⟩ := hstep R B hR hB hRB hne
    have heE : e ∈ E := (mem_sdiff.mp he).1
    have heRB : e ∉ R ∪ B := (mem_sdiff.mp he).2
    have heR : e ∉ R := fun h => heRB (mem_union_left _ h)
    have heB : e ∉ B := fun h => heRB (mem_union_right _ h)
    have hcard := card_erase_of_mem he
    rcases min_le_iff.mp hmin with h | h
    · refine ih (insert e R) B ?_ (insert_subset heE hR) hB
        (disjoint_insert_left.mpr ⟨heB, hRB⟩) (lt_of_le_of_lt h hΦ)
      rw [insert_union, sdiff_insert, hcard, hn] <;> omega
    · refine ih R (insert e B) ?_ hR (insert_subset heE hB)
        (disjoint_insert_right.mpr ⟨heR, hRB⟩) (lt_of_le_of_lt h hΦ)
      rw [union_insert, sdiff_insert, hcard, hn] <;> omega

end OMAProof.Erdos1029Greedy

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R1_H1_R3.H1 := by
  intro N E Φ c h0 hstep
  exact OMAProof.Erdos1029Greedy.greedy E Φ c hstep _ ∅ ∅ rfl (Finset.empty_subset _)
    (Finset.empty_subset _) (Finset.disjoint_empty_left _) h0
