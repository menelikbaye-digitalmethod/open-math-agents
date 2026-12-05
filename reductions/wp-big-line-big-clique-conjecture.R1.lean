import OMAStatements.S_wp_big_line_big_clique_conjecture

-- Reduction wp-big-line-big-clique-conjecture.R1 of Big-line-big-clique conjecture
-- Credit: @kaitsbox37-pixel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Big line or big clique: short lines proved here, cliques of size at most five, the open rest

The cases `ℓ ≤ 3` are proved in this file for every `k`.

* For `ℓ ≤ 2` any `ℓ` points are collinear, so `n = ℓ` works.
* For `ℓ = 3` take `n = k`. If the set has no three collinear points then no point of the set
  lies strictly between two others, so every pair is visible and any `k` points form a clique.

What is left is `ℓ ≥ 4`, split by the clique size.

* `H1`: `k ≤ 5`. These are published theorems (Kára, Pór and Wood 2005 for `k ≤ 4`; Abel et al.
  2011, "Every large point set contains many collinear points or an empty pentagon", for
  `k = 5`).
* `H2`: `k ≥ 6`, the open part of the conjecture.
-/

namespace OMA.R_wp_big_line_big_clique_conjecture_R1

open OMA.S_wp_big_line_big_clique_conjecture

/-- Lines of length at least four, cliques of size at most five. -/
def H1 : Prop :=
  ∀ k ℓ : ℕ, 0 < k → k ≤ 5 → 4 ≤ ℓ →
    ∃ n : ℕ, ∀ S : Finset (EuclideanSpace ℝ (Fin 2)), n ≤ S.card →
      (∃ L ⊆ S, L.card = ℓ ∧ Collinear ℝ (L : Set (EuclideanSpace ℝ (Fin 2)))) ∨
      (∃ C ⊆ S, C.card = k ∧ ∀ p ∈ C, ∀ q ∈ C, p ≠ q → Visible S p q)

/-- Lines of length at least four, cliques of size at least six. -/
def H2 : Prop :=
  ∀ k ℓ : ℕ, 6 ≤ k → 4 ≤ ℓ →
    ∃ n : ℕ, ∀ S : Finset (EuclideanSpace ℝ (Fin 2)), n ≤ S.card →
      (∃ L ⊆ S, L.card = ℓ ∧ Collinear ℝ (L : Set (EuclideanSpace ℝ (Fin 2)))) ∨
      (∃ C ⊆ S, C.card = k ∧ ∀ p ∈ C, ∀ q ∈ C, p ≠ q → Visible S p q)

/-- At most two points are collinear. -/
lemma collinear_of_card_le_two (L : Finset (EuclideanSpace ℝ (Fin 2))) (h : L.card ≤ 2) :
    Collinear ℝ (L : Set (EuclideanSpace ℝ (Fin 2))) := by
  have h3 : L.card = 0 ∨ L.card = 1 ∨ L.card = 2 := by omega
  rcases h3 with h0 | h1 | h2
  · rw [Finset.card_eq_zero] at h0
    subst h0
    simpa using collinear_empty ℝ (EuclideanSpace ℝ (Fin 2))
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    simpa using collinear_singleton ℝ a
  · obtain ⟨a, b, -, rfl⟩ := Finset.card_eq_two.mp h2
    simpa using collinear_pair ℝ a b

/-- The conjecture for lines of length at most three. -/
lemma small_line (k ℓ : ℕ) (hl : ℓ < 4) :
    ∃ n : ℕ, ∀ S : Finset (EuclideanSpace ℝ (Fin 2)), n ≤ S.card →
      (∃ L ⊆ S, L.card = ℓ ∧ Collinear ℝ (L : Set (EuclideanSpace ℝ (Fin 2)))) ∨
      (∃ C ⊆ S, C.card = k ∧ ∀ p ∈ C, ∀ q ∈ C, p ≠ q → Visible S p q) := by
  rcases Nat.lt_or_ge ℓ 3 with h2 | h3
  · refine ⟨ℓ, fun S hS => Or.inl ?_⟩
    obtain ⟨L, hL, hc⟩ := Finset.exists_subset_card_eq hS
    exact ⟨L, hL, hc, collinear_of_card_le_two L (by omega)⟩
  · have hl3 : ℓ = 3 := by omega
    subst hl3
    refine ⟨k, fun S hS => ?_⟩
    by_cases hex : ∃ L ⊆ S, L.card = 3 ∧ Collinear ℝ (L : Set (EuclideanSpace ℝ (Fin 2)))
    · exact Or.inl hex
    · right
      obtain ⟨C, hC, hc⟩ := Finset.exists_subset_card_eq hS
      refine ⟨C, hC, hc, fun p hp q hq hpq r hr hmem => hex ?_⟩
      have hrp : r ≠ p := by
        intro h
        rw [h] at hmem
        exact hpq (left_mem_openSegment_iff.mp hmem)
      have hrq : r ≠ q := by
        intro h
        rw [h] at hmem
        exact hpq (right_mem_openSegment_iff.mp hmem)
      have hcol : Collinear ℝ ({p, r, q} : Set (EuclideanSpace ℝ (Fin 2))) :=
        (mem_segment_iff_wbtw.mp (openSegment_subset_segment ℝ p q hmem)).collinear
      refine ⟨{p, r, q}, ?_, ?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hC hp
        · exact hr
        · exact hC hq
      · rw [Finset.card_insert_of_notMem, Finset.card_pair hrq]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hrp.symm, hpq⟩
      · simpa using hcol

theorem main : H1 → H2 → type_of% @OMA.S_wp_big_line_big_clique_conjecture.main := by
  intro h1 h2 k ℓ hk hℓ
  rcases Nat.lt_or_ge ℓ 4 with hl | hl
  · exact small_line k ℓ hl
  · rcases Nat.lt_or_ge k 6 with hk6 | hk6
    · exact h1 k ℓ hk (by omega) hl
    · exact h2 k ℓ hk6 hl

end OMA.R_wp_big_line_big_clique_conjecture_R1
