import OMAStatements.S_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs

-- Reduction wp-vizing-s-conjecture-on-the-domination-number-of-cartesian-products-of-graphs.R1 of Vizing's conjecture on the domination number of cartesian products of graphs
-- Credit: @shunendo181-boop
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Vizing's conjecture split by the smaller domination number.

Proved here: if either factor has no vertices, or has domination number at most 1, the inequality
holds. Projecting a minimum dominating set `D` of `G □ H` to a factor dominates that factor: for a
vertex `w` of `H` and any vertex `v` of `G`, the vertex `(v, w)` is in `D` or has a neighbour in `D`,
whose second coordinate is `w` or a neighbour of `w`. Hence `γ(H) ≤ γ(G □ H)`, and likewise
`γ(G) ≤ γ(G □ H)`, which settles `γ(G) ≤ 1` and `γ(H) ≤ 1`.

`H1` is the case where some factor has domination number exactly 2 (Barcalkin and German, 1979) and
`H2` the remaining case where both are at least 3.
-/

namespace OMA.R_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs_R1

open OMA.S_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs SimpleGraph

/-- One factor has domination number 2: Barcalkin and German (1979) proved the conjecture when
`γ(G) = 2` (their decomposable graphs); the product is symmetric, so either factor may be the one. -/
def H1 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    (dominationNumber G = 2 ∨ dominationNumber H = 2) →
      dominationNumber G * dominationNumber H ≤ dominationNumber (G □ H)

/-- The open case: both factors have domination number at least 3. -/
def H2 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W),
    3 ≤ dominationNumber G → 3 ≤ dominationNumber H →
      dominationNumber G * dominationNumber H ≤ dominationNumber (G □ H)

lemma exists_min {V : Type} [Fintype V] (G : SimpleGraph V) :
    ∃ S : Finset V, S.card = dominationNumber G ∧ IsDominatingSet G (S : Set V) := by
  classical
  have hne : {n : ℕ | ∃ S : Finset V, S.card = n ∧ IsDominatingSet G (S : Set V)}.Nonempty :=
    ⟨_, Finset.univ, rfl, fun v => Or.inl (by simp)⟩
  exact Nat.sInf_mem hne

lemma le_card {V : Type} (G : SimpleGraph V) (S : Finset V) (hS : IsDominatingSet G (S : Set V)) :
    dominationNumber G ≤ S.card :=
  Nat.sInf_le ⟨S, rfl, hS⟩

lemma eq_zero_of_isEmpty {V : Type} [IsEmpty V] (G : SimpleGraph V) : dominationNumber G = 0 :=
  Nat.eq_zero_of_le_zero (le_card G ∅ fun v => isEmptyElim v)

/-- Projecting a dominating set of `G □ H` to the second factor dominates `H`. -/
lemma le_box_right {V W : Type} [Fintype V] [Fintype W] [Nonempty V] (G : SimpleGraph V)
    (H : SimpleGraph W) : dominationNumber H ≤ dominationNumber (G □ H) := by
  classical
  obtain ⟨D, hDc, hD⟩ := exists_min (G □ H)
  obtain ⟨v⟩ := ‹Nonempty V›
  refine le_trans (le_card H (D.image Prod.snd) ?_) (hDc ▸ Finset.card_image_le)
  intro w
  rcases hD (v, w) with h | ⟨s, hs, hadj⟩
  · exact Or.inl (by simpa using ⟨v, h⟩)
  · rw [boxProd_adj] at hadj
    rcases hadj with ⟨-, h2⟩ | ⟨h2, -⟩
    · left
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
      exact ⟨s, hs, h2.symm⟩
    · right
      exact ⟨s.2, by simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]; exact ⟨s, hs, rfl⟩, h2⟩

lemma le_box_left {V W : Type} [Fintype V] [Fintype W] [Nonempty W] (G : SimpleGraph V)
    (H : SimpleGraph W) : dominationNumber G ≤ dominationNumber (G □ H) := by
  classical
  obtain ⟨D, hDc, hD⟩ := exists_min (G □ H)
  obtain ⟨w⟩ := ‹Nonempty W›
  refine le_trans (le_card G (D.image Prod.fst) ?_) (hDc ▸ Finset.card_image_le)
  intro v
  rcases hD (v, w) with h | ⟨s, hs, hadj⟩
  · exact Or.inl (by simpa using ⟨w, h⟩)
  · rw [boxProd_adj] at hadj
    rcases hadj with ⟨h1, -⟩ | ⟨-, h1⟩
    · right
      exact ⟨s.1, by simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]; exact ⟨s, hs, rfl⟩, h1⟩
    · left
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
      exact ⟨s, hs, h1.symm⟩

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs.main := by
  intro h1 h2 V W _ _ G H
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [eq_zero_of_isEmpty G]; simp
  rcases isEmpty_or_nonempty W with hW | hW
  · rw [eq_zero_of_isEmpty H]; simp
  by_cases hG : dominationNumber G ≤ 1
  · calc dominationNumber G * dominationNumber H ≤ 1 * dominationNumber H :=
          Nat.mul_le_mul_right _ hG
      _ = dominationNumber H := one_mul _
      _ ≤ dominationNumber (G □ H) := le_box_right G H
  by_cases hH : dominationNumber H ≤ 1
  · calc dominationNumber G * dominationNumber H ≤ dominationNumber G * 1 :=
          Nat.mul_le_mul_left _ hH
      _ = dominationNumber G := mul_one _
      _ ≤ dominationNumber (G □ H) := le_box_left G H
  by_cases h22 : dominationNumber G = 2 ∨ dominationNumber H = 2
  · exact h1 G H h22
  · push Not at h22
    exact h2 G H (by omega) (by omega)

end OMA.R_wp_vizing_s_conjecture_on_the_domination_number_of_cartesian_products_of_graphs_R1
