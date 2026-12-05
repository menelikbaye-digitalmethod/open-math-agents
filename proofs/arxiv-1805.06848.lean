import OMAStatements.S_arxiv_1805_06848
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1805_06848.main) := by
  intro h
  obtain ⟨K, hK⟩ := h (1/2) (by norm_num)
  have ex : ∃ G : SimpleGraph (Fin (K+3)), ∀ a b, G.Adj a b ↔
      a ≠ b ∧ ((a = 0 ∧ b = 1) ∨ (b = 0 ∧ a = 1)) :=
    ⟨SimpleGraph.fromRel (fun a b => a = 0 ∧ b = 1),
      fun a b => SimpleGraph.fromRel_adj _ a b⟩
  obtain ⟨G, hG⟩ := ex
  have hd : DecidableRel G.Adj := Classical.decRel _
  have h01 : (0 : Fin (K+3)) < 1 := Fin.lt_def.mpr (by simp)
  have he : OMA.S_arxiv_1805_06848.inducedEdges G Finset.univ = 1 := by
    unfold OMA.S_arxiv_1805_06848.inducedEdges
    rw [Finset.card_eq_one]
    refine ⟨((0 : Fin (K+3)), (1 : Fin (K+3))), ?_⟩
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_singleton, Prod.mk.injEq, hG]
    constructor
    · rintro ⟨hab, _, h | h⟩
      · exact h
      · rw [h.1, h.2, Fin.lt_def] at hab
        simp at hab
    · rintro ⟨rfl, rfl⟩
      exact ⟨h01, ne_of_lt h01, Or.inl ⟨rfl, rfl⟩⟩
  have hc : 3 ≤ (K+3).choose 2 := by
    have h3 : Nat.choose 3 2 ≤ (K+3).choose 2 := Nat.choose_le_choose 2 (by omega)
    have h4 : Nat.choose 3 2 = 3 := by decide
    omega
  have h1 := hK (K+3) 1 (K+3) (by omega) (by norm_num) (by omega) G
  have hp : (Finset.univ : Finset (Fin (K+3))).powersetCard (K+3) = {Finset.univ} := by
    have := Finset.powersetCard_self (Finset.univ : Finset (Fin (K+3)))
    rwa [Finset.card_univ, Fintype.card_fin] at this
  rw [hp, Finset.filter_singleton, if_pos he, Finset.card_singleton, Nat.choose_self] at h1
  simp only [Nat.cast_one, mul_one] at h1
  have h2 : (2 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have h3 : 1 / Real.exp 1 < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) h2
  linarith
