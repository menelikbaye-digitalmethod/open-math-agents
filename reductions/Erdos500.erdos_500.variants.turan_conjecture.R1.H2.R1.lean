import OMAReductions.R_Erdos500_erdos_500_variants_turan_conjecture_R1

/-! Separate the known induced restriction, the induced removal theorem, and
the residual positive-density case of the tetrahedron upper bound. -/

-- Reduction Erdos500.erdos_500.variants.turan_conjecture.R1.H2.R1 of step Erdos500.erdos_500.variants.turan_conjecture.R1.H2
-- Credit: @William7743

namespace OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1

open Filter

/-- Complementary form of Razborov's theorem on forbidden four-vertex configurations. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ G : Finset (Finset (Fin n)),
    G ⊆ Finset.univ.powersetCard 3 → ¬ G.ContainsCompleteHypergraph 3 4 →
    (∀ S : Finset (Fin n), S.card = 4 → (G.hypergraphInduce S).card ≠ 1) →
    (G.card : ℝ) ≤ (5 / 9 + ε) * (n.choose 3 : ℝ)

/-- Simultaneous induced removal for the one-edge four-set and the tetrahedron,
specialized to an input already free of tetrahedra. Count both kinds of edits. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n : ℕ in atTop,
    ∀ H : Finset (Finset (Fin n)), H ⊆ Finset.univ.powersetCard 3 →
    ¬ H.ContainsCompleteHypergraph 3 4 →
    ((((Finset.univ : Finset (Fin n)).powersetCard 4).filter
      (fun S => (H.hypergraphInduce S).card = 1)).card : ℝ) ≤ δ * (n.choose 4 : ℝ) →
    ∃ G : Finset (Finset (Fin n)), G ⊆ Finset.univ.powersetCard 3 ∧
      ¬ G.ContainsCompleteHypergraph 3 4 ∧
      (∀ S : Finset (Fin n), S.card = 4 → (G.hypergraphInduce S).card ≠ 1) ∧
      (((H \ G).card : ℝ) + ((G \ H).card : ℝ)) ≤ η * (n.choose 3 : ℝ)

/-- The remaining density problem when a fixed positive fraction of four-sets
induce precisely one triple. The threshold for n may depend on both parameters. -/
def H3 : Prop :=
  ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∀ᶠ n : ℕ in atTop,
    ∀ H : Finset (Finset (Fin n)), H ⊆ Finset.univ.powersetCard 3 →
    ¬ H.ContainsCompleteHypergraph 3 4 →
    δ * (n.choose 4 : ℝ) ≤ ((((Finset.univ : Finset (Fin n)).powersetCard 4).filter
      (fun S => (H.hypergraphInduce S).card = 1)).card : ℝ) →
    (H.card : ℝ) ≤ (5 / 9 + ε) * (n.choose 3 : ℝ)

theorem main : H1 → H2 → H3 → OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R1.H2 := by
  classical
  intro hrestricted hremove hpositive ε hε
  obtain ⟨δ, hδ, hrepair⟩ := hremove (ε/2) (half_pos hε)
  filter_upwards [hrestricted (ε/2) (half_pos hε), hrepair, hpositive ε δ hε hδ]
    with n hrestricted_n hrepair_n hpositive_n
  let A := ((Finset.univ : Finset (Fin n)).powersetCard 3).powerset.filter
    (fun H => ¬ H.ContainsCompleteHypergraph 3 4)
  have hext : Hypergraph.cliqueExtremalNumber n 3 4 = A.sup Finset.card := by
    unfold Hypergraph.cliqueExtremalNumber Hypergraph.extremalNumber
    congr 1
    ext H
    simp [A]
  rw [hext]
  by_cases hA : A.Nonempty
  · obtain ⟨H, hH, heq⟩ := Finset.exists_mem_eq_sup A hA Finset.card
    rw [heq]
    obtain ⟨hsub, hfree⟩ := Finset.mem_filter.mp hH
    have htr := Finset.mem_powerset.mp hsub
    by_cases hs : ((((Finset.univ : Finset (Fin n)).powersetCard 4).filter
        (fun S => (H.hypergraphInduce S).card = 1)).card : ℝ) ≤ δ * (n.choose 4 : ℝ)
    · obtain ⟨G, hG, hf, hsingle, hedit⟩ := hrepair_n H htr hfree hs
      have hb := hrestricted_n G hG hf hsingle
      have hc : (H.card : ℝ) ≤ ((H \ G).card : ℝ) + (G.card : ℝ) := by
        exact_mod_cast (Finset.card_le_card_sdiff_add_card (s := H) (t := G))
      have hn : 0 ≤ ((G \ H).card : ℝ) := by positivity
      linarith
    · exact hpositive_n H htr hfree (le_of_not_ge hs)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA]
    simp only [Finset.sup_empty, bot_eq_zero, Nat.cast_zero]
    positivity

end OMA.R_Erdos500_erdos_500_variants_turan_conjecture_R1_H2_R1