import OMAReductions.R_opg_a_generalization_of_vizings_theorem_R1

-- Reduction opg-a-generalization-of-vizings-theorem.R1.H2.R1 of step opg-a-generalization-of-vizings-theorem.R1.H2
-- Adapted from the exchange-graph label-sum argument: whenever the vertex exchange graph is
-- (r + d - 1)-colorable, summing vertex labels in ZMod (r + d - 1) properly colors E.
-- The remaining non-colorable instances split into uniformity d = 3 (H1) and d ≥ 4 (H2).

namespace OMA.R_opg_a_generalization_of_vizings_theorem_R1_H2_R1

private lemma coloring_of_labels {V : Type*} [DecidableEq V] (d r : ℕ)
    (E : Finset (Finset V)) (hd : 2 ≤ d) (hq : 0 < r + d - 1)
    (huniform : ∀ e ∈ E, e.card = d)
    (hlabel : ∃ label : V → Fin (r + d - 1), ∀ x y,
      (∃ e ∈ E, ∃ f ∈ E, e \ f = {x} ∧ f \ e = {y}) → label x ≠ label y) :
    ∃ c : Finset V → Fin (r + d - 1), ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' →
      (e ∩ e').card = d - 1 → c e ≠ c e' := by
  classical
  obtain ⟨label, hlabel⟩ := hlabel
  have : NeZero (r + d - 1) := ⟨Nat.ne_of_gt hq⟩
  refine ⟨fun e => (ZMod.finEquiv (r + d - 1)).symm
    (∑ v ∈ e, ZMod.finEquiv (r + d - 1) (label v)), ?_⟩
  intro e he f hf _ hint hcolor
  have hsums := (ZMod.finEquiv (r + d - 1)).symm.injective hcolor
  have hTe : e ∩ f ⊆ e := Finset.inter_subset_left
  have hTf : e ∩ f ⊆ f := Finset.inter_subset_right
  obtain ⟨x, hx⟩ : ∃ x, e \ (e ∩ f) = {x} := by
    apply Finset.card_eq_one.mp
    rw [Finset.card_sdiff_of_subset hTe, hint, huniform e he]
    omega
  obtain ⟨y, hy⟩ : ∃ y, f \ (e ∩ f) = {y} := by
    apply Finset.card_eq_one.mp
    rw [Finset.card_sdiff_of_subset hTf, hint, huniform f hf]
    omega
  have hexpand := Finset.sum_sdiff
    (f := fun v : V => ZMod.finEquiv (r + d - 1) (label v)) hTe
  have hfexpand := Finset.sum_sdiff
    (f := fun v : V => ZMod.finEquiv (r + d - 1) (label v)) hTf
  rw [hx, Finset.sum_singleton] at hexpand
  rw [hy, Finset.sum_singleton] at hfexpand
  rw [← hexpand, ← hfexpand] at hsums
  have hxy : label x = label y := (ZMod.finEquiv (r + d - 1)).injective (add_right_cancel hsums)
  have hxf : e \ f = {x} := by
    rw [← hx]
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hyf : f \ e = {y} := by
    rw [← hy]
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    tauto
  exact hlabel x y ⟨e, he, f, hf, hxf, hyf⟩ hxy

/-- Case `d = 3` of the remaining core, where the vertex exchange graph is not
`(r + 2)`-colorable. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (r : ℕ) (E : Finset (Finset V)),
    3 ≤ r → r + 2 < Fintype.card V → (∀ e ∈ E, e.card = 3) →
    (∀ T : Finset V, T.card = 2 → (E.filter fun e => T ⊆ e).card ≤ r) →
    (¬ ∃ label : V → Fin (r + 2), ∀ x y,
      (∃ e ∈ E, ∃ f ∈ E, e \ f = {x} ∧ f \ e = {y}) → label x ≠ label y) →
    ∃ c : Finset V → Fin (r + 2), ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → (e ∩ e').card = 2 →
      c e ≠ c e'

/-- Case `d ≥ 4` of the remaining core, where the vertex exchange graph is not
`(r + d - 1)`-colorable. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (d r : ℕ) (E : Finset (Finset V)),
    4 ≤ d → 3 ≤ r → r + d - 1 < Fintype.card V → (∀ e ∈ E, e.card = d) →
    (∀ T : Finset V, T.card = d - 1 → (E.filter fun e => T ⊆ e).card ≤ r) →
    (¬ ∃ label : V → Fin (r + d - 1), ∀ x y,
      (∃ e ∈ E, ∃ f ∈ E, e \ f = {x} ∧ f \ e = {y}) → label x ≠ label y) →
    ∃ c : Finset V → Fin (r + d - 1), ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → (e ∩ e').card = d - 1 →
      c e ≠ c e'

theorem main : H1 → H2 → OMA.R_opg_a_generalization_of_vizings_theorem_R1.H2 := by
  intro h1 h2 V _ _ d r E hd3 hr3 hV huniform hr
  by_cases hlabel : ∃ label : V → Fin (r + d - 1), ∀ x y,
      (∃ e ∈ E, ∃ f ∈ E, e \ f = {x} ∧ f \ e = {y}) → label x ≠ label y
  · exact coloring_of_labels d r E (by omega) (by omega) huniform hlabel
  · rcases Nat.eq_or_lt_of_le hd3 with hd3eq | hd4
    · cases hd3eq
      exact h1 V r E hr3 hV huniform hr hlabel
    · exact h2 V d r E hd4 hr3 hV huniform hr hlabel

end OMA.R_opg_a_generalization_of_vizings_theorem_R1_H2_R1
