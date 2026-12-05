import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R1

-- Step Erdos101.erdos_101.R1.H1.R1.H1.R1.H2.R3.H3.R1.H1
-- Credit: @dogaozden
-- Minimum-degree pruning with tau = eta/2: while some point p has degree below c = tau*|S|,
-- delete all triples through p and p itself; the invariant c*|V| < |U| survives, so U stays nonempty.

open EuclideanGeometry
open scoped Classical

theorem ocprune_aux (c : ℝ) (hc : 0 ≤ c) : ∀ (k : ℕ) (V : Finset ℝ²), V.card = k →
    ∀ U : Finset (ℝ² × ℝ² × ℝ²), (∀ e ∈ U, e.1 ∈ V ∧ e.2.1 ∈ V ∧ e.2.2 ∈ V) →
    c * V.card < U.card →
    ∃ U' ⊆ U, U'.Nonempty ∧ ∀ e ∈ U', ∀ p ∈ ({e.1, e.2.1, e.2.2} : Finset ℝ²),
      c ≤ ((U'.filter fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2).card : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro V hV U hU hlt
    exfalso
    rw [hV] at hlt
    simp only [Nat.cast_zero, mul_zero, Nat.cast_pos, Finset.card_pos] at hlt
    obtain ⟨e, he⟩ := hlt
    have h1 := (hU e he).1
    rw [Finset.card_eq_zero.mp hV] at h1
    exact Finset.notMem_empty _ h1
  | succ k ih =>
    intro V hV U hU hlt
    by_cases hall : ∀ e ∈ U, ∀ p ∈ ({e.1, e.2.1, e.2.2} : Finset ℝ²),
        c ≤ ((U.filter fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2).card : ℝ)
    · refine ⟨U, Finset.Subset.refl _, ?_, hall⟩
      rw [← Finset.card_pos]
      have : (0 : ℝ) < U.card := lt_of_le_of_lt (mul_nonneg hc (Nat.cast_nonneg _)) hlt
      exact_mod_cast this
    · push_neg at hall
      obtain ⟨e, he, p, hp, hdeg⟩ := hall
      have hpV : p ∈ V := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl
        · exact (hU e he).1
        · exact (hU e he).2.1
        · exact (hU e he).2.2
      set U1 := U.filter (fun t => ¬ (p = t.1 ∨ p = t.2.1 ∨ p = t.2.2)) with hU1
      have hcard : (U.filter fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2).card + U1.card = U.card :=
        Finset.card_filter_add_card_filter_not _
      have hcardR : (((U.filter fun t => p = t.1 ∨ p = t.2.1 ∨ p = t.2.2).card : ℕ) : ℝ) +
          (U1.card : ℝ) = U.card := by exact_mod_cast hcard
      have hV1 : (V.erase p).card = k := by
        rw [Finset.card_erase_of_mem hpV, hV]; rfl
      have hU1V : ∀ t ∈ U1, t.1 ∈ V.erase p ∧ t.2.1 ∈ V.erase p ∧ t.2.2 ∈ V.erase p := by
        intro t ht
        rw [hU1, Finset.mem_filter] at ht
        obtain ⟨htU, hnp⟩ := ht
        push_neg at hnp
        obtain ⟨h1, h2, h3⟩ := hU t htU
        exact ⟨Finset.mem_erase.mpr ⟨Ne.symm hnp.1, h1⟩, Finset.mem_erase.mpr ⟨Ne.symm hnp.2.1, h2⟩,
          Finset.mem_erase.mpr ⟨Ne.symm hnp.2.2, h3⟩⟩
      have hlt1 : c * (V.erase p).card < U1.card := by
        rw [hV1]
        rw [hV] at hlt
        push_cast at hlt
        linarith
      obtain ⟨U', hU's, hne, hgood⟩ := ih (V.erase p) hV1 U1 hU1V hlt1
      exact ⟨U', hU's.trans (Finset.filter_subset _ _), hne, hgood⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R3_H3_R1.H1 := by
  intro η hη
  refine ⟨η / 2, by positivity, ?_⟩
  intro S T hS hT hcard
  have hn : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  apply ocprune_aux (η / 2 * S.card) (by positivity) S.card S rfl T hT
  have : (0 : ℝ) < η * (S.card : ℝ) ^ 2 := by positivity
  nlinarith
