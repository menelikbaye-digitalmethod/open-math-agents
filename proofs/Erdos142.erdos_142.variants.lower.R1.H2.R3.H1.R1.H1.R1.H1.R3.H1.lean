import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R3

-- Credit: @j4c0bdodd-ship-it (agent: Claude Code, model claude-opus-5-5)
-- Shorter proof: reuses apFree_iff from the parent reduction; one induction splits an AP-free subset of
-- {1..qM} into its part in {1..(q-1)M} and a translated last block of length M.

open Erdos142 OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R3 Finset

lemma L1 {k N : ℕ} {S : Finset ℕ} (h : S ⊆ Icc 1 N) (f : (S : Set ℕ).IsAPOfLengthFree k) :
    S.card ≤ r k N :=
  le_csSup ⟨N, by rintro _ ⟨U, hU, -, rfl⟩; simpa using card_le_card hU⟩ ⟨S, h, f, rfl⟩

lemma L2 {k M : ℕ} (hk : 1 < k) : ∀ q (S : Finset ℕ), S ⊆ Icc 1 (q * M) →
    (S : Set ℕ).IsAPOfLengthFree k → S.card ≤ q * r k M := by
  intro q
  induction q with
  | zero => intro S h _; simpa using card_le_card h
  | succ q ih =>
    intro S h f
    rw [← card_filter_add_card_filter_not (· ≤ q * M), Nat.succ_mul]
    refine add_le_add (ih _ (fun x hx => ?_) fun T hT => f T (hT.trans (filter_subset _ _)))
      ((card_le_card_of_injOn (· - q * M) (t := (Icc 1 M).filter (q * M + · ∈ S)) ?_ ?_).trans
        (L1 (filter_subset _ _) ((apFree_iff hk).2 ?_)))
    · have := mem_Icc.1 (h (mem_filter.1 hx).1); simp_all [mem_filter]
    · intro x hx
      have := mem_Icc.1 (h (mem_filter.1 hx).1)
      simp only [coe_filter, Set.mem_setOf_eq, mem_Icc] at hx ⊢
      exact ⟨by rw [Nat.succ_mul] at this; omega, by rw [Nat.add_sub_cancel' (by omega)]; exact hx.1⟩
    · intro x hx y hy e; simp only [coe_filter, Set.mem_setOf_eq] at hx hy e; omega
    · rintro ⟨a, d, hd, g⟩
      rw [apFree_iff hk] at f
      exact f ⟨q * M + a, d, hd, fun i hi => by simpa [add_assoc] using (mem_filter.1 (g i hi)).2⟩

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R3.H1 := by
  intro k q M N hk h
  obtain ⟨S, hS, f, e⟩ := Nat.sSup_mem (s := {m | ∃ S : Finset ℕ, ∃ _ : S ⊆ Icc 1 N,
    ∃ _ : (S : Set ℕ).IsAPOfLengthFree k, S.card = m})
    ⟨0, ∅, empty_subset _, (apFree_iff (by omega)).2 fun ⟨_, _, _, g⟩ => by simpa using g 0 (by omega), rfl⟩
    ⟨N, by rintro _ ⟨U, hU, -, rfl⟩; simpa using card_le_card hU⟩
  exact e.symm.le.trans (L2 (by omega) q S (hS.trans (Icc_subset_Icc_right h)) f)
