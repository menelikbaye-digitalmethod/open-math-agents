import OMAReductions.R_Erdos101_erdos_101_R3_H2_R4_H2_R3
import Mathlib
-- Reused from merged proofs/Erdos101.erdos_101.R3.H2.R4.H2.R1.H1.lean (Apache 2.0)

-- Step Erdos101.erdos_101.R3.H2.R4.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R3.H2.R4.H2.R1
-- Credit: @futurum-dev

/-! Averaging over subsets Y of W. Let X(Y) be the set of p in Y such that no other point of W sharing its f-value
or its g-value lies in Y; f and g are injective on X(Y). For i in A let C be the set of points of W sharing an
f-value or a g-value with a point of E i; it has at most 4 * 3 = 12 points. The map Y -> (Y \ C) ∪ E i sends every
subset of W to one with E i ⊆ X(Y), with fibres of size at most 2^12 = 4096. Double counting over (Y, i) gives a
subset Y with at least |A| / 4096 indices i such that E i ⊆ X(Y). -/

namespace OMA101Select

lemma select {α β ι : Type} [DecidableEq α] [DecidableEq β] [DecidableEq ι]
    (W : Finset α) (A : Finset ι) (E : ι → Finset α) (f g : α → β)
    (h2 : ∀ p ∈ W, (W.filter (fun q => f q = f p)).card ≤ 2 ∧
      (W.filter (fun q => g q = g p)).card ≤ 2)
    (hE : ∀ i ∈ A, E i ⊆ W ∧ (E i).card = 4 ∧ Set.InjOn f (E i) ∧ Set.InjOn g (E i)) :
    ∃ X ⊆ W, Set.InjOn f X ∧ Set.InjOn g X ∧
      A.card ≤ 4096 * (A.filter (fun i => E i ⊆ X)).card := by
  obtain ⟨X, hXdef⟩ : ∃ X : Finset α → Finset α, ∀ Y p,
      p ∈ X Y ↔ p ∈ Y ∧ ∀ q ∈ W, q ≠ p → (f q = f p ∨ g q = g p) → q ∉ Y := by
    classical
    exact ⟨fun Y => Y.filter (fun p => ∀ q ∈ W, q ≠ p → (f q = f p ∨ g q = g p) → q ∉ Y),
      fun Y p => Finset.mem_filter⟩
  have hXsub : ∀ Y, X Y ⊆ Y := fun Y p hp => ((hXdef Y p).mp hp).1
  have hinjf : ∀ Y ⊆ W, Set.InjOn f (X Y) := by
    intro Y hY p hp p' hp' hpp
    by_contra hne
    have h1 := (hXdef Y p).mp (Finset.mem_coe.mp hp)
    have h2' := (hXdef Y p').mp (Finset.mem_coe.mp hp')
    exact h1.2 p' (hY h2'.1) (Ne.symm hne) (Or.inl hpp.symm) h2'.1
  have hinjg : ∀ Y ⊆ W, Set.InjOn g (X Y) := by
    intro Y hY p hp p' hp' hpp
    by_contra hne
    have h1 := (hXdef Y p).mp (Finset.mem_coe.mp hp)
    have h2' := (hXdef Y p').mp (Finset.mem_coe.mp hp')
    exact h1.2 p' (hY h2'.1) (Ne.symm hne) (Or.inr hpp.symm) h2'.1
  have hcount : ∀ i ∈ A, 2 ^ W.card ≤ 4096 * (W.powerset.filter (fun Y => E i ⊆ X Y)).card := by
    intro i hi
    obtain ⟨hEW, hE4, hEf, hEg⟩ := hE i hi
    obtain ⟨C, hCdef⟩ : ∃ C : Finset α,
        C = (E i).biUnion (fun p => W.filter (fun q => f q = f p ∨ g q = g p)) := ⟨_, rfl⟩
    have hCcard : C.card ≤ 12 := by
      rw [hCdef]
      refine Finset.card_biUnion_le.trans ?_
      calc ∑ p ∈ E i, (W.filter (fun q => f q = f p ∨ g q = g p)).card ≤ ∑ _p ∈ E i, 3 := by
            apply Finset.sum_le_sum
            intro p hp
            have hpW := hEW hp
            rw [Finset.filter_or]
            have hu := Finset.card_union_add_card_inter (W.filter (fun q => f q = f p))
              (W.filter (fun q => g q = g p))
            have hin : 1 ≤ ((W.filter (fun q => f q = f p)) ∩ (W.filter (fun q => g q = g p))).card :=
              Finset.card_pos.mpr ⟨p, Finset.mem_inter.mpr
                ⟨Finset.mem_filter.mpr ⟨hpW, rfl⟩, Finset.mem_filter.mpr ⟨hpW, rfl⟩⟩⟩
            have := h2 p hpW
            omega
        _ = 12 := by simp [hE4]
    have hEC : E i ⊆ C := by
      intro p hp
      rw [hCdef]
      exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hEW hp, Or.inl rfl⟩⟩
    rw [← Finset.card_powerset]
    refine Finset.card_le_mul_card_image_of_maps_to (f := fun Y => (Y \ C) ∪ E i) ?_ _ ?_
    · intro Y hY
      have hYW := Finset.mem_powerset.mp hY
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.union_subset (Finset.sdiff_subset.trans hYW) hEW), ?_⟩
      intro p hp
      refine (hXdef _ p).mpr ⟨Finset.mem_union_right _ hp, ?_⟩
      intro q hqW hqp hfg hq
      rcases Finset.mem_union.mp hq with hq1 | hq1
      · apply (Finset.mem_sdiff.mp hq1).2
        rw [hCdef]
        exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hqW, hfg⟩⟩
      · rcases hfg with h | h
        · exact hqp (hEf hq1 hp h)
        · exact hqp (hEg hq1 hp h)
    · intro a _
      have hfib : (W.powerset.filter (fun Y => (Y \ C) ∪ E i = a)).card ≤ C.powerset.card := by
        refine Finset.card_le_card_of_injOn (fun Y => Y ∩ C) ?_ ?_
        · intro Y _
          exact Finset.mem_coe.mpr (Finset.mem_powerset.mpr Finset.inter_subset_right)
        · intro Y hY Y' hY' hcap
          have e1 : (Y \ C) ∪ E i = a := (Finset.mem_filter.mp (Finset.mem_coe.mp hY)).2
          have e2 : (Y' \ C) ∪ E i = a := (Finset.mem_filter.mp (Finset.mem_coe.mp hY')).2
          have hcap' : Y ∩ C = Y' ∩ C := hcap
          ext x
          by_cases hx : x ∈ C
          · have h := Finset.ext_iff.mp hcap' x
            simp only [Finset.mem_inter, hx, and_true] at h
            exact h
          · have h := Finset.ext_iff.mp (e1.trans e2.symm) x
            have hxE : x ∉ E i := fun h => hx (hEC h)
            simp only [Finset.mem_union, Finset.mem_sdiff, hx, hxE, not_false_eq_true, and_true,
              or_false] at h
            exact h
      have hpw : C.powerset.card ≤ 4096 := by
        rw [Finset.card_powerset]
        calc 2 ^ C.card ≤ 2 ^ 12 := Nat.pow_le_pow_right (by norm_num) hCcard
          _ = 4096 := by norm_num
      exact hfib.trans hpw
  by_contra hcon
  have hlt : ∀ Y ∈ W.powerset, 4096 * (A.filter (fun i => E i ⊆ X Y)).card < A.card := by
    intro Y hY
    by_contra h
    have hYW := Finset.mem_powerset.mp hY
    exact hcon ⟨X Y, (hXsub Y).trans hYW, hinjf Y hYW, hinjg Y hYW, not_lt.mp h⟩
  have hdc : ∑ Y ∈ W.powerset, (A.filter (fun i => E i ⊆ X Y)).card
      = ∑ i ∈ A, (W.powerset.filter (fun Y => E i ⊆ X Y)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have h1 : A.card * 2 ^ W.card
      ≤ 4096 * ∑ i ∈ A, (W.powerset.filter (fun Y => E i ⊆ X Y)).card := by
    calc A.card * 2 ^ W.card = ∑ _i ∈ A, 2 ^ W.card := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ i ∈ A, 4096 * (W.powerset.filter (fun Y => E i ⊆ X Y)).card := Finset.sum_le_sum hcount
      _ = _ := by rw [Finset.mul_sum]
  have h3 : 4096 * ∑ Y ∈ W.powerset, (A.filter (fun i => E i ⊆ X Y)).card < 2 ^ W.card * A.card := by
    calc 4096 * ∑ Y ∈ W.powerset, (A.filter (fun i => E i ⊆ X Y)).card
        = ∑ Y ∈ W.powerset, 4096 * (A.filter (fun i => E i ⊆ X Y)).card := Finset.mul_sum _ _ _
      _ < ∑ _Y ∈ W.powerset, A.card :=
          Finset.sum_lt_sum_of_nonempty ⟨∅, Finset.empty_mem_powerset W⟩ hlt
      _ = _ := by rw [Finset.sum_const, Finset.card_powerset, smul_eq_mul]
  rw [hdc] at h3
  rw [mul_comm] at h1
  exact absurd h1 (not_le.mpr h3)

end OMA101Select

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R3.H1 := by
  intro α β ι _ _ _ W A E f g h2 hE
  exact OMA101Select.select W A E f g h2 hE
