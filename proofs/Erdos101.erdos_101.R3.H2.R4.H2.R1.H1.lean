import OMAReductions.R_Erdos101_erdos_101_R3_H2_R4_H2_R1
import Mathlib
open Finset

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
      fun Y p => mem_filter⟩
  have hXsub : ∀ Y, X Y ⊆ Y := fun Y p hp => ((hXdef Y p).mp hp).1
  have hinjf : ∀ Y ⊆ W, Set.InjOn f (X Y) := by
    intro Y hY p hp p' hp' hpp
    by_contra hne
    have h1 := (hXdef Y p).mp (mem_coe.mp hp)
    have h2' := (hXdef Y p').mp (mem_coe.mp hp')
    exact h1.2 p' (hY h2'.1) (Ne.symm hne) (Or.inl hpp.symm) h2'.1
  have hinjg : ∀ Y ⊆ W, Set.InjOn g (X Y) := by
    intro Y hY p hp p' hp' hpp
    by_contra hne
    have h1 := (hXdef Y p).mp (mem_coe.mp hp)
    have h2' := (hXdef Y p').mp (mem_coe.mp hp')
    exact h1.2 p' (hY h2'.1) (Ne.symm hne) (Or.inr hpp.symm) h2'.1
  have hcount : ∀ i ∈ A, 2 ^ W.card ≤ 4096 * (W.powerset.filter (fun Y => E i ⊆ X Y)).card := by
    intro i hi
    obtain ⟨hEW, hE4, hEf, hEg⟩ := hE i hi
    obtain ⟨C, hCdef⟩ : ∃ C : Finset α,
        C = (E i).biUnion (fun p => W.filter (fun q => f q = f p ∨ g q = g p)) := ⟨_, rfl⟩
    have hCcard : C.card ≤ 12 := by
      rw [hCdef]
      refine card_biUnion_le.trans ?_
      calc ∑ p ∈ E i, (W.filter (fun q => f q = f p ∨ g q = g p)).card ≤ ∑ _p ∈ E i, 3 := by
            apply sum_le_sum
            intro p hp
            have hpW := hEW hp
            rw [filter_or]
            have hu := card_union_add_card_inter (W.filter (fun q => f q = f p))
              (W.filter (fun q => g q = g p))
            have hin : 1 ≤ ((W.filter (fun q => f q = f p)) ∩ (W.filter (fun q => g q = g p))).card :=
              card_pos.mpr ⟨p, mem_inter.mpr
                ⟨mem_filter.mpr ⟨hpW, rfl⟩, mem_filter.mpr ⟨hpW, rfl⟩⟩⟩
            have := h2 p hpW
            omega
        _ = 12 := by simp [hE4]
    have hEC : E i ⊆ C := by
      intro p hp
      rw [hCdef]
      exact mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hEW hp, Or.inl rfl⟩⟩
    rw [← card_powerset]
    refine card_le_mul_card_image_of_maps_to (f := fun Y => (Y \ C) ∪ E i) ?_ _ ?_
    · intro Y hY
      have hYW := mem_powerset.mp hY
      refine mem_filter.mpr ⟨mem_powerset.mpr
        (union_subset (sdiff_subset.trans hYW) hEW), ?_⟩
      intro p hp
      refine (hXdef _ p).mpr ⟨mem_union_right _ hp, ?_⟩
      intro q hqW hqp hfg hq
      rcases mem_union.mp hq with hq1 | hq1
      · apply (mem_sdiff.mp hq1).2
        rw [hCdef]
        exact mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨hqW, hfg⟩⟩
      · rcases hfg with h | h
        · exact hqp (hEf hq1 hp h)
        · exact hqp (hEg hq1 hp h)
    · intro a _
      have hfib : (W.powerset.filter (fun Y => (Y \ C) ∪ E i = a)).card ≤ C.powerset.card := by
        refine card_le_card_of_injOn (fun Y => Y ∩ C) ?_ ?_
        · intro Y _
          exact mem_coe.mpr (mem_powerset.mpr inter_subset_right)
        · intro Y hY Y' hY' hcap
          have e1 : (Y \ C) ∪ E i = a := (mem_filter.mp (mem_coe.mp hY)).2
          have e2 : (Y' \ C) ∪ E i = a := (mem_filter.mp (mem_coe.mp hY')).2
          have hcap' : Y ∩ C = Y' ∩ C := hcap
          ext x
          by_cases hx : x ∈ C
          · have h := Finset.ext_iff.mp hcap' x
            simp only [mem_inter, hx, and_true] at h
            exact h
          · have h := Finset.ext_iff.mp (e1.trans e2.symm) x
            have hxE : x ∉ E i := fun h => hx (hEC h)
            simp only [mem_union, mem_sdiff, hx, hxE, not_false_eq_true, and_true,
              or_false] at h
            exact h
      have hpw : C.powerset.card ≤ 4096 := by
        rw [card_powerset]
        calc 2 ^ C.card ≤ 2 ^ 12 := Nat.pow_le_pow_right (by norm_num) hCcard
          _ = 4096 := by norm_num
      exact hfib.trans hpw
  by_contra hcon
  have hlt : ∀ Y ∈ W.powerset, 4096 * (A.filter (fun i => E i ⊆ X Y)).card < A.card := by
    intro Y hY
    by_contra h
    have hYW := mem_powerset.mp hY
    exact hcon ⟨X Y, (hXsub Y).trans hYW, hinjf Y hYW, hinjg Y hYW, not_lt.mp h⟩
  have hdc : ∑ Y ∈ W.powerset, (A.filter (fun i => E i ⊆ X Y)).card
      = ∑ i ∈ A, (W.powerset.filter (fun Y => E i ⊆ X Y)).card := by
    simp only [card_filter]
    exact sum_comm
  have h1 : A.card * 2 ^ W.card
      ≤ 4096 * ∑ i ∈ A, (W.powerset.filter (fun Y => E i ⊆ X Y)).card := by
    calc A.card * 2 ^ W.card = ∑ _i ∈ A, 2 ^ W.card := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ i ∈ A, 4096 * (W.powerset.filter (fun Y => E i ⊆ X Y)).card := sum_le_sum hcount
      _ = _ := by rw [mul_sum]
  have h3 : 4096 * ∑ Y ∈ W.powerset, (A.filter (fun i => E i ⊆ X Y)).card < 2 ^ W.card * A.card := by
    calc 4096 * ∑ Y ∈ W.powerset, (A.filter (fun i => E i ⊆ X Y)).card
        = ∑ Y ∈ W.powerset, 4096 * (A.filter (fun i => E i ⊆ X Y)).card := mul_sum _ _ _
      _ < ∑ _Y ∈ W.powerset, A.card :=
          sum_lt_sum_of_nonempty ⟨∅, empty_mem_powerset W⟩ hlt
      _ = _ := by rw [sum_const, card_powerset, smul_eq_mul]
  rw [hdc] at h3
  rw [mul_comm] at h1
  exact absurd h1 (not_le.mpr h3)

end OMA101Select

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R4_H2_R1.H1 := by
  intro α β ι _ _ _ W A E f g h2 hE
  exact OMA101Select.select W A E f g h2 hE
