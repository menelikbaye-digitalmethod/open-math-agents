import OMAStatements.S_mo_278339
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_278339.main := by
  intro r l k t hr hrk hkl ht htr
  constructor
  · intro D U V hD hM hU
    obtain ⟨hUr, hUne, hVne, hVeq, -⟩ := hM
    have hsub : U.biUnion D ⊆ Finset.range l := by
      intro x hx
      simp only [Finset.mem_biUnion] at hx
      obtain ⟨i, hi, hx⟩ := hx
      exact (hD i (hUr hi)).1 hx
    have hcard : (U.biUnion D).card ≤ t * (l - k) := by
      calc (U.biUnion D).card ≤ ∑ i ∈ U, (D i).card := Finset.card_biUnion_le
        _ = ∑ i ∈ U, (l - k) := Finset.sum_congr rfl (fun i hi => (hD i (hUr hi)).2)
        _ = t * (l - k) := by simp [hU]
    have hV : V.card + (U.biUnion D).card = l := by
      rw [hVeq, Finset.card_sdiff_add_card_eq_card hsub, Finset.card_range]
    have hV1 : 1 ≤ V.card := hVne.card_pos
    unfold OMA.S_mo_278339.bound
    rw [hU]
    apply Nat.mul_le_mul_left
    apply max_le hV1
    omega
  · obtain ⟨m, hm⟩ : ∃ m, m = l - k := ⟨_, rfl⟩
    obtain ⟨s, hs⟩ : ∃ s, s = max 1 (l - t * m) := ⟨_, rfl⟩
    obtain ⟨n, hn⟩ : ∃ n, n = l - s := ⟨_, rfl⟩
    have hm1 : 1 ≤ m := by omega
    have hs1 : 1 ≤ s := hs ▸ le_max_left _ _
    have hs2 : l - t * m ≤ s := hs ▸ le_max_right _ _
    have hs3 : s = 1 ∨ s = l - t * m := by
      rcases le_total 1 (l - t * m) with h | h
      · right; rw [hs]; exact max_eq_right h
      · left; rw [hs]; exact max_eq_left h
    have hmt : m ≤ t * m := Nat.le_mul_of_pos_left m ht
    have hsl : s ≤ l := by omega
    have hmn : m ≤ n := by omega
    have hnP : n ≤ t * m := by omega
    have hnl : n < l := by omega
    let a : ℕ → ℕ := fun i => min (i * m) (n - m)
    have ha : ∀ i, a i ≤ n - m := fun i => min_le_right _ _
    let D : ℕ → Finset ℕ := fun i =>
      if i < t then Finset.Ico (a i) (a i + m) else Finset.Ico (l - m) l
    have hUD : (Finset.range t).biUnion D = Finset.range n := by
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro ⟨i, hi, hx⟩
        simp only [D, hi, if_true, Finset.mem_Ico] at hx
        have := ha i
        omega
      · intro hx
        have hxt : x / m < t := (Nat.div_lt_iff_lt_mul hm1).mpr (by omega)
        refine ⟨x / m, hxt, ?_⟩
        simp only [D, hxt, if_true, Finset.mem_Ico]
        have h1 := Nat.div_add_mod x m
        have h2 := Nat.mod_lt x (show m > 0 by omega)
        have h3 : m * (x / m) = x / m * m := Nat.mul_comm _ _
        simp only [a]
        rcases le_total (x / m * m) (n - m) with h | h
        · rw [min_eq_left h]; omega
        · rw [min_eq_right h]; omega
    refine ⟨D, Finset.range t, Finset.range l \ Finset.range n, ?_, ?_, ?_, ?_⟩
    · intro i hi
      by_cases h : i < t
      · simp only [D, h, if_true]
        have := ha i
        refine ⟨?_, ?_⟩
        · intro x hx
          simp only [Finset.mem_Ico] at hx
          simp only [Finset.mem_range]
          omega
        · rw [Nat.card_Ico]; omega
      · simp only [D, h, if_false]
        refine ⟨?_, ?_⟩
        · intro x hx
          simp only [Finset.mem_Ico] at hx
          simp only [Finset.mem_range]
          omega
        · rw [Nat.card_Ico]; omega
    · refine ⟨Finset.range_subset_range.mpr htr, ⟨0, by simp; omega⟩, ⟨l - 1, by simp; omega⟩,
        by rw [hUD], ?_⟩
      intro i hi hdisj
      by_contra hit
      have hit' : ¬ i < t := by simpa using hit
      have h1 : l - 1 ∈ D i := by
        simp only [D, hit', if_false, Finset.mem_Ico]; omega
      have h2 : l - 1 ∈ Finset.range l \ Finset.range n := by simp; omega
      exact Finset.disjoint_left.mp hdisj h1 h2
    · exact Finset.card_range t
    · have hc : (Finset.range l \ Finset.range n).card + (Finset.range n).card = l := by
        rw [Finset.card_sdiff_add_card_eq_card (Finset.range_subset_range.mpr hnl.le), Finset.card_range]
      rw [Finset.card_range] at hc
      unfold OMA.S_mo_278339.bound
      rw [Finset.card_range, ← hm, ← hs]
      congr 1
      omega
