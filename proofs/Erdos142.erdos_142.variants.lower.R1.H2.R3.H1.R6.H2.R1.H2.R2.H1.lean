import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6_H2_R1_H2_R2
import Mathlib

/-!
# Counting progressions by their common difference

Step H1 of reduction R1.H2.R3.H1.R6.H2.R1.H2.R2 of Erdős 142 (reduction by @drdedge): for j ≥ 3,
m ≥ 1 and S ⊆ [1, 2^m], the number of pairs (a, d) in S × [1, 2^m] with a + i d in S for all
i < j equals the sum over d ≤ 2^(m-1) of the number of such a, and the same with one more
term. Elementary bookkeeping.

Proof. If a and a + 2d lie in [1, 2^m] then d ≤ 2^(m-1), so every pair counted has
d ≤ 2^(m-1). Partition the pairs by d; the pairs with a given d correspond to their first
coordinates.
-/

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R6_H2_R1_H2_R2.H1 := by
  intro j m S hj hm hS
  have h2m : 2 ^ m = 2 * 2 ^ (m - 1) := by
    obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel, pow_succ, mul_comm]
  have hbig : ∀ a d : ℕ, a ∈ S → d ∈ Finset.Icc 1 (2 ^ m) → a + 2 * d ∈ S →
      d ∈ Finset.Icc 1 (2 ^ (m - 1)) := by
    intro a d ha hd h2
    have h1 := Finset.mem_Icc.mp hd
    have h3 := Finset.mem_Icc.mp (hS h2)
    have h4 := Finset.mem_Icc.mp (hS ha)
    exact Finset.mem_Icc.mpr ⟨h1.1, by omega⟩
  have hsmall : ∀ d : ℕ, d ∈ Finset.Icc 1 (2 ^ (m - 1)) → d ∈ Finset.Icc 1 (2 ^ m) := by
    intro d hd
    have h1 := Finset.mem_Icc.mp hd
    exact Finset.mem_Icc.mpr ⟨h1.1, by omega⟩
  constructor
  · refine Eq.trans (Finset.card_eq_sum_card_fiberwise (f := Prod.snd)
      (t := Finset.Icc 1 (2 ^ (m - 1))) ?_) ?_
    · intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
      obtain ⟨ha, hd⟩ := Finset.mem_product.mp hp1
      exact hbig p.1 p.2 ha hd (hp2 2 (Finset.mem_range.mpr (by omega)))
    · refine Finset.sum_congr rfl (fun d hd => ?_)
      apply Finset.card_bij (fun p _ => p.1)
      · intro p hp
        obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
        obtain ⟨hp3, hp4⟩ := Finset.mem_filter.mp hp1
        have hpd : p.2 = d := hp2
        refine Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hp3).1, ?_⟩
        intro i hi
        rw [← hpd]
        exact hp4 i hi
      · intro p hp q hq h
        have e1 : p.2 = d := (Finset.mem_filter.mp hp).2
        have e2 : q.2 = d := (Finset.mem_filter.mp hq).2
        exact Prod.ext h (e1.trans e2.symm)
      · intro a ha
        obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp ha
        exact ⟨(a, d), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨ha1, hsmall d hd⟩, ha2⟩, rfl⟩, rfl⟩
  · refine Eq.trans (Finset.card_eq_sum_card_fiberwise (f := Prod.snd)
      (t := Finset.Icc 1 (2 ^ (m - 1))) ?_) ?_
    · intro p hp
      obtain ⟨hp0, _⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp0
      obtain ⟨ha, hd⟩ := Finset.mem_product.mp hp1
      exact hbig p.1 p.2 ha hd (hp2 2 (Finset.mem_range.mpr (by omega)))
    · refine Finset.sum_congr rfl (fun d hd => ?_)
      apply Finset.card_bij (fun p _ => p.1)
      · intro p hp
        obtain ⟨hpA, hpd⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpB, hpj⟩ := Finset.mem_filter.mp hpA
        obtain ⟨hp3, hp4⟩ := Finset.mem_filter.mp hpB
        have hpd' : p.2 = d := hpd
        refine Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hp3).1, ?_⟩
        intro i hi
        rw [← hpd']
        rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hi) with h | h
        · exact hp4 i (Finset.mem_range.mpr h)
        · rw [h]
          exact hpj
      · intro p hp q hq h
        have e1 : p.2 = d := (Finset.mem_filter.mp hp).2
        have e2 : q.2 = d := (Finset.mem_filter.mp hq).2
        exact Prod.ext h (e1.trans e2.symm)
      · intro a ha
        obtain ⟨ha1, ha2⟩ := Finset.mem_filter.mp ha
        refine ⟨(a, d), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨ha1, hsmall d hd⟩, fun i hi => ha2 i ?_⟩, ha2 j ?_⟩, rfl⟩, rfl⟩
        · have h := Finset.mem_range.mp hi
          exact Finset.mem_range.mpr (by omega)
        · exact Finset.mem_range.mpr (by omega)
