import OMAReductions.R_oeis_a039799_R1
import Mathlib

namespace OMA.P_oeis_a039799_R1_H2

open OMA.S_oeis_a039799

lemma mem_ps (s : Finset ℕ) (t : ℕ) :
    t ∈ pairSums s ↔ ∃ a ∈ s, ∃ b ∈ s, a < b ∧ a + b = t := by
  simp only [pairSums, Finset.product_eq_sprod, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨⟨ha, hb⟩, hab⟩, rfl⟩; exact ⟨a, ha, b, hb, hab, rfl⟩
  · rintro ⟨a, ha, b, hb, hab, rfl⟩; exact ⟨a, b, ⟨⟨ha, hb⟩, hab⟩, rfl⟩

def D (x : Finset ℕ) : Finset ℕ :=
  pairSums x ∩ pairSums (Finset.Icc 1 8 \ x) ∩ Finset.Icc 3 9

lemma D_le : ∀ x ∈ (Finset.Icc 1 8).powerset, (D x).card ≤ 3 := by
  decide +kernel


open Finset in
lemma low (n : ℕ) (_hn : 8 ≤ n) (s : Finset ℕ) (hs : s ⊆ Icc 1 n) :
    ((pairSums s ∩ pairSums (Icc 1 n \ s)) ∩ Icc 3 9).card ≤ 3 := by
  have hx : s ∩ Icc 1 8 ∈ (Icc 1 8).powerset := by
    simp [Finset.inter_subset_right]
  refine le_trans (card_le_card ?_) (D_le _ hx)
  intro t ht
  simp only [D, mem_inter, mem_ps, mem_sdiff, mem_Icc] at ht ⊢
  obtain ⟨⟨⟨a, ha, b, hb, hab, rfl⟩, ⟨c, hc, d, hd, hcd, hcdt⟩⟩, h3, h9⟩ := ht
  have ha1 := (mem_Icc.1 (hs ha)).1
  have hb1 := (mem_Icc.1 (hs hb)).1
  refine ⟨⟨⟨a, ⟨ha, by omega, by omega⟩, b, ⟨hb, by omega, by omega⟩, hab, rfl⟩,
    ⟨c, ⟨⟨by omega, by omega⟩, fun h => hc.2 h.1⟩, d, ⟨⟨by omega, by omega⟩, fun h => hd.2 h.1⟩,
      hcd, hcdt⟩⟩, h3, h9⟩

open Finset in
lemma high (n : ℕ) (hn : 8 ≤ n) (s : Finset ℕ) (hs : s ⊆ Icc 1 n) :
    ((pairSums s ∩ pairSums (Icc 1 n \ s)) ∩ Icc (2 * n - 7) (2 * n - 1)).card ≤ 3 := by
  set r := (s ∩ Icc (n - 7) n).image (fun a => n + 1 - a) with hr_def
  have hr : r ∈ (Icc 1 8).powerset := by
    rw [mem_powerset]
    intro x hx
    rw [hr_def, mem_image] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    rw [mem_inter, mem_Icc] at ha
    rw [mem_Icc]; omega
  refine le_trans (card_le_card_of_injOn (fun t => 2 * n + 2 - t) ?_ ?_) (D_le r hr)
  · intro t ht
    simp only [coe_inter, Set.mem_inter_iff, mem_coe, mem_ps, mem_sdiff, mem_Icc] at ht
    obtain ⟨⟨⟨a, ha, b, hb, hab, rfl⟩, ⟨c, hc, d, hd, hcd, hcdt⟩⟩, h3, h9⟩ := ht
    have hbn := (mem_Icc.1 (hs hb)).2
    have hmem : ∀ x ∈ s, n - 7 ≤ x → x ≤ n → n + 1 - x ∈ r := by
      intro x hx h1 h2
      rw [hr_def, mem_image]
      exact ⟨x, by rw [mem_inter, mem_Icc]; exact ⟨hx, h1, h2⟩, rfl⟩
    have hnot : ∀ x, x ∉ s → n - 7 ≤ x → x ≤ n → n + 1 - x ∉ r := by
      intro x hx h1 h2 h
      rw [hr_def, mem_image] at h
      obtain ⟨y, hy, hyx⟩ := h
      rw [mem_inter, mem_Icc] at hy
      have : y = x := by omega
      exact hx (this ▸ hy.1)
    simp only [D, mem_coe, mem_inter, mem_ps, mem_sdiff, mem_Icc]
    refine ⟨⟨⟨n + 1 - b, hmem b hb (by omega) hbn, n + 1 - a, hmem a ha (by omega) (by omega),
      by omega, by omega⟩,
      ⟨n + 1 - d, ⟨by omega, hnot d hd.2 (by omega) hd.1.2⟩,
        n + 1 - c, ⟨by omega, hnot c hc.2 (by omega) (by omega)⟩, by omega, by omega⟩⟩,
      by omega, by omega⟩
  · intro t1 h1 t2 h2 he
    simp only [coe_inter, Set.mem_inter_iff, mem_coe, mem_Icc] at h1 h2
    simp only at he
    omega

open Finset in
theorem H2_proof : OMA.R_oeis_a039799_R1.H2 := by
  unfold OMA.R_oeis_a039799_R1.H2
  intro n hn m hm
  simp only [commonSumCounts, Set.mem_ofPred_eq] at hm
  obtain ⟨s, hs, rfl⟩ := hm
  set C := pairSums s ∩ pairSums (Icc 1 n \ s) with hC
  have hsub : C ⊆ ((C ∩ Icc 3 9) ∪ Icc 10 (2 * n - 8)) ∪ (C ∩ Icc (2 * n - 7) (2 * n - 1)) := by
    intro t ht
    have ht' := ht
    rw [hC, mem_inter, mem_ps] at ht'
    obtain ⟨⟨a, ha, b, hb, hab, rfl⟩, -⟩ := ht'
    have ha1 := (mem_Icc.1 (hs ha)).1
    have hbn := (mem_Icc.1 (hs hb)).2
    simp only [mem_union, mem_inter, mem_Icc]
    by_cases h1 : a + b ≤ 9
    · exact Or.inl (Or.inl ⟨ht, by omega, h1⟩)
    · by_cases h2 : a + b ≤ 2 * n - 8
      · exact Or.inl (Or.inr ⟨by omega, h2⟩)
      · exact Or.inr ⟨ht, by omega, by omega⟩
  have h1 : (C ∩ Icc 3 9).card ≤ 3 := low n (by omega) s hs
  have h2 : (C ∩ Icc (2 * n - 7) (2 * n - 1)).card ≤ 3 := high n (by omega) s hs
  have h3 := card_le_card hsub
  have h4 := card_union_le ((C ∩ Icc 3 9) ∪ Icc 10 (2 * n - 8)) (C ∩ Icc (2 * n - 7) (2 * n - 1))
  have h5 := card_union_le (C ∩ Icc 3 9) (Icc 10 (2 * n - 8))
  rw [Nat.card_Icc] at h5
  omega


end OMA.P_oeis_a039799_R1_H2

theorem OMA.solution : OMA.R_oeis_a039799_R1.H2 := OMA.P_oeis_a039799_R1_H2.H2_proof
