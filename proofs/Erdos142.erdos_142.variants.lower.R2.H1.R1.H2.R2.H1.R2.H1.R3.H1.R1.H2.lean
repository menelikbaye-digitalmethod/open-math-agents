import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R3_H1_R1
import Mathlib

namespace OMA.PopDiff
open Finset

theorem no_ap4 {D : Finset ℕ} (hD : (D : Set ℕ).IsAPOfLengthFree 4)
    {u t : ℕ} (ht : 0 < t) (h0 : u ∈ D) (h1 : u + t ∈ D) (h2 : u + 2 * t ∈ D)
    (h3 : u + 3 * t ∈ D) : False := by
  let f : ℕ → ℕ := fun i => u + i * t
  let T : Finset ℕ := (Finset.range 4).image f
  have hf : Function.Injective f := fun i j hij =>
    Nat.eq_of_mul_eq_mul_right ht (Nat.add_left_cancel hij)
  have hT : ((T : Finset ℕ) : Set ℕ) = {u + n • t | (n : ℕ) (_ : (n : ℕ∞) < (4 : ℕ∞))} := by
    ext x
    simp [T, f]
  have hcard : T.card = 4 := by simp [T, Finset.card_image_of_injective _ hf]
  have hsub : (T : Set ℕ) ⊆ (D : Set ℕ) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hi4 : i < 4 := Finset.mem_range.mp hi
    interval_cases i
    · simpa [f] using h0
    · simpa [f] using h1
    · simpa [f] using h2
    · simpa [f] using h3
  have hk : (1 : ℕ∞) < (4 : ℕ∞) := by norm_num
  exact hk.not_ge (hD _ hsub ⟨u, t, by simp [hcard], hT⟩)

end OMA.PopDiff

open Finset in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R3_H1_R1.H2 := by
  classical
  intro N A hN hA hfree hcube henergy
  set n := A.card with hn
  set r : ℕ → ℕ := fun t => (A.filter (fun a => a + t ∈ A)).card with hr
  obtain ⟨t, htI, htmax⟩ := Finset.exists_max_image (Icc 1 N) r ⟨1, mem_Icc.mpr ⟨le_rfl, hN⟩⟩
  set R := r t with hR
  set E := (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
    (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card with hE
  -- fibre bound
  have hfib : ∀ a ∈ A, ∀ c ∈ A, ((A ×ˢ A).filter (fun bd : ℕ × ℕ => a + bd.1 = c + bd.2)).card ≤
      (if a = c then n else 0) + R := by
    intro a ha c hc
    have haN := mem_Icc.mp (hA ha)
    have hcN := mem_Icc.mp (hA hc)
    rcases lt_trichotomy a c with h | h | h
    · rw [if_neg h.ne, zero_add]
      refine le_trans ?_ (htmax (c - a) (mem_Icc.mpr ⟨by omega, by omega⟩))
      refine card_le_card_of_injOn (fun bd => bd.2) ?_ ?_
      · intro bd hbd
        simp only [coe_filter, mem_product, Set.mem_setOf_eq] at hbd
        simp only [coe_filter, Set.mem_setOf_eq]
        refine ⟨hbd.1.2, ?_⟩
        have : bd.2 + (c - a) = bd.1 := by omega
        rw [this]; exact hbd.1.1
      · intro x hx y hy hxy
        simp only [coe_filter, mem_product, Set.mem_setOf_eq] at hx hy
        simp only at hxy
        ext
        · omega
        · exact hxy
    · subst h
      rw [if_pos rfl]
      refine le_trans ?_ (Nat.le_add_right _ _)
      refine card_le_card_of_injOn (fun bd => bd.1) ?_ ?_
      · intro bd hbd
        simp only [coe_filter, mem_product, Set.mem_setOf_eq] at hbd
        exact hbd.1.1
      · intro x hx y hy hxy
        simp only [coe_filter, mem_product, Set.mem_setOf_eq] at hx hy
        simp only at hxy
        ext
        · exact hxy
        · omega
    · rw [if_neg h.ne', zero_add]
      refine le_trans ?_ (htmax (a - c) (mem_Icc.mpr ⟨by omega, by omega⟩))
      refine card_le_card_of_injOn (fun bd => bd.1) ?_ ?_
      · intro bd hbd
        simp only [coe_filter, mem_product, Set.mem_setOf_eq] at hbd
        simp only [coe_filter, Set.mem_setOf_eq]
        refine ⟨hbd.1.1, ?_⟩
        have : bd.1 + (a - c) = bd.2 := by omega
        rw [this]; exact hbd.1.2
      · intro x hx y hy hxy
        simp only [coe_filter, mem_product, Set.mem_setOf_eq] at hx hy
        simp only at hxy
        ext
        · exact hxy
        · omega
  have hEle : E ≤ n * n + n * n * R := by
    have e1 : E = ∑ ac ∈ A ×ˢ A,
        ((A ×ˢ A).filter (fun bd : ℕ × ℕ => ac.1 + bd.1 = ac.2 + bd.2)).card := by
      rw [hE, ← card_sigma]
      refine card_nbij' (fun q => ⟨(q.1.1, q.2.1), (q.1.2, q.2.2)⟩)
        (fun s => ((s.1.1, s.2.1), (s.1.2, s.2.2))) ?_ ?_ ?_ ?_
      · intro q hq
        simp only [coe_filter, mem_product, Set.mem_setOf_eq] at hq
        simp only [coe_sigma, coe_product, coe_filter, mem_product, Set.mem_sigma_iff,
          Set.mem_prod, mem_coe, Set.mem_setOf_eq]
        exact ⟨⟨hq.1.1.1, hq.1.2.1⟩, ⟨hq.1.1.2, hq.1.2.2⟩, hq.2⟩
      · intro s hs
        simp only [coe_sigma, coe_product, coe_filter, mem_product, Set.mem_sigma_iff,
          Set.mem_prod, mem_coe, Set.mem_setOf_eq] at hs
        simp only [coe_filter, mem_product, Set.mem_setOf_eq]
        exact ⟨⟨⟨hs.1.1, hs.2.1.1⟩, ⟨hs.1.2, hs.2.1.2⟩⟩, hs.2.2⟩
      · intro q _; rfl
      · intro s _; rfl
    rw [e1]
    calc ∑ ac ∈ A ×ˢ A, ((A ×ˢ A).filter (fun bd : ℕ × ℕ => ac.1 + bd.1 = ac.2 + bd.2)).card
        ≤ ∑ ac ∈ A ×ˢ A, ((if ac.1 = ac.2 then n else 0) + R) :=
          sum_le_sum fun ac hac => hfib ac.1 (mem_product.mp hac).1 ac.2 (mem_product.mp hac).2
      _ = n * n + n * n * R := by
          rw [sum_add_distrib, sum_const, card_product, smul_eq_mul, sum_product]
          simp [← hn]
  have hnpos : 0 < n := by
    by_contra h
    have : n = 0 := by omega
    rw [this] at hcube
    simp at hcube
  have h7 : n ^ 3 ≤ N * (1 + R) ^ 2 := by
    have h1 : n ^ 7 ≤ N * (n * n * (1 + R)) ^ 2 := by
      refine henergy.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ 2))
      calc E ≤ n * n + n * n * R := hEle
        _ = n * n * (1 + R) := by ring
    have h2 : n ^ 4 * n ^ 3 ≤ n ^ 4 * (N * (1 + R) ^ 2) := by
      calc n ^ 4 * n ^ 3 = n ^ 7 := by ring
        _ ≤ N * (n * n * (1 + R)) ^ 2 := h1
        _ = n ^ 4 * (N * (1 + R) ^ 2) := by ring
    exact Nat.le_of_mul_le_mul_left h2 (by positivity)
  refine ⟨t, htI, ?_, ?_⟩
  · change n ^ 3 < 4 * N * R ^ 2
    rcases Nat.lt_or_ge R 2 with hR2 | hR2
    · interval_cases R
      · simp at h7; omega
      · norm_num at h7; omega
    · have : (1 + R) ^ 2 < 4 * R ^ 2 := by nlinarith
      calc n ^ 3 ≤ N * (1 + R) ^ 2 := h7
        _ < N * (4 * R ^ 2) := Nat.mul_lt_mul_of_pos_left this hN
        _ = 4 * N * R ^ 2 := by ring
  · intro a ha ha2
    have h0 := (mem_filter.mp ha).1
    have h1 := (mem_filter.mp ha).2
    have h2 := (mem_filter.mp ha2).1
    have h3 := (mem_filter.mp ha2).2
    have ht0 : 0 < t := (mem_Icc.mp htI).1
    exact OMA.PopDiff.no_ap4 hfree ht0 h0 h1 h2 (by
      have : a + 3 * t = a + 2 * t + t := by ring
      rw [this]; exact h3)
