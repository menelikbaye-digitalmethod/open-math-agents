import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H2_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H1.R1.H2.R1
-- Credit: @futurum-dev

/-! Cut [1, N] into the blocks of 4 consecutive integers {4b + 1, ..., 4b + 4}, b < (N + 3) / 4. A block is a
4-term progression of difference 1, so S misses a point of each block: 4 |S| <= 3 (N + 3). (Proved for general
k >= 2 in the lemma block_bound.) -/

namespace OMA142Bl

lemma explicit_free {S : Finset ℕ} {k : ℕ} (hfree : (S : Set ℕ).IsAPOfLengthFree k) (hk : 1 < k) :
    ¬ ∃ a d : ℕ, 0 < d ∧ ∀ j < k, a + j * d ∈ S := by
  rintro ⟨a, d, hd, hAP⟩
  have hinj : Function.Injective (fun n : ℕ => a + n * d) := by
    intro x y hxy
    have h' : a + x * d = a + y * d := hxy
    exact Nat.eq_of_mul_eq_mul_right hd (by omega)
  have hT : (((Finset.range k).image (fun n : ℕ => a + n * d) : Finset ℕ) : Set ℕ).IsAPOfLength (k : ℕ∞) := by
    refine ⟨a, d, ?_⟩
    unfold Set.IsAPOfLengthWith
    refine ⟨?_, ?_⟩
    · have hc := Set.encard_coe_eq_coe_finsetCard ((Finset.range k).image (fun n : ℕ => a + n * d))
      rw [Finset.card_image_of_injective _ hinj, Finset.card_range] at hc
      exact hc
    · ext x
      constructor
      · intro hx
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
        exact ⟨n, by exact_mod_cast Finset.mem_range.mp hn, by simp⟩
      · rintro ⟨n, hn, rfl⟩
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨n, Finset.mem_range.mpr (by exact_mod_cast hn), by simp⟩)
  have hk1 : (k : ℕ∞) ≤ 1 := hfree _ (by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
    exact Finset.mem_coe.mpr (hAP n (Finset.mem_range.mp hn))) hT
  have hk2 : k ≤ 1 := by exact_mod_cast hk1
  omega


lemma block_bound (k N : ℕ) (S : Finset ℕ) (hk : 2 ≤ k) (hS : S ⊆ Finset.Icc 1 N)
    (hfree : (S : Set ℕ).IsAPOfLengthFree k) : k * S.card ≤ (k - 1) * (N + k - 1) := by
  classical
  have hfib : ∀ b, (S.filter (fun x => (x - 1) / k = b)).card ≤ k - 1 := by
    intro b
    by_contra hcon
    have hge : k ≤ (S.filter (fun x => (x - 1) / k = b)).card := by omega
    have hsubI : S.filter (fun x => (x - 1) / k = b) ⊆ Finset.Icc (b * k + 1) (b * k + k) := by
      intro x hx
      obtain ⟨hxS, hxb⟩ := Finset.mem_filter.mp hx
      have hx1 := (Finset.mem_Icc.mp (hS hxS)).1
      have e := Nat.div_add_mod (x - 1) k
      have m := Nat.mod_lt (x - 1) (show 0 < k by omega)
      have hxb' : (x - 1) / k = b := hxb
      rw [hxb'] at e
      have ec : k * b = b * k := Nat.mul_comm _ _
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hcardI : (Finset.Icc (b * k + 1) (b * k + k)).card = k := by
      rw [Nat.card_Icc]
      omega
    have heq : S.filter (fun x => (x - 1) / k = b) = Finset.Icc (b * k + 1) (b * k + k) :=
      Finset.eq_of_subset_of_card_le hsubI (by rw [hcardI]; exact hge)
    have hAP : ∀ j < k, b * k + 1 + j * 1 ∈ S := by
      intro j hj
      have hmem : b * k + 1 + j * 1 ∈ Finset.Icc (b * k + 1) (b * k + k) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [← heq] at hmem
      exact (Finset.mem_filter.mp hmem).1
    exact explicit_free hfree (by omega) ⟨b * k + 1, 1, one_pos, hAP⟩
  have hmaps : ∀ x ∈ S, (x - 1) / k ∈ Finset.range ((N + k - 1) / k) := by
    intro x hx
    have hx2 := Finset.mem_Icc.mp (hS hx)
    rw [Finset.mem_range, Nat.div_lt_iff_lt_mul (by omega : 0 < k)]
    have e := Nat.div_add_mod (N + k - 1) k
    have m := Nat.mod_lt (N + k - 1) (show 0 < k by omega)
    have ec : k * ((N + k - 1) / k) = (N + k - 1) / k * k := Nat.mul_comm _ _
    omega
  have hsum : S.card = ∑ b ∈ Finset.range ((N + k - 1) / k),
      (S.filter (fun x => (x - 1) / k = b)).card := Finset.card_eq_sum_card_fiberwise hmaps
  have hle : S.card ≤ ((N + k - 1) / k) * (k - 1) := by
    rw [hsum]
    calc ∑ b ∈ Finset.range ((N + k - 1) / k), (S.filter (fun x => (x - 1) / k = b)).card
        ≤ ∑ b ∈ Finset.range ((N + k - 1) / k), (k - 1) := Finset.sum_le_sum (fun b _ => hfib b)
      _ = ((N + k - 1) / k) * (k - 1) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have hm : k * ((N + k - 1) / k) ≤ N + k - 1 := Nat.mul_div_le _ _
  calc k * S.card ≤ k * (((N + k - 1) / k) * (k - 1)) := Nat.mul_le_mul_left _ hle
    _ = (k * ((N + k - 1) / k)) * (k - 1) := by ring
    _ ≤ (N + k - 1) * (k - 1) := Nat.mul_le_mul_right _ hm
    _ = (k - 1) * (N + k - 1) := Nat.mul_comm _ _

end OMA142Bl

open OMA142Bl in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R1_H2_R1.H1 := by
  intro N S hS hfree
  have h4 : (S : Set ℕ).IsAPOfLengthFree ((4 : ℕ) : ℕ∞) := by
    first
      | exact_mod_cast hfree
      | (rw [Nat.cast_ofNat]; exact hfree)
      | simpa using hfree
  have h := block_bound 4 N S (by norm_num) hS h4
  omega
