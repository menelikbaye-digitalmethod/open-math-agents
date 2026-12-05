import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R13

/-!
# Step Erdos142.erdos_142.variants.lower.R4.H1.R13.H1

`r k N` is the supremum of the sizes of `k`-AP-free subsets of `Icc 1 N`.
* Monotonicity: subsets of `Icc 1 M` are subsets of `Icc 1 (M + N)`, and the size set is bounded by
  `M + N`, so `csSup_le_csSup'` applies.
* Subadditivity: split an admissible `S ⊆ Icc 1 (M + N)` into `S ∩ [1, M]` and `S ∩ (M, M + N]`.
  The first is AP-free (a subset of `S`) inside `Icc 1 M`. Translating the second by `-M` lands in
  `Icc 1 N`, keeps its size, and keeps it AP-free: an AP `t` in the translate gives the AP `t + M`
  (same length, first term shifted) inside `S`.
-/

-- Step Erdos142.erdos_142.variants.lower.R4.H1.R13.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R4.H1.R13
-- Credit: @SulkBash

namespace Erdos142Subadditive

open Finset

lemma free_mono {s t : Set ℕ} {l : ℕ∞} (h : t ⊆ s) (hs : s.IsAPOfLengthFree l) :
    t.IsAPOfLengthFree l :=
  fun u hu hap => hs u (hu.trans h) hap

lemma free_translate {s : Set ℕ} {l : ℕ∞} (M : ℕ) (hs : s.IsAPOfLengthFree l) :
    {x | x + M ∈ s}.IsAPOfLengthFree l := by
  intro u hu hap
  obtain ⟨a, d, hcard, heq⟩ := hap
  apply hs ((fun x => x + M) '' u)
  · rintro _ ⟨x, hx, rfl⟩
    exact hu hx
  · refine ⟨a + M, d, ?_, ?_⟩
    · rw [← hcard]
      exact (add_left_injective M).injOn.encard_image
    · rw [heq]
      ext y
      simp only [Set.mem_image, Set.mem_setOf_eq]
      constructor
      · rintro ⟨x, ⟨n, hn, rfl⟩, rfl⟩
        exact ⟨n, hn, by ring⟩
      · rintro ⟨n, hn, rfl⟩
        exact ⟨a + n • d, ⟨n, hn, rfl⟩, by ring⟩

lemma bdd (k N : ℕ) :
    BddAbove {x | ∃ S, ∃ (_ : S ⊆ Finset.Icc 1 N), ∃ (_ : (S : Set ℕ).IsAPOfLengthFree k),
      S.card = x} := by
  refine ⟨N, ?_⟩
  rintro n ⟨S, hS, _, rfl⟩
  have h := card_le_card hS
  rw [Nat.card_Icc] at h
  omega

end Erdos142Subadditive

open Finset Erdos142Subadditive in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R13.H1 := by
  intro k M N
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  constructor
  · apply csSup_le_csSup' (bdd k (M + N))
    rintro n ⟨S, hS, hfree, rfl⟩
    exact ⟨S, hS.trans (Finset.Icc_subset_Icc_right (by omega)), hfree, rfl⟩
  · apply csSup_le'
    rintro n ⟨S, hS, hfree, rfl⟩
    classical
    have hsplit := card_filter_add_card_filter_not (s := S) (fun x => x ≤ M)
    have h1 : (S.filter (fun x => x ≤ M)).card ≤
        sSup {x | ∃ S, ∃ (_ : S ⊆ Finset.Icc 1 M), ∃ (_ : (S : Set ℕ).IsAPOfLengthFree k),
          S.card = x} := by
      apply le_csSup (bdd k M)
      refine ⟨S.filter (fun x => x ≤ M), ?_, ?_, rfl⟩
      · intro x hx
        obtain ⟨hxS, hxM⟩ := mem_filter.mp hx
        have := mem_Icc.mp (hS hxS)
        exact mem_Icc.mpr ⟨this.1, hxM⟩
      · exact free_mono (by intro x hx; exact (mem_filter.mp hx).1) hfree
    have h2 : (S.filter (fun x => ¬ x ≤ M)).card ≤
        sSup {x | ∃ S, ∃ (_ : S ⊆ Finset.Icc 1 N), ∃ (_ : (S : Set ℕ).IsAPOfLengthFree k),
          S.card = x} := by
      have hinj : Set.InjOn (fun x => x - M) (S.filter (fun x => ¬ x ≤ M) : Set ℕ) := by
        intro x hx y hy hxy
        have hx' := (mem_filter.mp hx).2
        have hy' := (mem_filter.mp hy).2
        simp only at hxy
        omega
      rw [← card_image_of_injOn hinj]
      apply le_csSup (bdd k N)
      refine ⟨(S.filter (fun x => ¬ x ≤ M)).image (fun x => x - M), ?_, ?_, rfl⟩
      · intro y hy
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
        obtain ⟨hxS, hxM⟩ := mem_filter.mp hx
        have := mem_Icc.mp (hS hxS)
        exact mem_Icc.mpr ⟨by omega, by omega⟩
      · apply free_mono _ (free_translate M hfree)
        intro y hy
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
        obtain ⟨hxS, hxM⟩ := mem_filter.mp hx
        show x - M + M ∈ (S : Set ℕ)
        rw [Nat.sub_add_cancel (by omega)]
        exact hxS
    omega
