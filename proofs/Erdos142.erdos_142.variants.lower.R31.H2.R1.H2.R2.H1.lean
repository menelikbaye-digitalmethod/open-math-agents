import OMAReductions.R_Erdos142_erdos_142_variants_lower_R31_H2_R1_H2_R2
import Mathlib

/-! Proof of `Erdos142.erdos_142.variants.lower.R31.H2.R1.H2.R2.H1`. -/

namespace OMA.P_Erdos142_erdos_142_variants_lower_R31_H2_R1_H2_R2_H1

open Erdos142 Filter Finset

private lemma apFree_subset {s t : Set ℕ} {l : ℕ∞} (hst : s ⊆ t) (ht : t.IsAPOfLengthFree l) :
    s.IsAPOfLengthFree l := fun u hu hAP => ht u (hu.trans hst) hAP

private lemma apFree_preimage_affine {k a d : ℕ} (hd : 0 < d) {s t : Set ℕ}
    (ht : t.IsAPOfLengthFree k) (hmap : ∀ x ∈ s, a + d * x ∈ t) :
    s.IsAPOfLengthFree k := by
  intro u hu ⟨a₀, d₀, hcard, hueq⟩
  let g : ℕ → ℕ := fun x => a + d * x
  have hginj : Function.Injective g := fun x y h => by
    dsimp only [g] at h
    have : d * x = d * y := by omega
    exact Nat.eq_of_mul_eq_mul_left hd this
  have hsub : g '' u ⊆ t := by
    rintro _ ⟨x, hx, rfl⟩
    exact hmap x (hu hx)
  have hcard' : ENat.card (g '' u) = k := by
    rw [ENat.card_image_of_injective g u hginj, hcard]
  have heq' : g '' u = {(a + d * a₀) + n • (d * d₀) | (n : ℕ) (_ : (n : ℕ∞) < k)} := by
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq, smul_eq_mul]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hueq] at hx
      obtain ⟨n, hn, rfl⟩ := hx
      refine ⟨n, hn, ?_⟩
      dsimp only [g]; simp only [smul_eq_mul]; ring
    · rintro ⟨n, hn, rfl⟩
      refine ⟨a₀ + n • d₀, ?_, ?_⟩
      · rw [hueq]; exact ⟨n, hn, rfl⟩
      · dsimp only [g]; simp only [smul_eq_mul]; ring
  exact ht (g '' u) hsub ⟨a + d * a₀, d * d₀, hcard', heq'⟩

private lemma bddAbove_r_set (k N : ℕ) :
    BddAbove {Finset.card S | (S : Finset ℕ) (_ : S ⊆ Finset.Icc 1 N)
      (_ : (S : Set ℕ).IsAPOfLengthFree k)} := by
  refine ⟨N, ?_⟩
  rintro _ ⟨S, hS, _, rfl⟩
  exact (Finset.card_le_card hS).trans_eq (Nat.card_Icc 1 N)

private lemma card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hfree : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N :=
  le_csSup (bddAbove_r_set k N) ⟨S, hS, hfree, rfl⟩

private lemma card_le_two_mul_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 (2 * N))
    (hfree : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ 2 * r k N := by
  let S₁ := S.filter (fun x => x ≤ N)
  let S₂ := S.filter (fun x => N < x)
  have hS1_sub : S₁ ⊆ Finset.Icc 1 N := by
    intro x hx
    have ⟨hxS, hxN⟩ := Finset.mem_filter.mp hx
    have h1 := (Finset.mem_Icc.mp (hS hxS)).1
    exact Finset.mem_Icc.mpr ⟨h1, hxN⟩
  have hS1_free : (S₁ : Set ℕ).IsAPOfLengthFree k :=
    apFree_subset (by exact_mod_cast Finset.filter_subset _ S) hfree
  have hc1 : S₁.card ≤ r k N := card_le_r hS1_sub hS1_free
  let S₂' := S₂.image (fun x => x - N)
  have hS2'_sub : S₂' ⊆ Finset.Icc 1 N := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have ⟨hxS, hxgt⟩ := Finset.mem_filter.mp hx
    have hle := (Finset.mem_Icc.mp (hS hxS)).2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hS2'_free : (S₂' : Set ℕ).IsAPOfLengthFree k := by
    refine apFree_preimage_affine (a := N) (d := 1) (by omega) hfree ?_
    intro y hy
    simp only [Finset.mem_coe, S₂', Finset.mem_image] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have ⟨hxS, hxgt⟩ := Finset.mem_filter.mp hx
    have : N + 1 * (x - N) = x := by omega
    rw [this]
    exact hxS
  have hc2' : S₂'.card ≤ r k N := card_le_r hS2'_sub hS2'_free
  have hc2_eq : S₂'.card = S₂.card := by
    refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
    have h1 := (Finset.mem_filter.mp hx).2
    have h2 := (Finset.mem_filter.mp hy).2
    omega
  have hunion : S ⊆ S₁ ∪ S₂ := by
    intro x hx
    by_cases h : x ≤ N
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, by omega⟩)
  calc S.card ≤ (S₁ ∪ S₂).card := Finset.card_le_card hunion
    _ ≤ S₁.card + S₂.card := Finset.card_union_le S₁ S₂
    _ = S₁.card + S₂'.card := by rw [hc2_eq]
    _ ≤ r k N + r k N := Nat.add_le_add hc1 hc2'
    _ = 2 * r k N := by ring

private theorem main_proof :
    ∀ k : ℕ, 5 ≤ k → Antitone (fun i : ℕ => (r k (2 ^ i) : ℝ) / (2 : ℝ) ^ i) := by
  intro k hk
  refine antitone_nat_of_succ_le fun i => ?_
  have hstep : r k (2 ^ (i + 1)) ≤ 2 * r k (2 ^ i) := by
    unfold r Set.IsAPOfLengthFree.maxCard
    apply csSup_le
    · refine ⟨0, ∅, by simp, ?_, by simp⟩
      intro t ht hAP
      have hEmpty : t = ∅ := Set.subset_empty_iff.mp (by simpa using ht)
      exact (Set.not_isAPOfLength_empty (by exact_mod_cast (show 0 < k by omega))
        (hEmpty ▸ hAP)).elim
    · rintro m ⟨S, hS, hfree, rfl⟩
      rw [pow_succ'] at hS
      exact card_le_two_mul_r hS hfree
  have hstepR : (r k (2 ^ (i + 1)) : ℝ) ≤ 2 * (r k (2 ^ i) : ℝ) := by exact_mod_cast hstep
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
  rw [show (2 : ℝ) ^ (i + 1) = 2 * (2 : ℝ) ^ i by rw [pow_succ'], div_mul_eq_div_div,
      div_le_div_iff_of_pos_right h2pos, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  linarith

end OMA.P_Erdos142_erdos_142_variants_lower_R31_H2_R1_H2_R2_H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R31_H2_R1_H2_R2.H1 :=
  OMA.P_Erdos142_erdos_142_variants_lower_R31_H2_R1_H2_R2_H1.main_proof
