import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R2
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R1.H1.R2.H2.R2.H1

1. The forbidden shear slopes `(q 0 - p 0) / (p 1 - q 1)` over `S × S` form a finite set
   in `ℝ`, so avoiding it yields a shear `p ↦ p 0 + t * p 1` injective on `S`.
2. Any two distinct lines of `B` meet in at most one point of `W0`, so the off-diagonal
   pencil squares `(B.filter (p ∈ ·)).offDiag` for `p ∈ W0` are pairwise disjoint subsets
   of the V-pair set. Summing `deg_B(p) * (deg_B(p) - 1)` over `p ∈ W0` with `η * |S| ≥ 2`
   gives at least `(η ^ 3 / 2) * |S|^3` ordered V-pairs.

Credit: @DPS0340
-/

namespace Proof40105H2R2H1

open EuclideanGeometry
open scoped Classical

private lemma exists_good_shear (S : Finset ℝ²) :
    ∃ t : ℝ, ∀ p ∈ S, ∀ q ∈ S, p ≠ q → p 0 + t * p 1 ≠ q 0 + t * q 1 := by
  let bad : Finset ℝ := (S ×ˢ S).image (fun pq => (pq.2 0 - pq.1 0) / (pq.1 1 - pq.2 1))
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  refine ⟨t, fun p hp q hq hpq heq => ?_⟩
  by_cases h1 : p 1 = q 1
  · have h0 : p 0 = q 0 := by rw [h1] at heq; linarith
    apply hpq
    ext i
    fin_cases i
    · exact h0
    · exact h1
  · have hsub : p 1 - q 1 ≠ 0 := sub_ne_zero.mpr h1
    have ht_eq : t = (q 0 - p 0) / (p 1 - q 1) := by
      rw [eq_div_iff hsub]
      linarith
    apply ht
    rw [ht_eq]
    exact Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, rfl⟩

theorem h1 : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2.H1 := by
  intro η hη
  refine ⟨Nat.ceil (2 / η) + 1, ?_⟩
  intro S W0 W1 W2 W3 hSN _ _ _ _ _ _ _ _ _ _ _ hW0c _ _ _ B _ hBrb hBdeg
  refine ⟨exists_good_shear S, ?_⟩
  let V := (B ×ˢ B).filter (fun P => P.1 ≠ P.2 ∧ ∃ p ∈ W0, p ∈ P.1 ∧ p ∈ P.2)
  let block : ℝ² → Finset (AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ²) :=
    fun p => (B.filter (fun L => p ∈ L)).offDiag
  have hdisj : (W0 : Set ℝ²).PairwiseDisjoint block := by
    intro p hp q hq hpq
    refine Finset.disjoint_left.mpr fun P hPp hPq => ?_
    obtain ⟨h1p, h2p, hne⟩ := Finset.mem_offDiag.mp hPp
    obtain ⟨h1q, h2q, _⟩ := Finset.mem_offDiag.mp hPq
    obtain ⟨h1B, hp1⟩ := Finset.mem_filter.mp h1p
    obtain ⟨h2B, hp2⟩ := Finset.mem_filter.mp h2p
    have hq1 := (Finset.mem_filter.mp h1q).2
    have hq2 := (Finset.mem_filter.mp h2q).2
    have he1 := OMA.R_Erdos101_erdos_101_R1.line_through (hBrb P.1 h1B).1 hp1 hq1 hpq
    have he2 := OMA.R_Erdos101_erdos_101_R1.line_through (hBrb P.2 h2B).1 hp2 hq2 hpq
    exact hne (he1.symm.trans he2)
  have hsub : W0.biUnion block ⊆ V := by
    intro P hP
    obtain ⟨p, hpW0, hPp⟩ := Finset.mem_biUnion.mp hP
    obtain ⟨h1p, h2p, hne⟩ := Finset.mem_offDiag.mp hPp
    obtain ⟨h1B, hp1⟩ := Finset.mem_filter.mp h1p
    obtain ⟨h2B, hp2⟩ := Finset.mem_filter.mp h2p
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1B, h2B⟩, hne, p, hpW0, hp1, hp2⟩
  have hcard_le : (∑ p ∈ W0, (block p).card) ≤ V.card := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card hsub
  have hηS : (2 : ℝ) ≤ η * (S.card : ℝ) := by
    have hceil : (2 / η : ℝ) ≤ (Nat.ceil (2 / η) : ℝ) := Nat.le_ceil _
    have hle : (Nat.ceil (2 / η) : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast (show Nat.ceil (2 / η) ≤ S.card by omega)
    have hmul := mul_le_mul_of_nonneg_left (hceil.trans hle) hη.le
    rw [mul_div_cancel₀ _ hη.ne'] at hmul
    exact hmul
  have hterm : ∀ p ∈ W0, (η ^ 2 / 2) * (S.card : ℝ) ^ 2 ≤ ((block p).card : ℝ) := by
    intro p hp
    have hpU : p ∈ W0 ∪ W1 ∪ W2 ∪ W3 := by
      simp only [Finset.mem_union]; left; left; left; exact hp
    have hd : η * (S.card : ℝ) ≤ ((B.filter (fun L => p ∈ L)).card : ℝ) := hBdeg p hpU
    have hd2 : 2 ≤ (B.filter (fun L => p ∈ L)).card := by
      have : (2 : ℝ) ≤ ((B.filter (fun L => p ∈ L)).card : ℝ) := hηS.trans hd
      exact_mod_cast this
    have hblk : (block p).card = (B.filter (fun L => p ∈ L)).card * ((B.filter (fun L => p ∈ L)).card - 1) := by
      dsimp [block]
      rw [Finset.offDiag_card, Nat.mul_sub_one]
    have hblkR : ((block p).card : ℝ) =
        ((B.filter (fun L => p ∈ L)).card : ℝ) * (((B.filter (fun L => p ∈ L)).card : ℝ) - 1) := by
      rw [hblk, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ (B.filter (fun L => p ∈ L)).card), Nat.cast_one]
    rw [hblkR]
    nlinarith only [hd, hηS]
  have hsum : (η ^ 3 / 2) * (S.card : ℝ) ^ 3 ≤ ∑ p ∈ W0, ((block p).card : ℝ) := by
    calc (η ^ 3 / 2) * (S.card : ℝ) ^ 3
        = (η * (S.card : ℝ)) * ((η ^ 2 / 2) * (S.card : ℝ) ^ 2) := by ring
      _ ≤ (W0.card : ℝ) * ((η ^ 2 / 2) * (S.card : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hW0c (by positivity)
      _ = ∑ _p ∈ W0, ((η ^ 2 / 2) * (S.card : ℝ) ^ 2) := by simp
      _ ≤ ∑ p ∈ W0, ((block p).card : ℝ) := Finset.sum_le_sum hterm
  have hcardR : (∑ p ∈ W0, ((block p).card : ℝ)) ≤ (V.card : ℝ) := by exact_mod_cast hcard_le
  exact hsum.trans hcardR

end Proof40105H2R2H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2.H1 :=
  Proof40105H2R2H1.h1
