import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R2
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R1.H1.R2.H2.R2.H2.R2.H2

Sum the disjoint off-diagonal pencil squares over `p ∈ W1`.

Credit: @DPS0340
-/

namespace Proof45944R2H2

open EuclideanGeometry
open scoped Classical

private lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

theorem h2 : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R2.H2 := by
  intro η hη
  refine ⟨Nat.ceil (2 / η) + 1, ?_⟩
  intro S W0 W1 W2 W3 hSN hW1c B hBrb hBdeg
  let V := (B ×ˢ B).filter (fun P => P.1 ≠ P.2 ∧ ∃ p ∈ W1, p ∈ P.1 ∧ p ∈ P.2)
  let block : ℝ² → Finset (AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ²) :=
    fun p => (B.filter (fun L => p ∈ L)).offDiag
  have hdisj : (W1 : Set ℝ²).PairwiseDisjoint block := by
    intro p hp q hq hpq
    refine Finset.disjoint_left.mpr fun P hPp hPq => ?_
    obtain ⟨h1p, h2p, hne⟩ := Finset.mem_offDiag.mp hPp
    obtain ⟨h1q, h2q, _⟩ := Finset.mem_offDiag.mp hPq
    obtain ⟨h1B, hp1⟩ := Finset.mem_filter.mp h1p
    obtain ⟨h2B, hp2⟩ := Finset.mem_filter.mp h2p
    have hq1 := (Finset.mem_filter.mp h1q).2
    have hq2 := (Finset.mem_filter.mp h2q).2
    have he1 := line_through (hBrb P.1 h1B) hp1 hq1 hpq
    have he2 := line_through (hBrb P.2 h2B) hp2 hq2 hpq
    exact hne (he1.symm.trans he2)
  have hsub : W1.biUnion block ⊆ V := by
    intro P hP
    obtain ⟨p, hpW1, hPp⟩ := Finset.mem_biUnion.mp hP
    obtain ⟨h1p, h2p, hne⟩ := Finset.mem_offDiag.mp hPp
    obtain ⟨h1B, hp1⟩ := Finset.mem_filter.mp h1p
    obtain ⟨h2B, hp2⟩ := Finset.mem_filter.mp h2p
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1B, h2B⟩, hne, p, hpW1, hp1, hp2⟩
  have hcard_le : (∑ p ∈ W1, (block p).card) ≤ V.card := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card hsub
  have hηS : (2 : ℝ) ≤ η * (S.card : ℝ) := by
    have hceil : (2 / η : ℝ) ≤ (Nat.ceil (2 / η) : ℝ) := Nat.le_ceil _
    have hle : (Nat.ceil (2 / η) : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast (show Nat.ceil (2 / η) ≤ S.card by omega)
    have hmul := mul_le_mul_of_nonneg_left (hceil.trans hle) hη.le
    rw [mul_div_cancel₀ _ hη.ne'] at hmul
    exact hmul
  have hterm : ∀ p ∈ W1, (η ^ 2 / 2) * (S.card : ℝ) ^ 2 ≤ ((block p).card : ℝ) := by
    intro p hp
    have hpU : p ∈ W0 ∪ W1 ∪ W2 ∪ W3 := by
      simp only [Finset.mem_union]; left; left; right; exact hp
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
  have hsum : (η ^ 3 / 2) * (S.card : ℝ) ^ 3 ≤ ∑ p ∈ W1, ((block p).card : ℝ) := by
    calc (η ^ 3 / 2) * (S.card : ℝ) ^ 3
        = (η * (S.card : ℝ)) * ((η ^ 2 / 2) * (S.card : ℝ) ^ 2) := by ring
      _ ≤ (W1.card : ℝ) * ((η ^ 2 / 2) * (S.card : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hW1c (by positivity)
      _ = ∑ _p ∈ W1, ((η ^ 2 / 2) * (S.card : ℝ) ^ 2) := by simp
      _ ≤ ∑ p ∈ W1, ((block p).card : ℝ) := Finset.sum_le_sum hterm
  have hcardR : (∑ p ∈ W1, ((block p).card : ℝ)) ≤ (V.card : ℝ) := by exact_mod_cast hcard_le
  exact hsum.trans hcardR

end Proof45944R2H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R2.H2 :=
  Proof45944R2H2.h2
