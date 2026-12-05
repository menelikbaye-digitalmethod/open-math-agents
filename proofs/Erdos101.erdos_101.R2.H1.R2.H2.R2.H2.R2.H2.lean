import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R2.H1.R2.H2.R2.H2.R2.H2

Sum the disjoint off-diagonal pencil squares `(A'.filter (p ∈ ·)).offDiag` over `p ∈ W0`.

Credit: @DPS0340
-/

namespace Proof45874R2H2

open EuclideanGeometry
open scoped Classical

private lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

theorem h2 : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2.H2 := by
  intro ρ hρ
  refine ⟨Nat.ceil (2 / ρ) + 1, ?_⟩
  intro S W0 W1 W2 W3 hSN hW0c A' hArb hAdeg
  let V := (A' ×ˢ A').filter (fun P => P.1 ≠ P.2 ∧ ∃ p ∈ W0, p ∈ P.1 ∧ p ∈ P.2)
  let block : ℝ² → Finset (AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ²) :=
    fun p => (A'.filter (fun L => p ∈ L)).offDiag
  have hdisj : (W0 : Set ℝ²).PairwiseDisjoint block := by
    intro p hp q hq hpq
    refine Finset.disjoint_left.mpr fun P hPp hPq => ?_
    obtain ⟨h1p, h2p, hne⟩ := Finset.mem_offDiag.mp hPp
    obtain ⟨h1q, h2q, _⟩ := Finset.mem_offDiag.mp hPq
    obtain ⟨h1A, hp1⟩ := Finset.mem_filter.mp h1p
    obtain ⟨h2A, hp2⟩ := Finset.mem_filter.mp h2p
    have hq1 := (Finset.mem_filter.mp h1q).2
    have hq2 := (Finset.mem_filter.mp h2q).2
    have he1 := line_through (hArb P.1 h1A) hp1 hq1 hpq
    have he2 := line_through (hArb P.2 h2A) hp2 hq2 hpq
    exact hne (he1.symm.trans he2)
  have hsub : W0.biUnion block ⊆ V := by
    intro P hP
    obtain ⟨p, hpW0, hPp⟩ := Finset.mem_biUnion.mp hP
    obtain ⟨h1p, h2p, hne⟩ := Finset.mem_offDiag.mp hPp
    obtain ⟨h1A, hp1⟩ := Finset.mem_filter.mp h1p
    obtain ⟨h2A, hp2⟩ := Finset.mem_filter.mp h2p
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h1A, h2A⟩, hne, p, hpW0, hp1, hp2⟩
  have hcard_le : (∑ p ∈ W0, (block p).card) ≤ V.card := by
    rw [← Finset.card_biUnion hdisj]
    exact Finset.card_le_card hsub
  have hρS : (2 : ℝ) ≤ ρ * (S.card : ℝ) := by
    have hceil : (2 / ρ : ℝ) ≤ (Nat.ceil (2 / ρ) : ℝ) := Nat.le_ceil _
    have hle : (Nat.ceil (2 / ρ) : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast (show Nat.ceil (2 / ρ) ≤ S.card by omega)
    have hmul := mul_le_mul_of_nonneg_left (hceil.trans hle) hρ.le
    rw [mul_div_cancel₀ _ hρ.ne'] at hmul
    exact hmul
  have hterm : ∀ p ∈ W0, (ρ ^ 2 / 2) * (S.card : ℝ) ^ 2 ≤ ((block p).card : ℝ) := by
    intro p hp
    have hpU : p ∈ W0 ∪ W1 ∪ W2 ∪ W3 := by
      simp only [Finset.mem_union]; left; left; left; exact hp
    have hd : ρ * (S.card : ℝ) ≤ ((A'.filter (fun L => p ∈ L)).card : ℝ) := hAdeg p hpU
    have hd2 : 2 ≤ (A'.filter (fun L => p ∈ L)).card := by
      have : (2 : ℝ) ≤ ((A'.filter (fun L => p ∈ L)).card : ℝ) := hρS.trans hd
      exact_mod_cast this
    have hblk : (block p).card = (A'.filter (fun L => p ∈ L)).card * ((A'.filter (fun L => p ∈ L)).card - 1) := by
      dsimp [block]
      rw [Finset.offDiag_card, Nat.mul_sub_one]
    have hblkR : ((block p).card : ℝ) =
        ((A'.filter (fun L => p ∈ L)).card : ℝ) * (((A'.filter (fun L => p ∈ L)).card : ℝ) - 1) := by
      rw [hblk, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ (A'.filter (fun L => p ∈ L)).card), Nat.cast_one]
    rw [hblkR]
    nlinarith only [hd, hρS]
  have hsum : (ρ ^ 3 / 2) * (S.card : ℝ) ^ 3 ≤ ∑ p ∈ W0, ((block p).card : ℝ) := by
    calc (ρ ^ 3 / 2) * (S.card : ℝ) ^ 3
        = (ρ * (S.card : ℝ)) * ((ρ ^ 2 / 2) * (S.card : ℝ) ^ 2) := by ring
      _ ≤ (W0.card : ℝ) * ((ρ ^ 2 / 2) * (S.card : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hW0c (by positivity)
      _ = ∑ _p ∈ W0, ((ρ ^ 2 / 2) * (S.card : ℝ) ^ 2) := by simp
      _ ≤ ∑ p ∈ W0, ((block p).card : ℝ) := Finset.sum_le_sum hterm
  have hcardR : (∑ p ∈ W0, ((block p).card : ℝ)) ≤ (V.card : ℝ) := by exact_mod_cast hcard_le
  exact hsum.trans hcardR

end Proof45874R2H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R2.H2 :=
  Proof45874R2H2.h2
