import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R1

-- Reduction Erdos101.erdos_101.R1.H1.R1.H1.R3.H2.R1.H2.R1
-- Proves universal counting bounds:
-- (1) every line L ∈ A' witnesses a 12-element subset of B, forcing 12 ≤ B.card and closing C = 0;
-- (2) distinct lines in A' have disjoint ordered pairs in (W \ B).offDiag, each contributing ≥ 6 pairs,
--     forcing 6 * A'.card ≤ (W \ B).card * ((W \ B).card - 1) and closing all 1/6 ≤ η unconditionally.
-- Splits the remaining regime (1 ≤ C, 0 < η < 1/6) by purifying A' into exact 3-point lines in W (H1)
-- vs ≥ 4-point lines in W (H2), each at density η / 2.

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R1_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

private lemma card_ge_three_of_distinct {S : Finset ℝ²} {p₁ p₂ p₃ : ℝ²}
    (h1 : p₁ ∈ S) (h2 : p₂ ∈ S) (h3 : p₃ ∈ S)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h23 : p₂ ≠ p₃) :
    3 ≤ S.card := by
  have hsub : ({p₁, p₂, p₃} : Finset ℝ²) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : ({p₁, p₂, p₃} : Finset ℝ²).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h23]
    · simp [h12, h13]
  calc 3 = ({p₁, p₂, p₃} : Finset ℝ²).card := hcard.symm
    _ ≤ S.card := Finset.card_le_card hsub

private lemma six_card_le_offDiag {W B : Finset ℝ²}
    {A' : Finset (AffineSubspace ℝ ℝ²)}
    (hA' : ∀ L ∈ A', ∃ p₁ ∈ W \ B, ∃ p₂ ∈ W \ B, ∃ p₃ ∈ W \ B,
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ L = line[ℝ, p₁, p₂] ∧ p₃ ∈ L) :
    6 * A'.card ≤ (W \ B).card * ((W \ B).card - 1) := by
  let pairs : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) :=
    fun L => ((W \ B).filter (fun p => p ∈ L)).offDiag
  have hdisj : (A' : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint pairs := by
    intro L hL M hM hne
    apply Finset.disjoint_left.mpr
    intro pq hpqL hpqM
    obtain ⟨hpL, hqL, hpqne⟩ := Finset.mem_offDiag.mp hpqL
    obtain ⟨hpM, hqM, _⟩ := Finset.mem_offDiag.mp hpqM
    obtain ⟨p₁, _, p₂, _, _, _, _, _, _, rfl, _⟩ := hA' L hL
    obtain ⟨q₁, _, q₂, _, _, _, _, _, _, rfl, _⟩ := hA' M hM
    have h1 := affineSpan_pair_eq_of_mem_of_mem_of_ne (Finset.mem_filter.mp hpL).2
      (Finset.mem_filter.mp hqL).2 hpqne
    have h2 := affineSpan_pair_eq_of_mem_of_mem_of_ne (Finset.mem_filter.mp hpM).2
      (Finset.mem_filter.mp hqM).2 hpqne
    exact hne (h1.symm.trans h2)
  have hsix : ∀ L ∈ A', 6 ≤ (pairs L).card := by
    intro L hL
    obtain ⟨p₁, hp1, p₂, hp2, p₃, hp3, h12, h13, h23, hLeq, hp3L⟩ := hA' L hL
    have hp1L : p₁ ∈ L := by rw [hLeq]; exact left_mem_affineSpan_pair ℝ p₁ p₂
    have hp2L : p₂ ∈ L := by rw [hLeq]; exact right_mem_affineSpan_pair ℝ p₁ p₂
    have h3 : 3 ≤ ((W \ B).filter (fun p => p ∈ L)).card :=
      card_ge_three_of_distinct (Finset.mem_filter.mpr ⟨hp1, hp1L⟩)
        (Finset.mem_filter.mpr ⟨hp2, hp2L⟩) (Finset.mem_filter.mpr ⟨hp3, hp3L⟩) h12 h13 h23
    dsimp only [pairs]
    rw [Finset.offDiag_card, ← Nat.mul_sub_one]
    have h2 : 2 ≤ ((W \ B).filter (fun p => p ∈ L)).card - 1 := by omega
    exact Nat.mul_le_mul h3 h2
  have hsub : A'.biUnion pairs ⊆ (W \ B).offDiag := by
    intro pq hpq
    obtain ⟨L, _, hpqL⟩ := Finset.mem_biUnion.mp hpq
    obtain ⟨hp, hq, hne⟩ := Finset.mem_offDiag.mp hpqL
    exact Finset.mem_offDiag.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hq).1, hne⟩
  have hoff : (W \ B).offDiag.card = (W \ B).card * ((W \ B).card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  calc 6 * A'.card = ∑ _L ∈ A', 6 := by simp [mul_comm]
    _ ≤ ∑ L ∈ A', (pairs L).card := Finset.sum_le_sum hsix
    _ = (A'.biUnion pairs).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (W \ B).offDiag.card := Finset.card_le_card hsub
    _ = (W \ B).card * ((W \ B).card - 1) := hoff

private lemma anchor_card_ge_12 {W B : Finset ℝ²} {η : ℝ} (hη : 0 < η) (hW : 1 ≤ W.card)
    {A' : Finset (AffineSubspace ℝ ℝ²)} (hA'card : η * (W.card : ℝ) ^ 2 ≤ A'.card)
    (h12 : ∀ L ∈ A', ∃ S : Finset ℝ², S ⊆ B ∧ S.card = 12) :
    12 ≤ B.card := by
  have hpos : (0 : ℝ) < (A'.card : ℝ) := by
    have hWpos : (0 : ℝ) < (W.card : ℝ) := by exact_mod_cast (show 0 < W.card by omega)
    have : (0 : ℝ) < η * (W.card : ℝ) ^ 2 := by positivity
    linarith
  have hAne : A'.Nonempty := Finset.card_pos.mp (by exact_mod_cast hpos)
  obtain ⟨L, hL⟩ := hAne
  obtain ⟨S, hSB, hScard⟩ := h12 L hL
  calc 12 = S.card := hScard.symm
    _ ≤ B.card := Finset.card_le_card hSB

def H1 : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∀ η : ℝ, 0 < η → η < 1 / 6 → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
  ∀ W B : Finset ℝ², N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
  B ⊆ W → 12 ≤ B.card → (B.card : ℝ) ^ 2 ≤ (C : ℝ) * W.card →
  ∀ A' : Finset (AffineSubspace ℝ ℝ²), η * (W.card : ℝ) ^ 2 ≤ A'.card →
  (∀ L ∈ A', (W.filter (fun p => p ∈ L)).card = 3) →
  (∀ L ∈ A', (∀ q ∈ B, q ∉ L) ∧
    (∀ p ∈ W, ∀ q ∈ W, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0) ∧
    ∃ p₁ ∈ W \ B, ∃ p₂ ∈ W \ B, ∃ p₃ ∈ W \ B,
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ L = line[ℝ, p₁, p₂] ∧ p₃ ∈ L ∧
      ∃ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ : ℝ²,
        ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃} : Finset ℝ²) ⊆ B ∧
        ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃} : Finset ℝ²).card = 12 ∧
        line[ℝ, a₁, b₁] ≠ line[ℝ, c₁, d₁] ∧ p₁ ∈ line[ℝ, a₁, b₁] ∧ p₁ ∈ line[ℝ, c₁, d₁] ∧
        line[ℝ, a₂, b₂] ≠ line[ℝ, c₂, d₂] ∧ p₂ ∈ line[ℝ, a₂, b₂] ∧ p₂ ∈ line[ℝ, c₂, d₂] ∧
        line[ℝ, a₃, b₃] ≠ line[ℝ, c₃, d₃] ∧ p₃ ∈ line[ℝ, a₃, b₃] ∧ p₃ ∈ line[ℝ, c₃, d₃]) →
  ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
    c * (W.card : ℝ) ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card

def H2 : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∀ η : ℝ, 0 < η → η < 1 / 6 → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
  ∀ W B : Finset ℝ², N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
  B ⊆ W → 12 ≤ B.card → (B.card : ℝ) ^ 2 ≤ (C : ℝ) * W.card →
  ∀ A' : Finset (AffineSubspace ℝ ℝ²), η * (W.card : ℝ) ^ 2 ≤ A'.card →
  (∀ L ∈ A', 4 ≤ (W.filter (fun p => p ∈ L)).card) →
  (∀ L ∈ A', (∀ q ∈ B, q ∉ L) ∧
    (∀ p ∈ W, ∀ q ∈ W, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0) ∧
    ∃ p₁ ∈ W \ B, ∃ p₂ ∈ W \ B, ∃ p₃ ∈ W \ B,
      p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ ∧ L = line[ℝ, p₁, p₂] ∧ p₃ ∈ L ∧
      ∃ a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ a₃ b₃ c₃ d₃ : ℝ²,
        ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃} : Finset ℝ²) ⊆ B ∧
        ({a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃} : Finset ℝ²).card = 12 ∧
        line[ℝ, a₁, b₁] ≠ line[ℝ, c₁, d₁] ∧ p₁ ∈ line[ℝ, a₁, b₁] ∧ p₁ ∈ line[ℝ, c₁, d₁] ∧
        line[ℝ, a₂, b₂] ≠ line[ℝ, c₂, d₂] ∧ p₂ ∈ line[ℝ, a₂, b₂] ∧ p₂ ∈ line[ℝ, c₂, d₂] ∧
        line[ℝ, a₃, b₃] ≠ line[ℝ, c₃, d₃] ∧ p₃ ∈ line[ℝ, a₃, b₃] ∧ p₃ ∈ line[ℝ, c₃, d₃]) →
  ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
    c * (W.card : ℝ) ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R1.H2 := by
  intro h1 h2 C η hη
  by_cases hvalid : 1 ≤ C ∧ η < 1 / 6
  · obtain ⟨hC1, hηlt⟩ := hvalid
    have hη2pos : 0 < η / 2 := by linarith
    have hη2lt : η / 2 < 1 / 6 := by linarith
    obtain ⟨d1, c1, hc1, N1, hH1⟩ := h1 C hC1 (η / 2) hη2pos hη2lt
    obtain ⟨d2, c2, hc2, N2, hH2⟩ := h2 C hC1 (η / 2) hη2pos hη2lt
    refine ⟨max d1 d2, min c1 c2, lt_min hc1 hc2, max 1 (max N1 N2), ?_⟩
    intro W B hW hNC hBW hBC A' hA'card hA'
    have hW1 : 1 ≤ W.card := le_trans (le_max_left 1 _) hW
    have hWN1 : N1 ≤ W.card := le_trans (le_trans (le_max_left N1 N2) (le_max_right 1 _)) hW
    have hWN2 : N2 ≤ W.card := le_trans (le_trans (le_max_right N1 N2) (le_max_right 1 _)) hW
    have hB12 : 12 ≤ B.card := anchor_card_ge_12 hη hW1 hA'card (fun L hL => by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃,
        hsub, hcard, _⟩ := hA' L hL
      exact ⟨_, hsub, hcard⟩)
    let A3 := A'.filter (fun L => (W.filter (fun p => p ∈ L)).card = 3)
    let A4 := A'.filter (fun L => 4 ≤ (W.filter (fun p => p ∈ L)).card)
    have hcover : A'.card ≤ A3.card + A4.card := by
      have hsub : A' ⊆ A3 ∪ A4 := by
        intro L hL
        obtain ⟨_, _, p₁, hp1, p₂, hp2, p₃, hp3, h12, h13, h23, hLeq, hp3L, _⟩ := hA' L hL
        have hp1L : p₁ ∈ L := by rw [hLeq]; exact left_mem_affineSpan_pair ℝ p₁ p₂
        have hp2L : p₂ ∈ L := by rw [hLeq]; exact right_mem_affineSpan_pair ℝ p₁ p₂
        have h3 : 3 ≤ (W.filter (fun p => p ∈ L)).card :=
          card_ge_three_of_distinct
            (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp1).1, hp1L⟩)
            (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp2).1, hp2L⟩)
            (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp3).1, hp3L⟩) h12 h13 h23
        by_cases heq3 : (W.filter (fun p => p ∈ L)).card = 3
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, heq3⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, by omega⟩)
      exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le A3 A4)
    have hsplit : (η / 2) * (W.card : ℝ) ^ 2 ≤ A3.card ∨ (η / 2) * (W.card : ℝ) ^ 2 ≤ A4.card := by
      have hcast : (A'.card : ℝ) ≤ (A3.card : ℝ) + (A4.card : ℝ) := by exact_mod_cast hcover
      by_contra hboth
      push Not at hboth
      linarith
    rcases hsplit with hA3card | hA4card
    · obtain ⟨F, hFne, hFdeg, hFcard⟩ :=
        hH1 W B hWN1 hNC hBW hB12 hBC A3 hA3card
          (fun L hL => (Finset.mem_filter.mp hL).2)
          (fun L hL => hA' L (Finset.mem_filter.mp hL).1)
      refine ⟨F, hFne, le_trans hFdeg (le_max_left d1 d2), ?_⟩
      have hmin : min c1 c2 * (W.card : ℝ) ≤ c1 * (W.card : ℝ) :=
        mul_le_mul_of_nonneg_right (min_le_left c1 c2) (Nat.cast_nonneg W.card)
      exact le_trans hmin hFcard
    · obtain ⟨F, hFne, hFdeg, hFcard⟩ :=
        hH2 W B hWN2 hNC hBW hB12 hBC A4 hA4card
          (fun L hL => (Finset.mem_filter.mp hL).2)
          (fun L hL => hA' L (Finset.mem_filter.mp hL).1)
      refine ⟨F, hFne, le_trans hFdeg (le_max_right d1 d2), ?_⟩
      have hmin : min c1 c2 * (W.card : ℝ) ≤ c2 * (W.card : ℝ) :=
        mul_le_mul_of_nonneg_right (min_le_right c1 c2) (Nat.cast_nonneg W.card)
      exact le_trans hmin hFcard
  · refine ⟨1, 1, zero_lt_one, 1, ?_⟩
    intro W B hW _hNC hBW hBC A' hA'card hA'
    exfalso
    have hB12 : 12 ≤ B.card := anchor_card_ge_12 hη hW hA'card (fun L hL => by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃,
        hsub, hcard, _⟩ := hA' L hL
      exact ⟨_, hsub, hcard⟩)
    have hC1 : 1 ≤ C := by
      by_contra hC0
      have hCz : C = 0 := by omega
      rw [hCz] at hBC
      simp only [Nat.cast_zero, zero_mul] at hBC
      have hBpos : (12 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hB12
      nlinarith
    have h6 : 6 * A'.card ≤ (W \ B).card * ((W \ B).card - 1) :=
      six_card_le_offDiag (fun L hL => by
        obtain ⟨_, _, p₁, hp1, p₂, hp2, p₃, hp3, h12, h13, h23, hLeq, hp3L, _⟩ := hA' L hL
        exact ⟨p₁, hp1, p₂, hp2, p₃, hp3, h12, h13, h23, hLeq, hp3L⟩)
    have hsdiff : (W \ B).card < W.card := by
      rw [Finset.card_sdiff_of_subset hBW]
      omega
    have hlt_nat : 6 * A'.card < W.card ^ 2 := by
      have h1 : (W \ B).card * ((W \ B).card - 1) ≤ (W \ B).card ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have h2 : (W \ B).card ^ 2 < W.card ^ 2 := Nat.pow_lt_pow_left hsdiff (by decide)
      omega
    have hlt_real : 6 * (A'.card : ℝ) < (W.card : ℝ) ^ 2 := by exact_mod_cast hlt_nat
    have hηlt : η < 1 / 6 := by
      have hWpos : (0 : ℝ) < (W.card : ℝ) ^ 2 := by
        have : (0 : ℝ) < (W.card : ℝ) := by exact_mod_cast (show 0 < W.card by omega)
        positivity
      nlinarith
    exact hvalid ⟨hC1, hηlt⟩

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R1_H2_R1
