import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R1

-- Reduction Erdos101.erdos_101.R1.H1.R1.H1.R2.H2.R1.H2.R1
-- Uses: #251688
-- Proves universal density and anchor lower bounds:
-- (1) pair_bound forces 13 ≤ s (closing all 0 < s ≤ 12 unconditionally);
-- (2) pencil_bound forces 9 * n ≤ s * V.card (marked set V has linear size);
-- (3) the 16 color classes on any line L ∈ G' force 16 ≤ B.card (closing C = 0 unconditionally).
-- Splits the remaining regime (13 ≤ s, 1 ≤ C) into sparse V (2 * V.card ≤ n) vs dense V (n < 2 * V.card).

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R1_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

private lemma density_param_ge_13 {s n : ℕ} (hn : 1 ≤ n)
    {T : Finset ℝ²} (hTn : T.card ≤ n)
    {G' : Finset (AffineSubspace ℝ ℝ²)} (hG'card : n ^ 2 ≤ s * G'.card)
    (hG'4 : ∀ L ∈ G', L ∈ linesWithPointsFor 4 (T : Set ℝ²)) :
    13 ≤ s := by
  have hpair : 12 * G'.card ≤ T.card * (T.card - 1) :=
    OMA.R_Erdos101_erdos_101_R1.pair_bound hG'4
  have hTmul : T.card * (T.card - 1) ≤ n * (n - 1) :=
    Nat.mul_le_mul hTn (Nat.sub_le_sub_right hTn 1)
  have h1 : 12 * n ^ 2 ≤ s * (n * (n - 1)) := by
    calc 12 * n ^ 2 ≤ 12 * (s * G'.card) := Nat.mul_le_mul_left 12 hG'card
      _ = s * (12 * G'.card) := by ring
      _ ≤ s * (T.card * (T.card - 1)) := Nat.mul_le_mul_left s hpair
      _ ≤ s * (n * (n - 1)) := Nat.mul_le_mul_left s hTmul
  by_contra hs
  push_neg at hs
  have hs12 : s ≤ 12 := by omega
  have h2 : s * (n * (n - 1)) ≤ 12 * (n * (n - 1)) := Nat.mul_le_mul_right _ hs12
  have hlt : n * (n - 1) < n ^ 2 := by
    rw [sq]
    exact Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hn Nat.one_pos) hn
  have h3 : 12 * (n * (n - 1)) < 12 * n ^ 2 := Nat.mul_lt_mul_of_pos_left hlt (by decide)
  omega

private lemma marked_density {T V : Finset ℝ²} {G' : Finset (AffineSubspace ℝ ℝ²)}
    (hVT : V ⊆ T)
    (hG'4 : ∀ L ∈ G', L ∈ linesWithPointsFor 4 (T : Set ℝ²))
    (hV3 : ∀ L ∈ G', 3 ≤ (V.filter (fun p => p ∈ L)).card) :
    9 * G'.card ≤ V.card * (T.card - 1) := by
  have hcount : (∑ L ∈ G', (V.filter (fun p => p ∈ L)).card) =
      ∑ p ∈ V, (G'.filter (fun L => p ∈ L)).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun L p => p ∈ L)
  have hlow : 3 * G'.card ≤ ∑ L ∈ G', (V.filter (fun p => p ∈ L)).card := by
    calc 3 * G'.card = ∑ _L ∈ G', 3 := by simp [mul_comm]
      _ ≤ ∑ L ∈ G', (V.filter (fun p => p ∈ L)).card := Finset.sum_le_sum hV3
  calc 9 * G'.card = 3 * (3 * G'.card) := by omega
    _ ≤ 3 * ∑ L ∈ G', (V.filter (fun p => p ∈ L)).card := Nat.mul_le_mul_left 3 hlow
    _ = 3 * ∑ p ∈ V, (G'.filter (fun L => p ∈ L)).card := by rw [hcount]
    _ = ∑ p ∈ V, 3 * (G'.filter (fun L => p ∈ L)).card := Finset.mul_sum ..
    _ ≤ ∑ _p ∈ V, (T.card - 1) :=
      Finset.sum_le_sum fun p hp => OMA.R_Erdos101_erdos_101_R1.pencil_bound hG'4 (hVT hp)
    _ = V.card * (T.card - 1) := by simp

private lemma marked_linear {s n : ℕ} (hn : 1 ≤ n)
    {T V : Finset ℝ²} (hTn : T.card ≤ n) (hVT : V ⊆ T)
    {G' : Finset (AffineSubspace ℝ ℝ²)} (hG'card : n ^ 2 ≤ s * G'.card)
    (hG'4 : ∀ L ∈ G', L ∈ linesWithPointsFor 4 (T : Set ℝ²))
    (hV3 : ∀ L ∈ G', 3 ≤ (V.filter (fun p => p ∈ L)).card) :
    9 * n ≤ s * V.card := by
  have hmd : 9 * G'.card ≤ V.card * (T.card - 1) := marked_density hVT hG'4 hV3
  have hsub : T.card - 1 ≤ n := le_trans (Nat.sub_le _ _) hTn
  have h1 : (9 * n) * n ≤ (s * V.card) * n := by
    calc (9 * n) * n = 9 * n ^ 2 := by ring
      _ ≤ 9 * (s * G'.card) := Nat.mul_le_mul_left 9 hG'card
      _ = s * (9 * G'.card) := by ring
      _ ≤ s * (V.card * (T.card - 1)) := Nat.mul_le_mul_left s hmd
      _ ≤ s * (V.card * n) := Nat.mul_le_mul_left s (Nat.mul_le_mul_left V.card hsub)
      _ = (s * V.card) * n := by ring
  exact Nat.le_of_mul_le_mul_right h1 hn

private lemma anchor_card_ge_16 {s n : ℕ} (hn : 1 ≤ n)
    {T B : Finset ℝ²}
    {W : ℝ² → Finset ℝ²} {χ : ℝ² → Fin 4 × Fin 4}
    {G' : Finset (AffineSubspace ℝ ℝ²)} (hG'card : n ^ 2 ≤ s * G'.card)
    (hW : ∀ p ∈ T, p ∉ B → W p ⊆ B)
    (hG' : ∀ L ∈ G', (∀ p ∈ T, p ∈ L → p ∉ B) ∧
      ∃ pts : Fin 4 ↪ ℝ², ∀ i, pts i ∈ T ∧ pts i ∈ L ∧
        ∀ j : Fin 4, ∃ a ∈ W (pts i), χ a = (i, j)) :
    16 ≤ B.card := by
  have hG'ne : G'.Nonempty := by
    apply Finset.card_pos.mp
    by_contra h0
    have hcard0 : G'.card = 0 := by omega
    rw [hcard0, mul_zero] at hG'card
    have hn2 : 1 ≤ n ^ 2 := by nlinarith
    omega
  obtain ⟨L, hL⟩ := hG'ne
  obtain ⟨hLnotB, pts, hpts⟩ := hG' L hL
  have hex : ∀ ij : Fin 4 × Fin 4, ∃ a ∈ B, χ a = ij := by
    intro ⟨i, j⟩
    obtain ⟨hpiT, hpiL, hcolor⟩ := hpts i
    obtain ⟨a, haW, haχ⟩ := hcolor j
    have haB : a ∈ B := hW (pts i) hpiT (hLnotB (pts i) hpiT hpiL) haW
    exact ⟨a, haB, haχ⟩
  choose f hfB hfχ using hex
  have hinj : Function.Injective f := by
    intro x y hxy
    rw [← hfχ x, ← hfχ y, hxy]
  have hsub : Finset.univ.image f ⊆ B := by
    intro a ha
    obtain ⟨ij, _, rfl⟩ := Finset.mem_image.mp ha
    exact hfB ij
  have hcard : (Finset.univ.image f).card = 16 := by
    rw [Finset.card_image_of_injective _ hinj]
    simp
  calc 16 = (Finset.univ.image f).card := hcard.symm
    _ ≤ B.card := Finset.card_le_card hsub

def H1 : Prop :=
  ∀ s C : ℕ, 13 ≤ s → 1 ≤ C → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ n : ℕ, N ≤ n → ∀ T V B : Finset ℝ², T.card ≤ n → B ⊆ V → V ⊆ T →
      NonCollinearFor 5 (T : Set ℝ²) → B.card ^ 2 ≤ C * n →
      9 * n ≤ s * V.card → 16 ≤ B.card → 2 * V.card ≤ n →
      ∀ (W : ℝ² → Finset ℝ²) (χ : ℝ² → Fin 4 × Fin 4)
        (G' : Finset (AffineSubspace ℝ ℝ²)), n ^ 2 ≤ s * G'.card →
      (∀ p ∈ T, p ∉ B → W p ⊆ B ∧ (W p).card = 4 ∧
        ∃ a ∈ W p, ∃ b ∈ W p, ∃ c' ∈ W p, ∃ e ∈ W p,
          a ≠ b ∧ c' ≠ e ∧ line[ℝ, a, b] ≠ line[ℝ, c', e] ∧
          p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c', e]) →
      (∀ L ∈ G', 3 ≤ (V.filter (fun p => p ∈ L)).card) →
      (∀ L ∈ G', L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
        (∀ p ∈ T, p ∈ L → p ∉ B) ∧
        (∀ p ∈ T, p ∈ L → ∀ q ∈ T, q ∈ L → p ≠ q →
          ∀ a ∈ W p, ∀ b ∈ W p, ∀ z ∈ W q, z ∉ line[ℝ, a, b]) ∧
        (∀ p ∈ T, ∀ q ∈ T, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0) ∧
        ∃ pts : Fin 4 ↪ ℝ², ∀ i, pts i ∈ T ∧ pts i ∈ L ∧
          ∀ j : Fin 4, ∃ a ∈ W (pts i), χ a = (i, j)) →
      ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ d ∧
        c * (n : ℝ) ≤ (V.filter (fun p => eval (fun i => p i) P = 0)).card

def H2 : Prop :=
  ∀ s C : ℕ, 13 ≤ s → 1 ≤ C → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ n : ℕ, N ≤ n → ∀ T V B : Finset ℝ², T.card ≤ n → B ⊆ V → V ⊆ T →
      NonCollinearFor 5 (T : Set ℝ²) → B.card ^ 2 ≤ C * n →
      16 ≤ B.card → n < 2 * V.card →
      ∀ (W : ℝ² → Finset ℝ²) (χ : ℝ² → Fin 4 × Fin 4)
        (G' : Finset (AffineSubspace ℝ ℝ²)), n ^ 2 ≤ s * G'.card →
      (∀ p ∈ T, p ∉ B → W p ⊆ B ∧ (W p).card = 4 ∧
        ∃ a ∈ W p, ∃ b ∈ W p, ∃ c' ∈ W p, ∃ e ∈ W p,
          a ≠ b ∧ c' ≠ e ∧ line[ℝ, a, b] ≠ line[ℝ, c', e] ∧
          p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c', e]) →
      (∀ L ∈ G', 3 ≤ (V.filter (fun p => p ∈ L)).card) →
      (∀ L ∈ G', L ∈ linesWithPointsFor 4 (T : Set ℝ²) ∧
        (∀ p ∈ T, p ∈ L → p ∉ B) ∧
        (∀ p ∈ T, p ∈ L → ∀ q ∈ T, q ∈ L → p ≠ q →
          ∀ a ∈ W p, ∀ b ∈ W p, ∀ z ∈ W q, z ∉ line[ℝ, a, b]) ∧
        (∀ p ∈ T, ∀ q ∈ T, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0) ∧
        ∃ pts : Fin 4 ↪ ℝ², ∀ i, pts i ∈ T ∧ pts i ∈ L ∧
          ∀ j : Fin 4, ∃ a ∈ W (pts i), χ a = (i, j)) →
      ∃ P : MvPolynomial (Fin 2) ℝ, P ≠ 0 ∧ P.totalDegree ≤ d ∧
        c * (n : ℝ) ≤ (V.filter (fun p => eval (fun i => p i) P = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R1.H2 := by
  intro h1 h2 s C hs
  by_cases hvalid : 13 ≤ s ∧ 1 ≤ C
  · obtain ⟨hs13, hC1⟩ := hvalid
    obtain ⟨d1, c1, hc1, N1, hH1⟩ := h1 s C hs13 hC1
    obtain ⟨d2, c2, hc2, N2, hH2⟩ := h2 s C hs13 hC1
    refine ⟨max d1 d2, min c1 c2, lt_min hc1 hc2, max 1 (max N1 N2), ?_⟩
    intro n hn T V B hTn hBV hVT hNC hBC W χ G' hG'card hW hV3 hG'
    have hn1 : 1 ≤ n := le_trans (le_max_left 1 _) hn
    have hnN1 : N1 ≤ n := le_trans (le_trans (le_max_left N1 N2) (le_max_right 1 _)) hn
    have hnN2 : N2 ≤ n := le_trans (le_trans (le_max_right N1 N2) (le_max_right 1 _)) hn
    have hml : 9 * n ≤ s * V.card :=
      marked_linear hn1 hTn hVT hG'card (fun L hL => (hG' L hL).1) hV3
    have hB16 : 16 ≤ B.card :=
      anchor_card_ge_16 hn1 hG'card (fun p hp hpB => (hW p hp hpB).1)
        (fun L hL => ⟨(hG' L hL).2.1, (hG' L hL).2.2.2.2⟩)
    by_cases hsparse : 2 * V.card ≤ n
    · obtain ⟨P, hPne, hPdeg, hPcard⟩ :=
        hH1 n hnN1 T V B hTn hBV hVT hNC hBC hml hB16 hsparse W χ G' hG'card hW hV3 hG'
      refine ⟨P, hPne, le_trans hPdeg (le_max_left d1 d2), ?_⟩
      have hmin : min c1 c2 * (n : ℝ) ≤ c1 * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (min_le_left c1 c2) (Nat.cast_nonneg n)
      exact le_trans hmin hPcard
    · push_neg at hsparse
      obtain ⟨P, hPne, hPdeg, hPcard⟩ :=
        hH2 n hnN2 T V B hTn hBV hVT hNC hBC hB16 hsparse W χ G' hG'card hW hV3 hG'
      refine ⟨P, hPne, le_trans hPdeg (le_max_right d1 d2), ?_⟩
      have hmin : min c1 c2 * (n : ℝ) ≤ c2 * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (min_le_right c1 c2) (Nat.cast_nonneg n)
      exact le_trans hmin hPcard
  · refine ⟨1, 1, zero_lt_one, 1, ?_⟩
    intro n hn T V B hTn _hBV _hVT _hNC hBC W χ G' hG'card hW _hV3 hG'
    exfalso
    have hs13 : 13 ≤ s :=
      density_param_ge_13 hn hTn hG'card (fun L hL => (hG' L hL).1)
    have hB16 : 16 ≤ B.card :=
      anchor_card_ge_16 hn hG'card (fun p hp hpB => (hW p hp hpB).1)
        (fun L hL => ⟨(hG' L hL).2.1, (hG' L hL).2.2.2.2⟩)
    have hC1 : 1 ≤ C := by
      by_contra hC0
      have hCz : C = 0 := by omega
      rw [hCz, zero_mul] at hBC
      have h16sq : 256 ≤ B.card ^ 2 := by nlinarith
      omega
    exact hvalid ⟨hs13, hC1⟩

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R2_H2_R1_H2_R1
