import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R2

-- Reduction Erdos101.erdos_101.R1.H1.R1.H1.R3.H2.R2.H3.R1
-- Proves universal anchor and three-partite density bounds:
-- (1) every line L ∈ A2 witnesses 12 distinct anchors in B, forcing 12 ≤ B.card and closing C = 0;
-- (2) pairwise disjointness of U1, U2, U3 ⊆ W \ B gives A2.card ≤ U_i.card * U_j.card for i ≠ j,
--     forcing 9 * A2.card ≤ (W \ B).card ^ 2 < W.card ^ 2 (closing all 1/9 ≤ ρ unconditionally)
--     and linear part sizes ρ * W.card ≤ U1.card, U2.card, U3.card.
-- Splits the remaining regime (1 ≤ C, 0 < ρ < 1/9) at 3 * U1.card ≤ W.card (H1) vs W.card < 3 * U1.card (H2).

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R2_H3_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

private lemma anchor_card_ge_12 {W B : Finset ℝ²} {ρ : ℝ} (hρ : 0 < ρ) (hW : 1 ≤ W.card)
    {A2 : Finset (AffineSubspace ℝ ℝ²)} (hA2card : ρ * (W.card : ℝ) ^ 2 ≤ A2.card)
    (h12 : ∀ L ∈ A2, ∃ S : Finset ℝ², S ⊆ B ∧ S.card = 12) :
    12 ≤ B.card := by
  have hpos : (0 : ℝ) < (A2.card : ℝ) := by
    have hWpos : (0 : ℝ) < (W.card : ℝ) := by exact_mod_cast (show 0 < W.card by omega)
    have : (0 : ℝ) < ρ * (W.card : ℝ) ^ 2 := by positivity
    linarith
  have hAne : A2.Nonempty := Finset.card_pos.mp (by exact_mod_cast hpos)
  obtain ⟨L, hL⟩ := hAne
  obtain ⟨S, hSB, hScard⟩ := h12 L hL
  calc 12 = S.card := hScard.symm
    _ ≤ B.card := Finset.card_le_card hSB

private lemma line_card_le_prod {X Y : Finset ℝ²} (hdisj : Disjoint X Y)
    {A2 : Finset (AffineSubspace ℝ ℝ²)}
    (hmeet : ∀ L ∈ A2, (X.filter (fun p => p ∈ L)).Nonempty ∧ (Y.filter (fun p => p ∈ L)).Nonempty)
    (hspan : ∀ L ∈ A2, ∃ p₁ p₂ : ℝ², L = line[ℝ, p₁, p₂]) :
    A2.card ≤ X.card * Y.card := by
  have hex : ∀ L : AffineSubspace ℝ ℝ², L ∈ A2 → ∃ pq : ℝ² × ℝ²,
      pq ∈ X ×ˢ Y ∧ L = line[ℝ, pq.1, pq.2] := by
    intro L hL
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := hmeet L hL
    obtain ⟨hxX, hxL⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyY, hyL⟩ := Finset.mem_filter.mp hy
    have hne : x ≠ y := fun h => Finset.disjoint_left.mp hdisj hxX (h ▸ hyY)
    obtain ⟨p₁, p₂, hLeq⟩ := hspan L hL
    have hspan_eq : line[ℝ, x, y] = L := by
      rw [hLeq] at hxL hyL ⊢
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne hxL hyL hne
    exact ⟨(x, y), Finset.mem_product.mpr ⟨hxX, hyY⟩, hspan_eq.symm⟩
  let f : {L // L ∈ A2} → ℝ² × ℝ² := fun L => Classical.choose (hex L.1 L.2)
  have hfmem : ∀ L : {L // L ∈ A2}, f L ∈ X ×ˢ Y := fun L =>
    (Classical.choose_spec (hex L.1 L.2)).1
  have hfinj : Function.Injective f := by
    intro L1 L2 hfeq
    apply Subtype.ext
    have h1 := (Classical.choose_spec (hex L1.1 L1.2)).2
    have h2 := (Classical.choose_spec (hex L2.1 L2.2)).2
    rw [h1, h2]
    exact congrArg (fun pq : ℝ² × ℝ² => line[ℝ, pq.1, pq.2]) hfeq
  have hsub : A2.attach.image f ⊆ X ×ˢ Y := by
    intro pq hpq
    obtain ⟨L, _, rfl⟩ := Finset.mem_image.mp hpq
    exact hfmem L
  have hcard : A2.card ≤ (X ×ˢ Y).card := by
    calc A2.card = A2.attach.card := Finset.card_attach.symm
      _ = (A2.attach.image f).card := (Finset.card_image_of_injective _ hfinj).symm
      _ ≤ (X ×ˢ Y).card := Finset.card_le_card hsub
  simpa [Finset.card_product] using hcard

private lemma nine_card_le_sdiff_sq {W B U1 U2 U3 : Finset ℝ²}
    (hU1 : U1 ⊆ W \ B) (hU2 : U2 ⊆ W \ B) (hU3 : U3 ⊆ W \ B)
    (hd12 : Disjoint U1 U2) (hd13 : Disjoint U1 U3) (hd23 : Disjoint U2 U3)
    {A2 : Finset (AffineSubspace ℝ ℝ²)}
    (h12 : A2.card ≤ U1.card * U2.card) (h13 : A2.card ≤ U1.card * U3.card)
    (h23 : A2.card ≤ U2.card * U3.card) :
    9 * A2.card ≤ (W \ B).card ^ 2 := by
  have hsum_le : U1.card + U2.card + U3.card ≤ (W \ B).card := by
    have hsub : U1 ∪ U2 ∪ U3 ⊆ W \ B :=
      Finset.union_subset (Finset.union_subset hU1 hU2) hU3
    have hd12_3 : Disjoint (U1 ∪ U2) U3 := Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩
    have hcard : (U1 ∪ U2 ∪ U3).card = U1.card + U2.card + U3.card := by
      rw [Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12]
    linarith [Finset.card_le_card hsub]
  have hamgm : 3 * (U1.card * U2.card + U1.card * U3.card + U2.card * U3.card) ≤
      (U1.card + U2.card + U3.card) ^ 2 := by
    zify
    nlinarith [sq_nonneg ((U1.card : ℤ) - (U2.card : ℤ)),
      sq_nonneg ((U1.card : ℤ) - (U3.card : ℤ)),
      sq_nonneg ((U2.card : ℤ) - (U3.card : ℤ))]
  have hsq : (U1.card + U2.card + U3.card) ^ 2 ≤ (W \ B).card ^ 2 :=
    Nat.pow_le_pow_left hsum_le 2
  omega

private lemma part_linear_size {W X Y : Finset ℝ²} {ρ : ℝ} (hW : 1 ≤ W.card)
    (hYW : Y ⊆ W) {A2 : Finset (AffineSubspace ℝ ℝ²)}
    (hA2card : ρ * (W.card : ℝ) ^ 2 ≤ (A2.card : ℝ))
    (hprod : A2.card ≤ X.card * Y.card) :
    ρ * (W.card : ℝ) ≤ (X.card : ℝ) := by
  have hWpos : (0 : ℝ) < (W.card : ℝ) := by exact_mod_cast (show 0 < W.card by omega)
  have hYle : (Y.card : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast Finset.card_le_card hYW
  have hprodr : (A2.card : ℝ) ≤ (X.card : ℝ) * (Y.card : ℝ) := by exact_mod_cast hprod
  have h1 : ρ * (W.card : ℝ) * (W.card : ℝ) ≤ (X.card : ℝ) * (W.card : ℝ) := by
    calc ρ * (W.card : ℝ) * (W.card : ℝ) = ρ * (W.card : ℝ) ^ 2 := by ring
      _ ≤ (A2.card : ℝ) := hA2card
      _ ≤ (X.card : ℝ) * (Y.card : ℝ) := hprodr
      _ ≤ (X.card : ℝ) * (W.card : ℝ) :=
        mul_le_mul_of_nonneg_left hYle (Nat.cast_nonneg X.card)
  exact le_of_mul_le_mul_right h1 hWpos

def H1 : Prop :=
  ∀ C : ℕ, 1 ≤ C → ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 9 → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
  ∀ W B U1 U2 U3 : Finset ℝ², N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
  B ⊆ W → 12 ≤ B.card → (B.card : ℝ) ^ 2 ≤ (C : ℝ) * W.card →
  U1 ⊆ W \ B → U2 ⊆ W \ B → U3 ⊆ W \ B →
  Disjoint U1 U2 → Disjoint U1 U3 → Disjoint U2 U3 →
  ρ * (W.card : ℝ) ≤ U1.card → ρ * (W.card : ℝ) ≤ U2.card → ρ * (W.card : ℝ) ≤ U3.card →
  3 * U1.card ≤ W.card →
  ∀ A2 : Finset (AffineSubspace ℝ ℝ²), ρ * (W.card : ℝ) ^ 2 ≤ (A2.card : ℝ) →
  (∀ L ∈ A2, (U1.filter (fun p => p ∈ L)).Nonempty ∧
    (U2.filter (fun p => p ∈ L)).Nonempty ∧ (U3.filter (fun p => p ∈ L)).Nonempty) →
  (∀ p ∈ U1 ∪ U2 ∪ U3, ρ * (W.card : ℝ) ≤ ((A2.filter (fun L => p ∈ L)).card : ℝ)) →
  (∀ L ∈ A2, (∀ q ∈ B, q ∉ L) ∧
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
  ∀ C : ℕ, 1 ≤ C → ∀ ρ : ℝ, 0 < ρ → ρ < 1 / 9 → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
  ∀ W B U1 U2 U3 : Finset ℝ², N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
  B ⊆ W → 12 ≤ B.card → (B.card : ℝ) ^ 2 ≤ (C : ℝ) * W.card →
  U1 ⊆ W \ B → U2 ⊆ W \ B → U3 ⊆ W \ B →
  Disjoint U1 U2 → Disjoint U1 U3 → Disjoint U2 U3 →
  ρ * (W.card : ℝ) ≤ U2.card → ρ * (W.card : ℝ) ≤ U3.card →
  W.card < 3 * U1.card →
  ∀ A2 : Finset (AffineSubspace ℝ ℝ²), ρ * (W.card : ℝ) ^ 2 ≤ (A2.card : ℝ) →
  (∀ L ∈ A2, (U1.filter (fun p => p ∈ L)).Nonempty ∧
    (U2.filter (fun p => p ∈ L)).Nonempty ∧ (U3.filter (fun p => p ∈ L)).Nonempty) →
  (∀ p ∈ U1 ∪ U2 ∪ U3, ρ * (W.card : ℝ) ≤ ((A2.filter (fun L => p ∈ L)).card : ℝ)) →
  (∀ L ∈ A2, (∀ q ∈ B, q ∉ L) ∧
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

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R2.H3 := by
  intro h1 h2 C ρ hρ
  by_cases hvalid : 1 ≤ C ∧ ρ < 1 / 9
  · obtain ⟨hC1, hρlt⟩ := hvalid
    obtain ⟨d1, c1, hc1, N1, hH1⟩ := h1 C hC1 ρ hρ hρlt
    obtain ⟨d2, c2, hc2, N2, hH2⟩ := h2 C hC1 ρ hρ hρlt
    refine ⟨max d1 d2, min c1 c2, lt_min hc1 hc2, max 1 (max N1 N2), ?_⟩
    intro W B U1 U2 U3 hW hNC hBW hBC hU1 hU2 hU3 hd12 hd13 hd23 A2 hA2card hmeet hdeg hA2
    have hW1 : 1 ≤ W.card := le_trans (le_max_left 1 _) hW
    have hWN1 : N1 ≤ W.card := le_trans (le_trans (le_max_left N1 N2) (le_max_right 1 _)) hW
    have hWN2 : N2 ≤ W.card := le_trans (le_trans (le_max_right N1 N2) (le_max_right 1 _)) hW
    have hB12 : 12 ≤ B.card := anchor_card_ge_12 hρ hW1 hA2card (fun L hL => by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃,
        hsub, hcard, _⟩ := hA2 L hL
      exact ⟨_, hsub, hcard⟩)
    have hspan : ∀ L ∈ A2, ∃ p₁ p₂ : ℝ², L = line[ℝ, p₁, p₂] := fun L hL => by
      obtain ⟨_, p₁, _, p₂, _, _, _, _, _, _, hLeq, _⟩ := hA2 L hL
      exact ⟨p₁, p₂, hLeq⟩
    have hp12 : A2.card ≤ U1.card * U2.card :=
      line_card_le_prod hd12 (fun L hL => ⟨(hmeet L hL).1, (hmeet L hL).2.1⟩) hspan
    have hp21 : A2.card ≤ U2.card * U1.card := by simpa [mul_comm] using hp12
    have hp31 : A2.card ≤ U3.card * U1.card :=
      line_card_le_prod hd13.symm (fun L hL => ⟨(hmeet L hL).2.2, (hmeet L hL).1⟩) hspan
    have hU1lin : ρ * (W.card : ℝ) ≤ U1.card :=
      part_linear_size hW1 (hU2.trans Finset.sdiff_subset) hA2card hp12
    have hU2lin : ρ * (W.card : ℝ) ≤ U2.card :=
      part_linear_size hW1 (hU1.trans Finset.sdiff_subset) hA2card hp21
    have hU3lin : ρ * (W.card : ℝ) ≤ U3.card :=
      part_linear_size hW1 (hU1.trans Finset.sdiff_subset) hA2card hp31
    by_cases hU1small : 3 * U1.card ≤ W.card
    · obtain ⟨F, hFne, hFdeg, hFcard⟩ :=
        hH1 W B U1 U2 U3 hWN1 hNC hBW hB12 hBC hU1 hU2 hU3 hd12 hd13 hd23
          hU1lin hU2lin hU3lin hU1small A2 hA2card hmeet hdeg hA2
      refine ⟨F, hFne, le_trans hFdeg (le_max_left d1 d2), ?_⟩
      have hmin : min c1 c2 * (W.card : ℝ) ≤ c1 * (W.card : ℝ) :=
        mul_le_mul_of_nonneg_right (min_le_left c1 c2) (Nat.cast_nonneg W.card)
      exact le_trans hmin hFcard
    · push Not at hU1small
      obtain ⟨F, hFne, hFdeg, hFcard⟩ :=
        hH2 W B U1 U2 U3 hWN2 hNC hBW hB12 hBC hU1 hU2 hU3 hd12 hd13 hd23
          hU2lin hU3lin hU1small A2 hA2card hmeet hdeg hA2
      refine ⟨F, hFne, le_trans hFdeg (le_max_right d1 d2), ?_⟩
      have hmin : min c1 c2 * (W.card : ℝ) ≤ c2 * (W.card : ℝ) :=
        mul_le_mul_of_nonneg_right (min_le_right c1 c2) (Nat.cast_nonneg W.card)
      exact le_trans hmin hFcard
  · refine ⟨1, 1, zero_lt_one, 1, ?_⟩
    intro W B U1 U2 U3 hW _hNC hBW hBC hU1 hU2 hU3 hd12 hd13 hd23 A2 hA2card hmeet _hdeg hA2
    exfalso
    have hB12 : 12 ≤ B.card := anchor_card_ge_12 hρ hW hA2card (fun L hL => by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂, a₃, b₃, c₃, d₃,
        hsub, hcard, _⟩ := hA2 L hL
      exact ⟨_, hsub, hcard⟩)
    have hC1 : 1 ≤ C := by
      by_contra hC0
      have hCz : C = 0 := by omega
      rw [hCz] at hBC
      simp only [Nat.cast_zero, zero_mul] at hBC
      have hBpos : (12 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hB12
      nlinarith
    have hspan : ∀ L ∈ A2, ∃ p₁ p₂ : ℝ², L = line[ℝ, p₁, p₂] := fun L hL => by
      obtain ⟨_, p₁, _, p₂, _, _, _, _, _, _, hLeq, _⟩ := hA2 L hL
      exact ⟨p₁, p₂, hLeq⟩
    have hp12 : A2.card ≤ U1.card * U2.card :=
      line_card_le_prod hd12 (fun L hL => ⟨(hmeet L hL).1, (hmeet L hL).2.1⟩) hspan
    have hp13 : A2.card ≤ U1.card * U3.card :=
      line_card_le_prod hd13 (fun L hL => ⟨(hmeet L hL).1, (hmeet L hL).2.2⟩) hspan
    have hp23 : A2.card ≤ U2.card * U3.card :=
      line_card_le_prod hd23 (fun L hL => ⟨(hmeet L hL).2.1, (hmeet L hL).2.2⟩) hspan
    have h9 : 9 * A2.card ≤ (W \ B).card ^ 2 :=
      nine_card_le_sdiff_sq hU1 hU2 hU3 hd12 hd13 hd23 hp12 hp13 hp23
    have hsdiff : (W \ B).card < W.card := by
      rw [Finset.card_sdiff_of_subset hBW]
      omega
    have hlt_nat : 9 * A2.card < W.card ^ 2 := by
      have hsq : (W \ B).card ^ 2 < W.card ^ 2 := Nat.pow_lt_pow_left hsdiff (by decide)
      omega
    have hlt_real : 9 * (A2.card : ℝ) < (W.card : ℝ) ^ 2 := by exact_mod_cast hlt_nat
    have hρlt : ρ < 1 / 9 := by
      have hWpos : (0 : ℝ) < (W.card : ℝ) ^ 2 := by
        have : (0 : ℝ) < (W.card : ℝ) := by exact_mod_cast (show 0 < W.card by omega)
        positivity
      nlinarith
    exact hvalid ⟨hC1, hρlt⟩

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R2_H3_R1
