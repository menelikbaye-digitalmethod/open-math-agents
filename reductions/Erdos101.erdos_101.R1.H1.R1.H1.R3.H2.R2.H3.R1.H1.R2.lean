import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R2_H3_R1

-- Reduction Erdos101.erdos_101.R1.H1.R1.H1.R3.H2.R2.H3.R1.H1.R2
-- Extracts dense K22 collinearity grids and a linear common-line fiber from two pivots in U1:
-- (1) H1 is a self-contained Kovari-Sos-Turan double-counting theorem on bipartite line incidences
--     between U1 and U2 (using 3 |U1| <= |W| to gain the factor 9 in the second Cauchy-Schwarz step),
--     producing at least rho^4 |W|^4 ordered four-line grids in U1 x U1 x U2 x U2.
-- (2) From those grids, main proves by fiber-square averaging that there exist distinct pivots
--     x1, x2 in U1 whose common A2-neighborhood Y in U2 has linear size >= 3 rho^2 |W|.
-- (3) H2 isolates the remaining bounded-degree curve capture conjecture given both the dense
--     K22 grid family Q and the linear-size two-pivot common-line fiber (x1, x2, Y).

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R2_H3_R1_H1_R2

open EuclideanGeometry MvPolynomial
open scoped Classical

private lemma exists_rich_pivot_pair {W U1 U2 : Finset ℝ²} {ρ : ℝ}
    (hW : 1 ≤ W.card) (hρ : 0 < ρ) (hU1small : 3 * U1.card ≤ W.card)
    {A2 : Finset (AffineSubspace ℝ ℝ²)} {Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²)}
    (hQcard : ρ ^ 4 * (W.card : ℝ) ^ 4 ≤ (Q.card : ℝ))
    (hQ : ∀ q ∈ Q, q.1 ∈ U1 ∧ q.2.1 ∈ U1 ∧ q.1 ≠ q.2.1 ∧
      q.2.2.1 ∈ U2 ∧ q.2.2.2 ∈ U2 ∧ q.2.2.1 ≠ q.2.2.2 ∧
      line[ℝ, q.1, q.2.2.1] ∈ A2 ∧ line[ℝ, q.1, q.2.2.2] ∈ A2 ∧
      line[ℝ, q.2.1, q.2.2.1] ∈ A2 ∧ line[ℝ, q.2.1, q.2.2.2] ∈ A2) :
    ∃ x₁ ∈ U1, ∃ x₂ ∈ U1, x₁ ≠ x₂ ∧ ∃ Y : Finset ℝ², Y ⊆ U2 ∧
      3 * ρ ^ 2 * (W.card : ℝ) ≤ (Y.card : ℝ) ∧
      ∀ y ∈ Y, line[ℝ, x₁, y] ∈ A2 ∧ line[ℝ, x₂, y] ∈ A2 := by
  let P : Finset (ℝ² × ℝ²) := (U1 ×ˢ U1).filter (fun p => p.1 ≠ p.2)
  let Yof : ℝ² × ℝ² → Finset ℝ² := fun p =>
    U2.filter (fun y => line[ℝ, p.1, y] ∈ A2 ∧ line[ℝ, p.2, y] ∈ A2)
  have hQsub : Q ⊆ P.biUnion (fun p =>
      (Yof p ×ˢ Yof p).image (fun yy => (p.1, p.2, yy.1, yy.2))) := by
    intro q hq
    obtain ⟨hx1, hx2, hxne, hy1, hy2, _, h11, h12, h21, h22⟩ := hQ q hq
    refine Finset.mem_biUnion.mpr ⟨(q.1, q.2.1), ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx1, hx2⟩, hxne⟩
    · refine Finset.mem_image.mpr ⟨(q.2.2.1, q.2.2.2), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
      · exact Finset.mem_filter.mpr ⟨hy1, h11, h21⟩
      · exact Finset.mem_filter.mpr ⟨hy2, h12, h22⟩
  have hQle_sum : Q.card ≤ ∑ p ∈ P, (Yof p).card ^ 2 := by
    calc Q.card
        ≤ (P.biUnion (fun p =>
            (Yof p ×ˢ Yof p).image (fun yy => (p.1, p.2, yy.1, yy.2)))).card :=
          Finset.card_le_card hQsub
      _ ≤ ∑ p ∈ P, ((Yof p ×ˢ Yof p).image (fun yy => (p.1, p.2, yy.1, yy.2))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ p ∈ P, (Yof p ×ˢ Yof p).card :=
          Finset.sum_le_sum (fun p _ => Finset.card_image_le)
      _ = ∑ p ∈ P, (Yof p).card ^ 2 := by
          refine Finset.sum_congr rfl (fun p _ => ?_)
          rw [Finset.card_product, sq]
  have hWpos_nat : 0 < W.card := by omega
  have hWpos : (0 : ℝ) < (W.card : ℝ) := by exact_mod_cast hWpos_nat
  have hQpos_real : (0 : ℝ) < (Q.card : ℝ) := lt_of_lt_of_le (by positivity) hQcard
  have hQpos : 0 < Q.card := by exact_mod_cast hQpos_real
  have hPne : P.Nonempty := by
    by_contra hPemp
    rw [Finset.not_nonempty_iff_eq_empty] at hPemp
    rw [hPemp, Finset.sum_empty] at hQle_sum
    omega
  obtain ⟨p₀, hp₀P, hp₀max⟩ := Finset.exists_max_image P (fun p => (Yof p).card) hPne
  have hQle_mul : Q.card ≤ P.card * (Yof p₀).card ^ 2 := by
    calc Q.card ≤ ∑ p ∈ P, (Yof p).card ^ 2 := hQle_sum
      _ ≤ ∑ _p ∈ P, (Yof p₀).card ^ 2 :=
          Finset.sum_le_sum (fun p hp => Nat.pow_le_pow_left (hp₀max p hp) 2)
      _ = P.card * (Yof p₀).card ^ 2 := by simp
  have hPle : P.card ≤ U1.card ^ 2 := by
    calc P.card ≤ (U1 ×ˢ U1).card := Finset.card_filter_le _ _
      _ = U1.card ^ 2 := by rw [Finset.card_product, sq]
  have h9P : 9 * P.card ≤ W.card ^ 2 := by
    have hsq : (3 * U1.card) ^ 2 ≤ W.card ^ 2 := Nat.pow_le_pow_left hU1small 2
    nlinarith
  have h9Q_nat : 9 * Q.card ≤ W.card ^ 2 * (Yof p₀).card ^ 2 := by
    calc 9 * Q.card ≤ 9 * (P.card * (Yof p₀).card ^ 2) := Nat.mul_le_mul_left 9 hQle_mul
      _ = (9 * P.card) * (Yof p₀).card ^ 2 := by ring
      _ ≤ W.card ^ 2 * (Yof p₀).card ^ 2 := Nat.mul_le_mul_right _ h9P
  have h9Q_real : 9 * (Q.card : ℝ) ≤ (W.card : ℝ) ^ 2 * ((Yof p₀).card : ℝ) ^ 2 := by
    exact_mod_cast h9Q_nat
  have hsq_real :
      (W.card : ℝ) ^ 2 * (3 * ρ ^ 2 * (W.card : ℝ)) ^ 2 ≤
        (W.card : ℝ) ^ 2 * ((Yof p₀).card : ℝ) ^ 2 := by
    have h9lhs : (W.card : ℝ) ^ 2 * (3 * ρ ^ 2 * (W.card : ℝ)) ^ 2 =
        9 * (ρ ^ 4 * (W.card : ℝ) ^ 4) := by ring
    linarith
  have hWsq_pos : (0 : ℝ) < (W.card : ℝ) ^ 2 := by positivity
  have hsq_cancel : (3 * ρ ^ 2 * (W.card : ℝ)) ^ 2 ≤ ((Yof p₀).card : ℝ) ^ 2 :=
    le_of_mul_le_mul_left hsq_real hWsq_pos
  have hYlin : 3 * ρ ^ 2 * (W.card : ℝ) ≤ ((Yof p₀).card : ℝ) := by
    nlinarith [sq_nonneg (3 * ρ ^ 2 * (W.card : ℝ) - ((Yof p₀).card : ℝ)),
      Nat.cast_nonneg (α := ℝ) (Yof p₀).card, show (0 : ℝ) ≤ 3 * ρ ^ 2 * (W.card : ℝ) by positivity]
  obtain ⟨hp₀prod, hp₀ne⟩ := Finset.mem_filter.mp hp₀P
  obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hp₀prod
  refine ⟨p₀.1, hx1, p₀.2, hx2, hp₀ne, Yof p₀, Finset.filter_subset _ _, hYlin, ?_⟩
  intro y hy
  exact (Finset.mem_filter.mp hy).2

def H1 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, ∀ W U1 U2 : Finset ℝ², N ≤ W.card →
  U1 ⊆ W → U2 ⊆ W → Disjoint U1 U2 → 3 * U1.card ≤ W.card →
  ∀ A2 : Finset (AffineSubspace ℝ ℝ²), ρ * (W.card : ℝ) ^ 2 ≤ (A2.card : ℝ) →
  (∀ L ∈ A2, (U1.filter (fun p => p ∈ L)).Nonempty ∧ (U2.filter (fun p => p ∈ L)).Nonempty) →
  (∀ L ∈ A2, ∃ p₁ p₂ : ℝ², L = line[ℝ, p₁, p₂]) →
  ∃ Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²), ρ ^ 4 * (W.card : ℝ) ^ 4 ≤ (Q.card : ℝ) ∧
    ∀ q ∈ Q, q.1 ∈ U1 ∧ q.2.1 ∈ U1 ∧ q.1 ≠ q.2.1 ∧
      q.2.2.1 ∈ U2 ∧ q.2.2.2 ∈ U2 ∧ q.2.2.1 ≠ q.2.2.2 ∧
      line[ℝ, q.1, q.2.2.1] ∈ A2 ∧ line[ℝ, q.1, q.2.2.2] ∈ A2 ∧
      line[ℝ, q.2.1, q.2.2.1] ∈ A2 ∧ line[ℝ, q.2.1, q.2.2.2] ∈ A2

def H2 : Prop :=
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
  ∀ Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²), ρ ^ 4 * (W.card : ℝ) ^ 4 ≤ (Q.card : ℝ) →
  (∀ q ∈ Q, q.1 ∈ U1 ∧ q.2.1 ∈ U1 ∧ q.1 ≠ q.2.1 ∧ q.2.2.1 ∈ U2 ∧ q.2.2.2 ∈ U2 ∧ q.2.2.1 ≠ q.2.2.2 ∧
    line[ℝ, q.1, q.2.2.1] ∈ A2 ∧ line[ℝ, q.1, q.2.2.2] ∈ A2 ∧
    line[ℝ, q.2.1, q.2.2.1] ∈ A2 ∧ line[ℝ, q.2.1, q.2.2.2] ∈ A2) →
  ∀ x₁ ∈ U1, ∀ x₂ ∈ U1, x₁ ≠ x₂ → ∀ Y ⊆ U2, 3 * ρ ^ 2 * (W.card : ℝ) ≤ (Y.card : ℝ) →
  (∀ y ∈ Y, line[ℝ, x₁, y] ∈ A2 ∧ line[ℝ, x₂, y] ∈ A2) →
  ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
    c * (W.card : ℝ) ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R2_H3_R1.H1 := by
  intro h1 h2 C hC ρ hρ hρlt
  obtain ⟨N1, hK22⟩ := h1 ρ hρ
  obtain ⟨d, c, hc, N2, hcurve⟩ := h2 C hC ρ hρ hρlt
  refine ⟨d, c, hc, max 1 (max N1 N2), ?_⟩
  intro W B U1 U2 U3 hW hNC hBW hB12 hBC hU1 hU2 hU3 hd12 hd13 hd23
    hU1lin hU2lin hU3lin hU1small A2 hA2card hmeet hdeg hA2
  have hW1 : 1 ≤ W.card := le_trans (le_max_left 1 _) hW
  have hWN1 : N1 ≤ W.card := le_trans (le_trans (le_max_left N1 N2) (le_max_right 1 _)) hW
  have hWN2 : N2 ≤ W.card := le_trans (le_trans (le_max_right N1 N2) (le_max_right 1 _)) hW
  have hspan : ∀ L ∈ A2, ∃ p₁ p₂ : ℝ², L = line[ℝ, p₁, p₂] := fun L hL => by
    obtain ⟨_, p₁, _, p₂, _, _, _, _, _, _, hLeq, _⟩ := hA2 L hL
    exact ⟨p₁, p₂, hLeq⟩
  obtain ⟨Q, hQcard, hQ⟩ := hK22 W U1 U2 hWN1
    (hU1.trans Finset.sdiff_subset) (hU2.trans Finset.sdiff_subset) hd12 hU1small
    A2 hA2card (fun L hL => ⟨(hmeet L hL).1, (hmeet L hL).2.1⟩) hspan
  obtain ⟨x₁, hx₁, x₂, hx₂, hxne, Y, hYU2, hYlin, hY⟩ :=
    exists_rich_pivot_pair hW1 hρ hU1small hQcard hQ
  exact hcurve W B U1 U2 U3 hWN2 hNC hBW hB12 hBC hU1 hU2 hU3 hd12 hd13 hd23
    hU1lin hU2lin hU3lin hU1small A2 hA2card hmeet hdeg hA2 Q hQcard hQ x₁ hx₁ x₂ hx₂ hxne Y hYU2 hYlin hY

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R2_H3_R1_H1_R2
