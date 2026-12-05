import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2

/-!
# Tripartite AM-GM cubic density ceiling, linear part sizes, and first-part balance split

We reduce `Erdos101.erdos_101.R1.H1.R1.H1.R1.H2.R2.H1` by proving unconditionally that:
1. For pairwise disjoint `W1, W2, W3` and `C : Finset (W1 × W2 × W3)`,
   `C.card ≤ W1.card * W2.card * W3.card` and 3-variable AM-GM gives
   `27 * C.card ≤ (W1 ∪ W2 ∪ W3).card ^ 3`.
2. Consequently every `δ > 1 / 27` is closed vacuously (with `N = 1`).
3. For every `0 < δ ≤ 1 / 27` and `1 ≤ (W1 ∪ W2 ∪ W3).card`, all three parts have linear size:
   `δ * (W1 ∪ W2 ∪ W3).card ≤ W1.card`, `W2.card`, `W3.card`.
4. We then split `0 < δ ≤ 1 / 27` cleanly at `(W1 ∪ W2 ∪ W3).card ≤ 3 * W1.card` (`H1`) vs
   `3 * W1.card < (W1 ∪ W2 ∪ W3).card` (`H2`).
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H1_R1

open EuclideanGeometry MvPolynomial Finset
open scoped Classical

/-- Three-variable AM-GM on `ℕ`: `27 * a * b * c ≤ (a + b + c) ^ 3`. -/
lemma amgm_three (a b c : ℕ) : 27 * a * b * c ≤ (a + b + c) ^ 3 := by
  zify
  have hid : 2 * (((a : ℤ) + b + c) ^ 3 - 27 * a * b * c) =
      ((a : ℤ) + b + c) * (((a : ℤ) - b) ^ 2 + ((b : ℤ) - c) ^ 2 + ((c : ℤ) - a) ^ 2) +
      6 * ((a : ℤ) * ((b : ℤ) - c) ^ 2 + (b : ℤ) * ((c : ℤ) - a) ^ 2 +
        (c : ℤ) * ((a : ℤ) - b) ^ 2) := by ring
  have hnn : (0 : ℤ) ≤
      ((a : ℤ) + b + c) * (((a : ℤ) - b) ^ 2 + ((b : ℤ) - c) ^ 2 + ((c : ℤ) - a) ^ 2) +
      6 * ((a : ℤ) * ((b : ℤ) - c) ^ 2 + (b : ℤ) * ((c : ℤ) - a) ^ 2 +
        (c : ℤ) * ((a : ℤ) - b) ^ 2) := by positivity
  linarith

/-- Tripartite cardinality ceiling `27 * C.card ≤ (W1 ∪ W2 ∪ W3).card ^ 3`. -/
lemma tripartite_cubic_cap {W1 W2 W3 : Finset ℝ²}
    (d12 : Disjoint W1 W2) (d13 : Disjoint W1 W3) (d23 : Disjoint W2 W3)
    (C : Finset (W1 × W2 × W3)) :
    27 * C.card ≤ (W1 ∪ W2 ∪ W3).card ^ 3 := by
  have hC : C.card ≤ W1.card * W2.card * W3.card := by
    calc
      C.card ≤ (Finset.univ : Finset (W1 × W2 × W3)).card := Finset.card_le_univ C
      _ = W1.card * (W2.card * W3.card) := by
        simp [Fintype.card_prod, Fintype.card_coe]
      _ = W1.card * W2.card * W3.card := by ring
  have hu : (W1 ∪ W2 ∪ W3).card = W1.card + W2.card + W3.card := by
    have d123 : Disjoint (W1 ∪ W2) W3 := by simp [d13, d23]
    rw [Finset.card_union_of_disjoint d123, Finset.card_union_of_disjoint d12]
  rw [hu]
  have hmul : 27 * C.card ≤ 27 * W1.card * W2.card * W3.card := by
    calc
      27 * C.card ≤ 27 * (W1.card * W2.card * W3.card) := Nat.mul_le_mul_left 27 hC
      _ = 27 * W1.card * W2.card * W3.card := by ring
  exact hmul.trans (amgm_three W1.card W2.card W3.card)

/-- Branch 1: `0 < δ ≤ 1 / 27`, linear part sizes, and heavy first part
`(W1 ∪ W2 ∪ W3).card ≤ 3 * W1.card`. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 27 → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ W1 W2 W3 : Finset ℝ²,
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      N ≤ (W1 ∪ W2 ∪ W3).card →
      δ * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤ W1.card →
      δ * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤ W2.card →
      δ * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤ W3.card →
      (W1 ∪ W2 ∪ W3).card ≤ 3 * W1.card →
      NonCollinearFor 5 ((W1 ∪ W2 ∪ W3 : Finset ℝ²) : Set ℝ²) →
      ∀ C : Finset (W1 × W2 × W3),
        δ * ((W1 ∪ W2 ∪ W3).card : ℝ)^3 ≤ C.card →
        (∀ e ∈ C, (e.2.2 : ℝ²) ∉ line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)] ∧
          ∃ x : W1, ∃ y : W2, ∃ z : W3,
            (x : ℝ²) ∈ line[ℝ,(e.2.1 : ℝ²),(e.2.2 : ℝ²)] ∧
            (y : ℝ²) ∈ line[ℝ,(e.1 : ℝ²),(e.2.2 : ℝ²)] ∧
            (z : ℝ²) ∈ line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)] ∧
            (z : ℝ²) ∈ line[ℝ,(x : ℝ²),(y : ℝ²)]) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤
            ((W1 ∪ W2 ∪ W3).filter (fun p => eval (fun i => p i) F = 0)).card

/-- Branch 2: `0 < δ ≤ 1 / 27`, linear part sizes, and light first part
`3 * W1.card < (W1 ∪ W2 ∪ W3).card`. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 27 → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ W1 W2 W3 : Finset ℝ²,
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      N ≤ (W1 ∪ W2 ∪ W3).card →
      δ * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤ W1.card →
      δ * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤ W2.card →
      δ * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤ W3.card →
      3 * W1.card < (W1 ∪ W2 ∪ W3).card →
      NonCollinearFor 5 ((W1 ∪ W2 ∪ W3 : Finset ℝ²) : Set ℝ²) →
      ∀ C : Finset (W1 × W2 × W3),
        δ * ((W1 ∪ W2 ∪ W3).card : ℝ)^3 ≤ C.card →
        (∀ e ∈ C, (e.2.2 : ℝ²) ∉ line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)] ∧
          ∃ x : W1, ∃ y : W2, ∃ z : W3,
            (x : ℝ²) ∈ line[ℝ,(e.2.1 : ℝ²),(e.2.2 : ℝ²)] ∧
            (y : ℝ²) ∈ line[ℝ,(e.1 : ℝ²),(e.2.2 : ℝ²)] ∧
            (z : ℝ²) ∈ line[ℝ,(e.1 : ℝ²),(e.2.1 : ℝ²)] ∧
            (z : ℝ²) ∈ line[ℝ,(x : ℝ²),(y : ℝ²)]) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤
            ((W1 ∪ W2 ∪ W3).filter (fun p => eval (fun i => p i) F = 0)).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2.H1 := by
  intro h1 h2 δ hδ
  by_cases hδ_le : δ ≤ 1 / 27
  · obtain ⟨d1, c1, hc1, N1, hN1⟩ := h1 δ hδ hδ_le
    obtain ⟨d2, c2, hc2, N2, hN2⟩ := h2 δ hδ hδ_le
    refine ⟨max d1 d2, min c1 c2, lt_min hc1 hc2, max 1 (max N1 N2), ?_⟩
    intro W1 W2 W3 d12 d13 d23 hN hNC C hCcard hCmen
    set n := (W1 ∪ W2 ∪ W3).card
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
    have hC_prod : C.card ≤ W1.card * W2.card * W3.card := by
      calc
        C.card ≤ (Finset.univ : Finset (W1 × W2 × W3)).card := Finset.card_le_univ C
        _ = W1.card * (W2.card * W3.card) := by simp [Fintype.card_prod, Fintype.card_coe]
        _ = W1.card * W2.card * W3.card := by ring
    have hW1_le : W1.card ≤ n := Finset.card_le_card (Finset.subset_union_left.trans Finset.subset_union_left)
    have hW2_le : W2.card ≤ n := Finset.card_le_card (Finset.subset_union_right.trans Finset.subset_union_left)
    have hW3_le : W3.card ≤ n := Finset.card_le_card Finset.subset_union_right
    have hW1_ge : δ * (n : ℝ) ≤ (W1.card : ℝ) := by
      have h1' : C.card ≤ W1.card * n * n :=
        hC_prod.trans (Nat.mul_le_mul (Nat.mul_le_mul_left W1.card hW2_le) hW3_le)
      have h1R : (C.card : ℝ) ≤ (W1.card : ℝ) * (n : ℝ) ^ 2 := by
        have h' : (C.card : ℝ) ≤ (W1.card : ℝ) * (n : ℝ) * (n : ℝ) := by exact_mod_cast h1'
        nlinarith
      nlinarith
    have hW2_ge : δ * (n : ℝ) ≤ (W2.card : ℝ) := by
      have h2' : C.card ≤ n * W2.card * n :=
        hC_prod.trans (Nat.mul_le_mul (Nat.mul_le_mul_right W2.card hW1_le) hW3_le)
      have h2R : (C.card : ℝ) ≤ (W2.card : ℝ) * (n : ℝ) ^ 2 := by
        have h' : (C.card : ℝ) ≤ (n : ℝ) * (W2.card : ℝ) * (n : ℝ) := by exact_mod_cast h2'
        nlinarith
      nlinarith
    have hW3_ge : δ * (n : ℝ) ≤ (W3.card : ℝ) := by
      have h3' : C.card ≤ n * n * W3.card :=
        hC_prod.trans (Nat.mul_le_mul_right W3.card (Nat.mul_le_mul hW1_le hW2_le))
      have h3R : (C.card : ℝ) ≤ (W3.card : ℝ) * (n : ℝ) ^ 2 := by
        have h' : (C.card : ℝ) ≤ (n : ℝ) * (n : ℝ) * (W3.card : ℝ) := by exact_mod_cast h3'
        nlinarith
      nlinarith
    by_cases hheavy : n ≤ 3 * W1.card
    · obtain ⟨F, hFne, hFdeg, hFcap⟩ :=
        hN1 W1 W2 W3 d12 d13 d23 ((le_max_left N1 N2).trans ((le_max_right 1 _).trans hN))
          hW1_ge hW2_ge hW3_ge hheavy hNC C hCcard hCmen
      refine ⟨F, hFne, hFdeg.trans (le_max_left d1 d2), ?_⟩
      exact (mul_le_mul_of_nonneg_right (min_le_left c1 c2) (Nat.cast_nonneg _)).trans hFcap
    · have hlight : 3 * W1.card < n := by omega
      obtain ⟨F, hFne, hFdeg, hFcap⟩ :=
        hN2 W1 W2 W3 d12 d13 d23 ((le_max_right N1 N2).trans ((le_max_right 1 _).trans hN))
          hW1_ge hW2_ge hW3_ge hlight hNC C hCcard hCmen
      refine ⟨F, hFne, hFdeg.trans (le_max_right d1 d2), ?_⟩
      exact (mul_le_mul_of_nonneg_right (min_le_right c1 c2) (Nat.cast_nonneg _)).trans hFcap
  · refine ⟨1, 1, by norm_num, 1, ?_⟩
    intro W1 W2 W3 d12 d13 d23 hN _ C hCcard _
    have hcapN : 27 * C.card ≤ (W1 ∪ W2 ∪ W3).card ^ 3 := tripartite_cubic_cap d12 d13 d23 C
    have hcapR : (27 : ℝ) * (C.card : ℝ) ≤ ((W1 ∪ W2 ∪ W3).card : ℝ) ^ 3 := by exact_mod_cast hcapN
    have hn_pos : (0 : ℝ) < ((W1 ∪ W2 ∪ W3).card : ℝ) := by
      exact_mod_cast (show 0 < (W1 ∪ W2 ∪ W3).card by omega)
    have hn3_pos : (0 : ℝ) < ((W1 ∪ W2 ∪ W3).card : ℝ) ^ 3 := pow_pos hn_pos 3
    have hδ_gt : (1 : ℝ) / 27 < δ := lt_of_not_ge hδ_le
    nlinarith

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H1_R1
