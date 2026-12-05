import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R3

/-!
# Steiner ceiling closure, sparse-support elimination, and quartic vs degree ≥ 5 split

We reduce `Erdos101.erdos_101.R1.H2.R3.H2.R3.H4` by proving unconditionally that:
1. From the Steiner packing bound `12 * A.card ≤ S.card * S.card - S.card` and `S.card ≤ n`,
   we have `(A.card : ℝ) ≤ (1 / 12) * (S.card : ℝ) ^ 2 ≤ (1 / 12) * (n : ℝ) ^ 2`.
   - Every `ε ≥ 1 / 12` is closed unconditionally (with `N = 0`).
   - Every sparse point set with `(S.card : ℝ) ^ 2 ≤ 12 * ε * (n : ℝ) ^ 2` is closed
     unconditionally for any `0 < ε < 1 / 12`.
2. For the surviving range `0 < ε < 1 / 12` and dense support
   `12 * ε * (n : ℝ) ^ 2 < (S.card : ℝ) ^ 2`, we split cleanly by the degree of `F`:
   - `H1`: quartic curves (`F.totalDegree = 4`).
   - `H2`: curves of degree at least 5 (`5 ≤ F.totalDegree`).
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R3_H4_R2

open EuclideanGeometry MvPolynomial Finset
open scoped BigOperators Classical

/-- Branch 1: `0 < ε < 1 / 12`, dense support `12 * ε * n^2 < |S|^2`, and quartic curve
`F.totalDegree = 4`. -/
def H1 : Prop :=
  (∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℝ), F.totalDegree ≤ d →
    ∀ (p₀ v : ℝ²) (t₀ : ℝ),
      MvPolynomial.eval (fun i => p₀ i + t₀ * v i) F ≠ 0 →
      ∀ R : Finset ℝ,
        (R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0)).card ≤ d) →
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ε < 1 / 12 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset ℝ², S.card ≤ n → 12 * ε * (n : ℝ) ^ 2 < (S.card : ℝ) ^ 2 →
      NonCollinearFor 5 (S : Set ℝ²) →
      ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree = 4 → F.totalDegree ≤ d →
        (∀ p ∈ S, eval (fun i => p i) F = 0) →
        (∀ p ∈ S, ¬ ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧
          ∀ q : ℝ², q ∈ line[ℝ, x, y] → eval (fun i => q i) F = 0) →
        ∀ A : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            ∃ q : ℝ², q ∈ L ∧ eval (fun i => q i) F ≠ 0) →
          12 * A.card ≤ S.card * S.card - S.card →
          ∑ p ∈ S, (A.filter (fun L => p ∈ L)).card = 4 * A.card →
          (∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1) →
          (A.card : ℝ) ≤ ε * (n : ℝ) ^ 2

/-- Branch 2: `0 < ε < 1 / 12`, dense support `12 * ε * n^2 < |S|^2`, and higher-degree curve
`5 ≤ F.totalDegree`. -/
def H2 : Prop :=
  (∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℝ), F.totalDegree ≤ d →
    ∀ (p₀ v : ℝ²) (t₀ : ℝ),
      MvPolynomial.eval (fun i => p₀ i + t₀ * v i) F ≠ 0 →
      ∀ R : Finset ℝ,
        (R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0)).card ≤ d) →
  ∀ d : ℕ, ∀ ε : ℝ, 0 < ε → ε < 1 / 12 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Finset ℝ², S.card ≤ n → 12 * ε * (n : ℝ) ^ 2 < (S.card : ℝ) ^ 2 →
      NonCollinearFor 5 (S : Set ℝ²) →
      ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → 5 ≤ F.totalDegree → F.totalDegree ≤ d →
        (∀ p ∈ S, eval (fun i => p i) F = 0) →
        (∀ p ∈ S, ¬ ∃ x y : ℝ², x ≠ y ∧ p ∈ line[ℝ, x, y] ∧
          ∀ q : ℝ², q ∈ line[ℝ, x, y] → eval (fun i => q i) F = 0) →
        ∀ A : Finset (AffineSubspace ℝ ℝ²),
          (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            ∃ q : ℝ², q ∈ L ∧ eval (fun i => q i) F ≠ 0) →
          12 * A.card ≤ S.card * S.card - S.card →
          ∑ p ∈ S, (A.filter (fun L => p ∈ L)).card = 4 * A.card →
          (∀ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1) →
          (A.card : ℝ) ≤ ε * (n : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R3.H4 := by
  intro h1 h2 hbez d ε hε
  by_cases hε_lt : ε < 1 / 12
  · obtain ⟨N1, hN1⟩ := h1 hbez d ε hε hε_lt
    obtain ⟨N2, hN2⟩ := h2 hbez d ε hε hε_lt
    refine ⟨max N1 N2, ?_⟩
    intro n hn S hSn hNC F hF h4deg hd hvan hnoline A hAwit hst hinc hcap
    by_cases hdense : 12 * ε * (n : ℝ) ^ 2 < (S.card : ℝ) ^ 2
    · by_cases hdeg4 : F.totalDegree = 4
      · exact hN1 n ((le_max_left N1 N2).trans hn) S hSn hdense hNC F hF hdeg4 hd
          hvan hnoline A hAwit hst hinc hcap
      · have hdeg5 : 5 ≤ F.totalDegree := by omega
        exact hN2 n ((le_max_right N1 N2).trans hn) S hSn hdense hNC F hF hdeg5 hd
          hvan hnoline A hAwit hst hinc hcap
    · have hsparse : (S.card : ℝ) ^ 2 ≤ 12 * ε * (n : ℝ) ^ 2 := not_lt.mp hdense
      have h12N : 12 * A.card ≤ S.card * S.card := hst.trans (Nat.sub_le _ _)
      have h12R : (12 : ℝ) * (A.card : ℝ) ≤ (S.card : ℝ) ^ 2 := by
        have h' : (12 : ℝ) * (A.card : ℝ) ≤ (S.card : ℝ) * (S.card : ℝ) := by exact_mod_cast h12N
        nlinarith
      nlinarith
  · refine ⟨0, ?_⟩
    intro n _ S hSn _ F _ _ _ _ _ A _ hst _ _
    have hε_ge : (1 : ℝ) / 12 ≤ ε := not_lt.mp hε_lt
    have h12N : 12 * A.card ≤ S.card * S.card := hst.trans (Nat.sub_le _ _)
    have hS2 : S.card * S.card ≤ n * n := Nat.mul_le_mul hSn hSn
    have h12R : (12 : ℝ) * (A.card : ℝ) ≤ (n : ℝ) ^ 2 := by
      have h' : (12 : ℝ) * (A.card : ℝ) ≤ (n : ℝ) * (n : ℝ) := by exact_mod_cast h12N.trans hS2
      nlinarith
    have hn2 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
    nlinarith

end OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R3_H4_R2
