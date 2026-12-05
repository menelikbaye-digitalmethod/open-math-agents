import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1

-- Reduction Erdos101.erdos_101.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2.R1 of step Erdos101.erdos_101.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2.R1.H2
-- Credit: @survexman

/-!
# Reduction to the Elekes–Szabó bound for collinear triples on three curves

`H1` is the Elekes–Szabó theorem in the form of Raz–Sharir–de Zeeuw (Polynomials vanishing on
Cartesian products: the Elekes–Szabó theorem revisited, Duke Math. J. 2016, arXiv:1504.05012,
Theorem 6.1): for three pairwise distinct irreducible plane curves of degree between `2` and `d`
(so their union has degree at least `6` and is not a cubic), point sets `X`, `Y`, `Z` on them of
size at most `n` span `O_d(n^(11/6))` proper collinear triples; written as `T ^ 6 ≤ C * n ^ 11`.

`H2` is the counting fact that a family of lines, each spanned by a proper collinear triple of
`X × Y × Z`, has at most as many members as there are such triples.

`main` combines them: `B.card ^ 6 ≤ C * n ^ 11 < (η * n ^ 2) ^ 6` once `n > C / η ^ 6`.  The set
`S`, the `NonCollinearFor` and rich-line premises and the leading counting premise are not used.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Elekes–Szabó / Raz–Sharir–de Zeeuw: proper collinear triples on three distinct irreducible
curves of degree in `[2, d]` number `O_d(n^(11/6))`. -/
def H1 : Prop :=
  ∀ d : ℕ, ∃ C : ℕ, ∀ F G H : MvPolynomial (Fin 2) ℝ,
    Irreducible F → Irreducible G → Irreducible H →
    ¬ Associated F G → ¬ Associated F H → ¬ Associated G H →
    2 ≤ F.totalDegree → 2 ≤ G.totalDegree → 2 ≤ H.totalDegree →
    F.totalDegree ≤ d → G.totalDegree ≤ d → H.totalDegree ≤ d →
    ∀ (X Y Z : Finset ℝ²) (n : ℕ), X.card ≤ n → Y.card ≤ n → Z.card ≤ n →
      (∀ p ∈ X, eval (fun i => p i) F = 0) →
      (∀ p ∈ Y, eval (fun i => p i) G = 0) →
      (∀ p ∈ Z, eval (fun i => p i) H = 0) →
      ((X ×ˢ Y ×ˢ Z).filter (fun t : ℝ² × ℝ² × ℝ² =>
        t.1 ≠ t.2.1 ∧ t.2.2 ≠ t.1 ∧ t.2.2 ≠ t.2.1 ∧ t.2.2 ∈ line[ℝ, t.1, t.2.1])).card ^ 6
        ≤ C * n ^ 11

/-- Lines spanned by proper collinear triples of `X × Y × Z` are at most as many as the triples. -/
def H2 : Prop :=
  ∀ (X Y Z : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ B, ∃ x ∈ X, ∃ y ∈ Y, ∃ z ∈ Z,
        x ≠ y ∧ z ≠ x ∧ z ≠ y ∧ line[ℝ, x, y] = L ∧ z ∈ L) →
    B.card ≤ ((X ×ˢ Y ×ˢ Z).filter (fun t : ℝ² × ℝ² × ℝ² =>
        t.1 ≠ t.2.1 ∧ t.2.2 ≠ t.1 ∧ t.2.2 ≠ t.2.1 ∧ t.2.2 ∈ line[ℝ, t.1, t.2.1])).card

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 _ d η hη
  obtain ⟨C, hC⟩ := h1 d
  obtain ⟨N, hN⟩ := exists_nat_gt ((C : ℝ) / η ^ 6)
  refine ⟨N, fun n hn S X Y Z hS _ _ hX hY hZ _ _ _ F G H hF hG hH hFG hFH hGH h2F h2G h2H
    hdF hdG hdH hXF hYG hZH B hB _ _ _ => ?_⟩
  have hXn : X.card ≤ n := (Finset.card_le_card hX).trans hS
  have hYn : Y.card ≤ n := (Finset.card_le_card hY).trans hS
  have hZn : Z.card ≤ n := (Finset.card_le_card hZ).trans hS
  have hT := hC F G H hF hG hH hFG hFH hGH h2F h2G h2H hdF hdG hdH X Y Z n hXn hYn hZn
    hXF hYG hZH
  have hBT := h2 X Y Z B (fun L hL => (hB L hL).1)
  have h6 : (B.card : ℝ) ^ 6 ≤ (C : ℝ) * (n : ℝ) ^ 11 := by
    exact_mod_cast (Nat.pow_le_pow_left hBT 6).trans hT
  by_contra hlt
  push_neg at hlt
  have hη6 : (0 : ℝ) < η ^ 6 := by positivity
  have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn' : (C : ℝ) / η ^ 6 < (n : ℝ) := lt_of_lt_of_le hN hNn
  have hC0 : (0 : ℝ) ≤ (C : ℝ) / η ^ 6 := by positivity
  have hnpos : (0 : ℝ) < (n : ℝ) := lt_of_le_of_lt hC0 hn'
  have hCn : (C : ℝ) < (n : ℝ) * η ^ 6 := by
    rwa [div_lt_iff₀ hη6] at hn'
  have hpow : (η * (n : ℝ) ^ 2) ^ 6 < (B.card : ℝ) ^ 6 :=
    pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
  have h11 : (0 : ℝ) < (n : ℝ) ^ 11 := by positivity
  have hmul : (C : ℝ) * (n : ℝ) ^ 11 < ((n : ℝ) * η ^ 6) * (n : ℝ) ^ 11 :=
    mul_lt_mul_of_pos_right hCn h11
  have hring : (η * (n : ℝ) ^ 2) ^ 6 = ((n : ℝ) * η ^ 6) * (n : ℝ) ^ 11 := by ring
  linarith

end OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1
