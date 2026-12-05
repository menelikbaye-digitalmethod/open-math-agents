import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R3

-- Reduction Erdos101.erdos_101.R3.H2.R1.H2.R1.H2.R3.H3.R2 of step Erdos101.erdos_101.R3.H2.R1.H2.R1.H2.R3.H3

/-!
# Non-Vertical Four-Class High-Degree Core Extraction (`R2`)

We reduce `OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R3.H3` by extracting a non-vertical,
uniformly high-degree core across all four color classes `U 0`, `U 1`, `U 2`, `U 3`:

1. `H1` (Non-vertical four-class core extraction): for `|V|` sufficiently large relative to `ε`,
   any four-partite family `G` of at least `ε |V|^2` four-point lines in `V` contains at most
   `|V| / 4` vertical lines, and iteratively peeling vertices in `U 0 ∪ U 1 ∪ U 2 ∪ U 3` of
   degree below `(ε / 4) |V|` removes at most `(ε / 4) |V|^2` lines, leaving subsets
   `U' i ⊆ U i` and a non-vertical subfamily `G' ⊆ G` of size at least `(ε / 4) |V|^2` where
   each class `U' i` has size at least `(ε / 4) |V|` and every point `p ∈ U' i` has pencil
   degree at least `(ε / 4) |V|` in `G'`.
2. `H2` (Regularized non-vertical four-class incidence bound): the remaining open core equipped
   with linear class-size lower bounds, non-verticality of every line in `G`, and uniform
   linear pencil-degree lower bounds on every point of `U 0`, `U 1`, `U 2`, `U 3`.
-/

namespace OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R3_H3_R2

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Non-vertical four-class high-degree core extraction from a dense four-partite family of
four-point lines in `V`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
    ∀ (V : Finset ℝ²) (U : Fin 4 → Finset ℝ²),
      N ≤ V.card →
      (∀ i, U i ⊆ V) →
      (∀ i j, i ≠ j → Disjoint (U i) (U j)) →
      ∀ G : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ G, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧ ∀ i, ∃ p ∈ U i, p ∈ L) →
      ε * (V.card : ℝ) ^ 2 ≤ (G.card : ℝ) →
      ∃ (U' : Fin 4 → Finset ℝ²) (G' : Finset (AffineSubspace ℝ ℝ²)),
        (∀ i, U' i ⊆ U i) ∧ G' ⊆ G ∧
        (ε / 4) * (V.card : ℝ) ^ 2 ≤ (G'.card : ℝ) ∧
        (∀ i, (ε / 4) * (V.card : ℝ) ≤ ((U' i).card : ℝ)) ∧
        (∀ L ∈ G', ∀ i, ∃ p ∈ U' i, p ∈ L) ∧
        (∀ L ∈ G', ∀ p ∈ V, ∀ q ∈ V, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0) ∧
        (∀ i, ∀ p ∈ U' i, (ε / 4) * (V.card : ℝ) ≤ (G'.filter (fun L => p ∈ L)).card)

/-- Open four-class incidence bound restricted to non-vertical families with linear class sizes
and uniform linear pencil-degree lower bounds on every point of all four classes. -/
def H2 : Prop :=
  (∀ (T B : Finset ℝ²) (L4 : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ L4, L ∈ linesWithPointsFor 4 (T : Set ℝ²)) →
    (L4.filter (fun L => ∃ b ∈ B, b ∈ L)).card ≤ B.card * T.card) →
  (∀ (d : ℕ) (F : MvPolynomial (Fin 2) ℝ), F.totalDegree ≤ d →
    ∀ (p₀ v : ℝ²) (t₀ : ℝ), MvPolynomial.eval (fun i => p₀ i + t₀ * v i) F ≠ 0 →
    ∀ R : Finset ℝ, (R.filter (fun t : ℝ => MvPolynomial.eval (fun i => p₀ i + t * v i) F = 0)).card ≤ d) →
  ∀ K : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
    ∀ V B : Finset ℝ², N ≤ V.card → Disjoint V B →
    NonCollinearFor 5 ((V ∪ B : Finset ℝ²) : Set ℝ²) → B.card ^ 2 ≤ K * V.card →
    ∀ (χ : ℝ² → Fin 4 × Fin 4) (U : Fin 4 → Finset ℝ²),
    (∀ i, U i ⊆ V) → (∀ i j, i ≠ j → Disjoint (U i) (U j)) →
    (∀ i, ε * (V.card : ℝ) ≤ ((U i).card : ℝ)) →
    (∀ i, ∀ p ∈ U i, ∃ w : Fin 4 → ℝ²,
      (∀ j, w j ∈ B ∧ χ (w j) = (i, j)) ∧
      line[ℝ, w 0, w 1] ≠ line[ℝ, w 2, w 3] ∧ p ∈ line[ℝ, w 0, w 1] ∧ p ∈ line[ℝ, w 2, w 3]) →
    ∀ G : Finset (AffineSubspace ℝ ℝ²),
    (∀ L ∈ G, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧ ∀ i, ∃ p ∈ U i, p ∈ L) →
    (∀ L ∈ G, ∀ p ∈ V, ∀ q ∈ V, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0) →
    (∀ i, ∀ p ∈ U i, ε * (V.card : ℝ) ≤ (G.filter (fun L => p ∈ L)).card) →
    (G.card : ℝ) < ε * (V.card : ℝ) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R3.H3 := by
  intro hcore hopen hL4 hpoly K ε hε
  obtain ⟨N1, hN1⟩ := hcore ε hε
  obtain ⟨N2, hN2⟩ := hopen hL4 hpoly K (ε / 4) (by linarith)
  refine ⟨max N1 N2, ?_⟩
  intro V B hVN hVB hnc hBK χ U hUV hUdisj hUwit G hG
  by_contra hGge
  push_neg at hGge
  obtain ⟨U', G', hU'sub, hG'sub, hG'card, hU'card, hG'hit, hnonv, hdeg⟩ :=
    hN1 V U (le_trans (le_max_left N1 N2) hVN) hUV hUdisj G hG hGge
  have hG'lt := hN2 V B (le_trans (le_max_right N1 N2) hVN) hVB hnc hBK χ U'
    (fun i => (hU'sub i).trans (hUV i))
    (fun i j hij => (hUdisj i j hij).mono (hU'sub i) (hU'sub j))
    hU'card
    (fun i p hp => hUwit i p (hU'sub i hp))
    G'
    (fun L hL => ⟨(hG L (hG'sub hL)).1, hG'hit L hL⟩)
    hnonv
    hdeg
  linarith

end OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R1_H2_R3_H3_R2
