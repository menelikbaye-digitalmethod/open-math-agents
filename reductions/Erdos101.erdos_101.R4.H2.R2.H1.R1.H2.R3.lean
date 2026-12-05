import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2_H1_R1

-- Reduction Erdos101.erdos_101.R4.H2.R2.H1.R1.H2.R3 of step Erdos101.erdos_101.R4.H2.R2.H1.R1.H2
-- Credit: @zazesty

/-!
# Off-Curve Disjointness and Nonlinear Irreducible Component Reduction (`R4.H2.R2.H1.R1.H2.R3`)

Unconditionally handles the case where at least half of the lines in `B` already have
`mark L ∈ V(F)` (by returning `G = F` directly), reducing `Erdos101.erdos_101.R4.H2.R2.H1.R1.H2`
to lines whose mark lies strictly off `V(F)` — and hence distinct from the curve point `p ∈ L ∩ V(F)`,
so `line[ℝ, p, mark L] = L`.

Further splits this off-curve capture into:
- `H1`: Linear-component elimination and nonlinear irreducible factor pigeonholing: from any
  nonzero curve `F` of degree at most `d` meeting a dense family `B` of four-point lines,
  discard lines meeting linear factors of `F` (at most `4 d |V|` lines by `NonCollinearFor 5`)
  and pigeonhole onto a single nonlinear irreducible factor `P ∣ F` (`2 ≤ deg P ≤ d`).
- `H2`: Off-curve mark capture for a single nonlinear irreducible curve `P` of degree
  `2 ≤ deg P ≤ d` where every line `L ∈ B'` has `p ∈ V ∩ L ∩ V(P)` and `mark L ∈ V ∩ L \ V(P)`.
-/

namespace OMA.R_Erdos101_erdos_101_R4_H2_R2_H1_R1_H2_R3

open EuclideanGeometry MvPolynomial
open scoped Classical Finset

/-- Linear-component elimination and nonlinear irreducible factor extraction: from any nonzero
polynomial `F` of degree at most `d` meeting every line of a dense family `B` of four-point
lines on `V` (`NonCollinearFor 5 V`), extract a single nonlinear irreducible factor `P ∣ F`
(`2 ≤ deg P ≤ d`) still meeting a positive-density subfamily `B' ⊆ B`. -/
def H1 : Prop :=
  ∀ (d : ℕ) (δ : ℝ), 0 < δ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ V : Finset ℝ², N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
    ∀ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 → F.totalDegree ≤ d →
    ∀ B : Finset (AffineSubspace ℝ ℝ²), δ * (V.card : ℝ) ^ 2 ≤ B.card →
      (∀ L ∈ B, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
        ∃ p ∈ V, p ∈ L ∧ eval (fun i => p i) F = 0) →
      ∃ P : MvPolynomial (Fin 2) ℝ, Irreducible P ∧ 2 ≤ P.totalDegree ∧ P.totalDegree ≤ d ∧ P ∣ F ∧
        ∃ B' ⊆ B, η * (V.card : ℝ) ^ 2 ≤ (B'.card : ℝ) ∧
          ∀ L ∈ B', ∃ p ∈ V, p ∈ L ∧ eval (fun i => p i) P = 0

/-- Off-curve mark capture for a single nonlinear irreducible curve `P` of degree
`2 ≤ deg P ≤ d`: if every line `L ∈ B'` is a four-point line of `V` meeting `V(P)` at a point
`p ∈ V ∩ L` while `mark L ∈ V ∩ L` lies strictly off `V(P)` (so `mark L ≠ p`), then some
nonzero bounded-degree curve `G` captures `mark L` on a dense subfamily of `B'`. -/
def H2 : Prop :=
  ∀ (d : ℕ) (η : ℝ), 0 < η → ∃ e : ℕ, ∃ b : ℝ, 0 < b ∧ ∃ N : ℕ,
    ∀ V : Finset ℝ², N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
    ∀ P : MvPolynomial (Fin 2) ℝ, Irreducible P → 2 ≤ P.totalDegree → P.totalDegree ≤ d →
    ∀ B' : Finset (AffineSubspace ℝ ℝ²), η * (V.card : ℝ) ^ 2 ≤ B'.card →
      (∀ L ∈ B', L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
        ∃ p ∈ V, p ∈ L ∧ eval (fun i => p i) P = 0) →
      ∀ mark : AffineSubspace ℝ ℝ² → ℝ²,
        (∀ L ∈ B', mark L ∈ V ∧ mark L ∈ L ∧ eval (fun i => mark L i) P ≠ 0) →
        ∃ G : MvPolynomial (Fin 2) ℝ, G ≠ 0 ∧ G.totalDegree ≤ e ∧
          b * (V.card : ℝ) ^ 2 ≤ (B'.filter (fun L => eval (fun i => mark L i) G = 0)).card

lemma eval_ne_zero_of_dvd {P F : MvPolynomial (Fin 2) ℝ} (hdvd : P ∣ F) {p : ℝ²}
    (hF : eval (fun i => p i) F ≠ 0) : eval (fun i => p i) P ≠ 0 := by
  intro hP
  obtain ⟨Q, rfl⟩ := hdvd
  apply hF
  rw [map_mul, hP, zero_mul]

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R4_H2_R2_H1_R1.H2 := by
  intro hextract hcapture d δ hδ
  have hhalf : 0 < δ / 2 := half_pos hδ
  obtain ⟨η, hη, N1, hN1⟩ := hextract d (δ / 2) hhalf
  obtain ⟨e0, b0, hb0, N2, hN2⟩ := hcapture d η hη
  refine ⟨max d e0, min (δ / 2) b0, lt_min hhalf hb0, max N1 N2, ?_⟩
  intro V hNV hnc F hF hFd B hBcard hBprop mark hmark
  let Bon := B.filter (fun L => eval (fun i => mark L i) F = 0)
  let Boff := B.filter (fun L => eval (fun i => mark L i) F ≠ 0)
  by_cases hon : (δ / 2) * (V.card : ℝ) ^ 2 ≤ (Bon.card : ℝ)
  · refine ⟨F, hF, hFd.trans (le_max_left d e0), ?_⟩
    have hmin : min (δ / 2) b0 * (V.card : ℝ) ^ 2 ≤ (δ / 2) * (V.card : ℝ) ^ 2 := by
      have hsq : (0 : ℝ) ≤ (V.card : ℝ) ^ 2 := sq_nonneg _
      nlinarith [min_le_left (δ / 2) b0]
    exact hmin.trans hon
  · push Not at hon
    have hsum : Bon.card + Boff.card = B.card := by
      have hdisj : Disjoint Bon Boff := Finset.disjoint_left.mpr fun L h1 h2 =>
        (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      rw [← Finset.card_union_of_disjoint hdisj]
      congr 1
      ext L
      simp only [Finset.mem_union, Finset.mem_filter, Bon, Boff]
      tauto
    have hsum_r : (Bon.card : ℝ) + (Boff.card : ℝ) = (B.card : ℝ) := by exact_mod_cast hsum
    have hoff : (δ / 2) * (V.card : ℝ) ^ 2 ≤ (Boff.card : ℝ) := by linarith
    have hBoff_prop : ∀ L ∈ Boff, L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
        ∃ p ∈ V, p ∈ L ∧ eval (fun i => p i) F = 0 := fun L hL =>
      hBprop L (Finset.mem_filter.mp hL).1
    obtain ⟨P, hPirr, hPdeg2, hPdegd, hPdvd, B', hB'sub, hB'card, hB'P⟩ :=
      hN1 V ((le_max_left N1 N2).trans hNV) hnc F hF hFd Boff hoff hBoff_prop
    have hB'prop : ∀ L ∈ B', L ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
        ∃ p ∈ V, p ∈ L ∧ eval (fun i => p i) P = 0 := fun L hL =>
      ⟨(hBoff_prop L (hB'sub hL)).1, hB'P L hL⟩
    have hmark' : ∀ L ∈ B', mark L ∈ V ∧ mark L ∈ L ∧ eval (fun i => mark L i) P ≠ 0 := by
      intro L hL
      have hLoff := hB'sub hL
      obtain ⟨hLB, hneF⟩ := Finset.mem_filter.mp hLoff
      obtain ⟨hmV, hmL⟩ := hmark L hLB
      exact ⟨hmV, hmL, eval_ne_zero_of_dvd hPdvd hneF⟩
    obtain ⟨G, hGne, hGdeg, hGcard⟩ :=
      hN2 V ((le_max_right N1 N2).trans hNV) hnc P hPirr hPdeg2 hPdegd B' hB'card hB'prop mark hmark'
    refine ⟨G, hGne, hGdeg.trans (le_max_right d e0), ?_⟩
    have hsubG : B'.filter (fun L => eval (fun i => mark L i) G = 0) ⊆
        B.filter (fun L => eval (fun i => mark L i) G = 0) :=
      Finset.filter_subset_filter _ (hB'sub.trans (Finset.filter_subset _ _))
    have hcard_le : ((B'.filter (fun L => eval (fun i => mark L i) G = 0)).card : ℝ) ≤
        ((B.filter (fun L => eval (fun i => mark L i) G = 0)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsubG
    have hmin : min (δ / 2) b0 * (V.card : ℝ) ^ 2 ≤ b0 * (V.card : ℝ) ^ 2 := by
      have hsq : (0 : ℝ) ≤ (V.card : ℝ) ^ 2 := sq_nonneg _
      nlinarith [min_le_right (δ / 2) b0]
    exact (hmin.trans hGcard).trans hcard_le

end OMA.R_Erdos101_erdos_101_R4_H2_R2_H1_R1_H2_R3
