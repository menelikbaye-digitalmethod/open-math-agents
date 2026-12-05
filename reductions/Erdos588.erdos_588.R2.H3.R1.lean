import OMAReductions.R_Erdos588_erdos_588_R2

-- Candidate reduction of Erdos588.erdos_588.R2.H3 at slot R1.
-- Credit: @AmfixXx (Sito)
-- H1 is established in the accompanying mathematical derivation using
-- incidence theory and inverse additive combinatorics. Its formalization
-- remains a task. H2 is an open structural concentration hypothesis.
namespace OMA.R_Erdos588_erdos_588_R2_H3_R1

open scoped Classical

/-- Uniform sparsity when each rich line contains three points on one
    nonzero homogeneous polynomial curve of bounded degree. -/
def H1 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ D : ℕ, ∀ δ : ℝ, 0 < δ → ∃ N : ℕ,
    ∀ V W : Finset (Fin 3 → ℝ), N ≤ V.card →
      (∀ v ∈ V, v ≠ 0) →
      (∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ t : ℝ, u ≠ t • v) →
      (∀ w : Fin 3 → ℝ, w ≠ 0 →
        (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card ≤ k) →
      (∀ w ∈ W, w ≠ 0 ∧
        (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card = k) →
      (∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → ∀ t : ℝ, w₁ ≠ t • w₂) →
      ∀ F : MvPolynomial (Fin 3) ℝ,
        (∃ v : Fin 3 → ℝ, MvPolynomial.eval v F ≠ 0) →
        F.totalDegree ≤ D →
        (∀ (t : ℝ) (v : Fin 3 → ℝ),
          MvPolynomial.eval (fun i => t * v i) F =
            t ^ F.totalDegree * MvPolynomial.eval v F) →
        (∀ w ∈ W, 3 ≤ (V.filter (fun v =>
          w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0 ∧ MvPolynomial.eval v F = 0)).card) →
        (W.card : ℝ) ≤ δ * (V.card : ℝ)^2

/-- Structural question: a dense counterconfiguration forces a subfamily
    of positive quadratic density with three points per line on one
    bounded-degree polynomial curve. The degree bound may depend on k and eta. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∀ η : ℝ, 0 < η →
    ∃ D : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ,
      ∀ V W : Finset (Fin 3 → ℝ), N ≤ V.card →
        (∀ v ∈ V, v ≠ 0) →
        (∀ u ∈ V, ∀ v ∈ V, u ≠ v → ∀ t : ℝ, u ≠ t • v) →
        (∀ w : Fin 3 → ℝ, w ≠ 0 →
          (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card ≤ k) →
        (∀ w ∈ W, w ≠ 0 ∧
          (V.filter (fun v => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card = k) →
        (∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → ∀ t : ℝ, w₁ ≠ t • w₂) →
        (∀ v ∈ V, η * (V.card : ℝ) ≤
          (W.filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card) →
        η * (V.card : ℝ)^2 < (W.card : ℝ) →
        ∃ W' : Finset (Fin 3 → ℝ), W' ⊆ W ∧
          ∃ F : MvPolynomial (Fin 3) ℝ,
            (∃ v : Fin 3 → ℝ, MvPolynomial.eval v F ≠ 0) ∧
            F.totalDegree ≤ D ∧
            (∀ (t : ℝ) (v : Fin 3 → ℝ),
              MvPolynomial.eval (fun i => t * v i) F =
                t ^ F.totalDegree * MvPolynomial.eval v F) ∧
            δ * (V.card : ℝ)^2 < (W'.card : ℝ) ∧
            (∀ w ∈ W', 3 ≤ (V.filter (fun v =>
              w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0 ∧ MvPolynomial.eval v F = 0)).card)

theorem main : H1 → H2 → OMA.R_Erdos588_erdos_588_R2.H3 := by
  intro hs hc k hk η hη
  obtain ⟨D, δ, hδ, N₂, hcon⟩ := hc k hk η hη
  obtain ⟨N₁, hsp⟩ := hs k hk D δ hδ
  refine ⟨max N₁ N₂, ?_⟩
  intro V W hn h0 hp hcap hw hwp hdeg
  by_contra h
  have hlarge : η * (V.card : ℝ)^2 < (W.card : ℝ) := lt_of_not_ge h
  obtain ⟨W', hsub, F, hF0, hFD, hFhom, hlarge', hhit⟩ :=
    hcon V W ((le_max_right N₁ N₂).trans hn) h0 hp hcap hw hwp hdeg hlarge
  have hbound := hsp V W' ((le_max_left N₁ N₂).trans hn) h0 hp hcap
    (fun w hw' => hw w (hsub hw'))
    (fun w₁ hw₁ w₂ hw₂ hne t => hwp w₁ (hsub hw₁) w₂ (hsub hw₂) hne t)
    F hF0 hFD hFhom hhit
  exact (not_lt_of_ge hbound) hlarge'

end OMA.R_Erdos588_erdos_588_R2_H3_R1
