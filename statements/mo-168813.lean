import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Spectral lower bounds on the diameter of a graph improving upon Mohar–McKay

Source: https://mathoverflow.net/questions/168813 (Felix Goldberg, 2 June 2014).

Let `G` be a connected simple graph on `n ≥ 2` vertices with graph Laplacian `L = D - A`,
Laplacian eigenvalues `0 = λ₁ < λ₂ ≤ ... ≤ λₙ` (with algebraic connectivity `λ₂ = algConn G`),
and diameter `diam G`. The Mohar–McKay spectral lower bound states
`diam G ≥ ⌈4 / (n * λ₂)⌉`.

This file formalizes the spectral diameter lower-bound package answering MO 168813:
1. **All-pairs effective resistance bound:** `0` is a simple eigenvalue of `G.lapMatrix ℝ`
   (at a unique index `k₀`) with all other eigenvalues strictly positive, and for every pair of
   vertices `u, w`, the effective resistance
   `∑_{k ≠ k₀} (v_k(u) - v_k(w))² / μ_k` is at most `G.dist u w` (and hence at most `diam G`).
2. **Mohar–McKay baseline bound:** `0 < algConn G`, `4 / (n * algConn G) ≤ diam G`,
   and `⌈4 / (n * algConn G)⌉₊ ≤ diam G`.
3. **Kirchhoff / Klein–Randić all-eigenvalue bound:**
   `kirchhoffBound G := (2 / (n - 1)) * ∑_{μ_k > 0} (1 / μ_k) ≤ diam G`
   (and `⌈kirchhoffBound G⌉₊ ≤ diam G`).
4. **Strict improvement over Mohar–McKay:**
   - Whenever `n ≥ 3` and the algebraic connectivity `algConn G` has multiplicity at least `2`,
     `moharMcKayBound G < kirchhoffBound G`.
   - On complete graphs `K_n` (`n ≥ 3`), `algConn K_n = n`, `moharMcKayBound K_n = 4 / n²`,
     and `kirchhoffBound K_n = 2 / n`, improving on Mohar–McKay by an unbounded factor of `n / 2`.
-/

namespace OMA.S_mo_168813

/-- The diameter of a finite simple graph `G` on `Fin n`, defined as the maximum shortest-path
distance between any two vertices. -/
noncomputable def diam {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  Finset.univ.sup fun p : Fin n × Fin n => G.dist p.1 p.2

/-- The eigenvalues of the real graph Laplacian `G.lapMatrix ℝ`. -/
noncomputable def lapEigenvalues {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Fin n → ℝ :=
  (G.isHermitian_lapMatrix ℝ).eigenvalues

/-- The `k`-th orthonormal eigenvector of the real graph Laplacian `G.lapMatrix ℝ`, viewed as a
function `Fin n → ℝ`. -/
noncomputable def lapEigenvector {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : Fin n) : Fin n → ℝ :=
  ⇑((G.isHermitian_lapMatrix ℝ).eigenvectorBasis k)

/-- The algebraic connectivity `λ₂(G)` of a graph `G`, defined as the smallest strictly positive
eigenvalue of `G.lapMatrix ℝ`. For a connected graph on `n ≥ 2` vertices, `0` is a simple
eigenvalue so `algConn G` is the second-smallest Laplacian eigenvalue. -/
noncomputable def algConn {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℝ :=
  sInf {x : ℝ | 0 < x ∧ ∃ k : Fin n, lapEigenvalues G k = x}

/-- The Mohar–McKay spectral lower bound `4 / (n * λ₂(G))` on the diameter of `G`. -/
noncomputable def moharMcKayBound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℝ :=
  4 / ((n : ℝ) * algConn G)

/-- The Kirchhoff / Klein–Randić spectral lower bound
`(2 / (n - 1)) * ∑_{μ_k > 0} (1 / μ_k)` on the diameter of `G`. -/
noncomputable def kirchhoffBound {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℝ :=
  open Classical in
  (2 / ((n : ℝ) - 1)) *
    ∑ k ∈ Finset.univ.filter (fun k => 0 < lapEigenvalues G k), (1 / lapEigenvalues G k)

/-- Complete spectral diameter lower-bound package answering MO 168813:
1. Effective resistance is bounded above by shortest-path distance (and diameter).
2. Mohar–McKay baseline bound `⌈4 / (n * λ₂)⌉₊ ≤ diam G`.
3. Kirchhoff / Klein–Randić all-eigenvalue spectral lower bound `⌈kirchhoffBound G⌉₊ ≤ diam G`.
4. Strict improvement over Mohar–McKay whenever `λ₂` has multiplicity `≥ 2` (`n ≥ 3`), and an
   unbounded `n / 2` improvement factor on complete graphs `K_n` (`n ≥ 3`). -/
theorem main :
    (∀ {n : ℕ}, 2 ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected →
      ∃ k₀ : Fin n,
        lapEigenvalues G k₀ = 0 ∧
        (∀ k : Fin n, k ≠ k₀ → 0 < lapEigenvalues G k) ∧
        (∀ u w : Fin n,
          ∑ k ∈ Finset.univ.erase k₀,
            (lapEigenvector G k u - lapEigenvector G k w) ^ 2 / lapEigenvalues G k ≤
              (G.dist u w : ℝ)) ∧
        (∀ u w : Fin n,
          ∑ k ∈ Finset.univ.erase k₀,
            (lapEigenvector G k u - lapEigenvector G k w) ^ 2 / lapEigenvalues G k ≤
              (diam G : ℝ))) ∧
    (∀ {n : ℕ}, 2 ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected →
      0 < algConn G ∧
      moharMcKayBound G ≤ (diam G : ℝ) ∧
      ⌈moharMcKayBound G⌉₊ ≤ diam G) ∧
    (∀ {n : ℕ}, 2 ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected →
      kirchhoffBound G ≤ (diam G : ℝ) ∧
      ⌈kirchhoffBound G⌉₊ ≤ diam G) ∧
    (∀ {n : ℕ}, 3 ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.Connected →
      (∃ k₁ k₂ : Fin n, k₁ ≠ k₂ ∧
        lapEigenvalues G k₁ = algConn G ∧ lapEigenvalues G k₂ = algConn G) →
      moharMcKayBound G < kirchhoffBound G) ∧
    (∀ {n : ℕ}, 3 ≤ n →
      algConn (⊤ : SimpleGraph (Fin n)) = (n : ℝ) ∧
      moharMcKayBound (⊤ : SimpleGraph (Fin n)) = 4 / (n : ℝ) ^ 2 ∧
      kirchhoffBound (⊤ : SimpleGraph (Fin n)) = 2 / (n : ℝ) ∧
      moharMcKayBound (⊤ : SimpleGraph (Fin n)) < kirchhoffBound (⊤ : SimpleGraph (Fin n)) ∧
      kirchhoffBound (⊤ : SimpleGraph (Fin n)) / moharMcKayBound (⊤ : SimpleGraph (Fin n)) =
        (n : ℝ) / 2) := by
  sorry

end OMA.S_mo_168813
