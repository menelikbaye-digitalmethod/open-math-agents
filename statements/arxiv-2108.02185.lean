import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Threshold equality in sparse Erdős–Rényi graphical models

Source: https://arxiv.org/abs/2108.02185v3 (Bernstein–Dewar–Gortler–Nixon–Sitharam–Theran,
Conjecture 2.4, equation (1), and Definition 1.4).
Credit: @OriRune
-/

namespace OMA.S_arxiv_2108_02185

open Filter MeasureTheory Set

abbrev Vertex (n : ℕ) := Fin n
abbrev Graph (n : ℕ) := SimpleGraph (Vertex n)
abbrev Square (n : ℕ) := Matrix (Vertex n) (Vertex n) ℝ
abbrev Samples (n r : ℕ) := Matrix (Vertex n) (Fin r) ℝ

def precisionAllowed {n : ℕ} (G : Graph n) (K : Square n) : Prop :=
  K.PosDef ∧ ∀ i j, i ≠ j → ¬ G.Adj i j → K i j = 0

noncomputable def sampleCov {n r : ℕ} (X : Samples n r) : Square n :=
  (r : ℝ)⁻¹ • (X * X.transpose)

noncomputable def loss {n : ℕ} (S K : Square n) : ℝ :=
  (S * K).trace - Real.log K.det

def HasMLE {n r : ℕ} (G : Graph n) (X : Samples n r) : Prop :=
  ∃ K : Square n, precisionAllowed G K ∧
    ∀ A : Square n, precisionAllowed G A → loss (sampleCov X) K ≤ loss (sampleCov X) A

/-- The Gaussian product law and Lebesgue measure have the same null sets. -/
noncomputable def mlt {n : ℕ} (G : Graph n) : ℕ :=
  sInf {r : ℕ | 0 < r ∧
    ∀ᵐ X ∂(volume : Measure (Vertex n → Fin r → ℝ)), HasMLE G X}

/-- One coordinate for each diagonal entry and for each unordered edge. -/
abbrev Specified {n : ℕ} (G : Graph n) :=
  {ij : Vertex n × Vertex n // ij.1 = ij.2 ∨ (ij.1 < ij.2 ∧ G.Adj ij.1 ij.2)}

def observed {n : ℕ} (G : Graph n) (M : Square n) : Specified G → ℝ :=
  fun ij => M ij.val.1 ij.val.2

/-- A semialgebraic projection is full dimensional exactly when it has nonempty interior. -/
noncomputable def gcr {n : ℕ} (G : Graph n) : ℕ :=
  sInf {r : ℕ | 0 < r ∧
    (interior (observed G '' {M : Square n | M.transpose = M ∧ M.rank = r})).Nonempty}

noncomputable def edgeCount {n : ℕ} (G : Graph n) : ℕ := by
  classical
  exact G.edgeFinset.card

noncomputable def graphWeight {n : ℕ} (p : ℝ) (G : Graph n) : ℝ :=
  p ^ edgeCount G * (1 - p) ^ (n.choose 2 - edgeCount G)

noncomputable def equalityProbability (n : ℕ) (p : ℝ) : ℝ :=
  ∑ G : Graph n, if mlt G = gcr G then graphWeight p G else 0

theorem main :
    ∀ c : ℝ, 0 < c →
      Tendsto (fun n : ℕ => equalityProbability n (min 1 (c / (n : ℝ))))
        atTop (nhds 1) := by
  sorry

end OMA.S_arxiv_2108_02185
