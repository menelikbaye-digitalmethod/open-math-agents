import Mathlib

/-!
# Threshold for generic universal rigidity of Erdős–Rényi graphs

Source: https://mathoverflow.net/questions/485458
Credit: @romechenko

We formalize the existence question using a sharp multiplicative threshold,
as in the discussion of this problem in Section 5 of arXiv:2610.41581.
For fixed positive dimension, probabilities a fixed relative amount above
or below the threshold tend to one or zero, respectively.
-/

open Filter
open scoped ENNReal Topology

namespace OMA.S_mo_485458

def GenericallyUniversallyRigid {n : ℕ} (G : SimpleGraph (Fin n)) (d : ℕ) : Prop :=
  ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
    AlgebraicIndependent ℚ (fun i : Fin n × Fin d => x i.1 i.2) →
    ∀ D : ℕ, d ≤ D →
      ∀ y : Fin n → EuclideanSpace ℝ (Fin D),
        (∀ u v, G.Adj u v → dist (x u) (x v) = dist (y u) (y v)) →
        ∀ u v, dist (x u) (x v) = dist (y u) (y v)

noncomputable def rigidityProbability (n d : ℕ) (p : Set.Icc (0 : ℝ) 1) : ℝ≥0∞ :=
  SimpleGraph.binomialRandom (Fin n) p {G | GenericallyUniversallyRigid G d}

theorem main :
    ∀ d : ℕ, 0 < d →
      ∃ pc : ℕ → ℝ, (∀ n, pc n ∈ Set.Ioo (0 : ℝ) 1) ∧
        ∀ ε : ℝ, 0 < ε → ∀ p : ℕ → Set.Icc (0 : ℝ) 1,
          ((∀ᶠ n in atTop, (1 + ε) * pc n ≤ (p n : ℝ)) →
            Tendsto (fun n => rigidityProbability n d (p n)) atTop (𝓝 1)) ∧
          ((∀ᶠ n in atTop, (p n : ℝ) ≤ (1 - ε) * pc n) →
            Tendsto (fun n => rigidityProbability n d (p n)) atTop (𝓝 0)) := by
  sorry

end OMA.S_mo_485458
