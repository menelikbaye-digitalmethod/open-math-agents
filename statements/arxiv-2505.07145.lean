import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.ProductMeasure

/-!
# Zero critical intensity for the nonamenable Poisson zoo

Source: https://arxiv.org/abs/2505.07145, Pete and Rokob, Question 1.3,
with Definitions 2.1 and 2.10–2.13. We use the question's full scope of
unimodular transitive actions, not just Cayley graphs, and ask for
percolation with positive probability at every positive intensity.
Credit: @OriRune
-/

namespace OMA.S_arxiv_2505_07145

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

variable {V : Type}

/-- Positive exterior vertex isoperimetric constant, as in (2.3). -/
def Nonamenable (G : SimpleGraph V) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ A : Finset V, A.Nonempty →
    c * A.card ≤ (Nat.card {v : V // v ∉ A ∧ ∃ u ∈ A, G.Adj u v} : ℝ)

/-- The mass transport principle (2.4). -/
def Unimodular (Γ : Subgroup (Equiv.Perm V)) : Prop :=
  ∀ f : V → V → ℝ≥0, (∀ (g : Γ) (x y : V), f (g.val x) (g.val y) = f x y) →
    ∀ x : V, (∑' y, (f y x : ℝ≥0∞)) = ∑' y, (f x y : ℝ≥0∞)

/-- The law at every root, extended by zero off its rooted lattice animals.
Equivariance is equivalent to choosing a stabilizer-invariant law at one root
and transporting it to all other roots. -/
def AnimalLaws {G : SimpleGraph V} (Γ : Subgroup (Equiv.Perm V))
    (w : V → Finset V → ℝ≥0) : Prop :=
  (∀ x, (∑' A, (w x A : ℝ≥0∞)) = 1) ∧
  (∀ x A, w x A ≠ 0 → x ∈ A ∧ (G.induce (A : Set V)).Connected) ∧
  (∀ (g : Γ) x A, w (g.val x) (A.map g.val.toEmbedding) = w x A)

def occupied (N : V × Finset V → ℕ) : Set V :=
  {v | ∃ (x : V) (A : Finset V), v ∈ A ∧ 0 < N (x, A)}

noncomputable def zoo (w : V → Finset V → ℝ≥0) (intensity : ℝ≥0) :
    Measure (V × Finset V → ℕ) :=
  Measure.infinitePi fun i : V × Finset V => poissonMeasure (intensity * w i.1 i.2)

theorem main :
    ∀ (G : SimpleGraph V) (Γ : Subgroup (Equiv.Perm V)) (o : V),
      Infinite V → G.Connected → (∀ x, (G.neighborSet x).Finite) →
      (∀ (g : Γ) (x y : V), G.Adj (g.val x) (g.val y) ↔ G.Adj x y) →
      (∀ x y : V, ∃ g : Γ, g.val x = y) → Unimodular Γ → Nonamenable G →
      ∀ w : V → Finset V → ℝ≥0, AnimalLaws (G := G) Γ w →
        (∑' A : Finset V, (A.card : ℝ≥0∞) ^ 2 * (w o A : ℝ≥0∞)) = ∞ →
        ∀ intensity : ℝ≥0, 0 < intensity →
          0 < zoo w intensity {N | ∃ C : (G.induce (occupied N)).ConnectedComponent,
            C.supp.Infinite} := by
  sorry

end OMA.S_arxiv_2505_07145
