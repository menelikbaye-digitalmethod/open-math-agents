import Mathlib

open MeasureTheory
open scoped BigOperators

/-!
# The escape identity for infinite self-avoiding walks in low dimensions

[Source, Conjecture 6.3](https://arxiv.org/abs/2410.01507)

There should be a unique law on one-sided infinite self-avoiding walks
from the origin whose probability of a finite prefix is the probability
of escaping that prefix, scaled by the connective constant.
-/

namespace OMA.S_arxiv_2410_01507

abbrev Point (d : ℕ) := Fin d → ℤ

/-- Neighbors differ by one lattice step. -/
def IsNeighbor {d : ℕ} (x y : Point d) : Prop :=
  (∑ i, Int.natAbs (x i - y i)) = 1

def IsFiniteWalk {d k : ℕ} (z : Fin (k + 1) → Point d) : Prop :=
  z 0 = 0 ∧ Function.Injective z ∧
    ∀ i : Fin k, IsNeighbor (z i.castSucc) (z i.succ)

def infiniteWalks (d : ℕ) : Set (ℕ → Point d) :=
  {w | w 0 = 0 ∧ Function.Injective w ∧ ∀ i, IsNeighbor (w i) (w (i + 1))}

/-- The infimum of the positive-length roots of the finite-walk counts. -/
noncomputable def connectiveConstant (d : ℕ) : ℝ :=
  ⨅ k : ℕ+,
    (Set.ncard {z : Fin ((k : ℕ) + 1) → Point d | IsFiniteWalk z} : ℝ) ^
      (1 / (k : ℝ))

def prefixEvent {d k : ℕ} (z : Fin (k + 1) → Point d) : Set (ℕ → Point d) :=
  {w | ∀ i : Fin (k + 1), w i = z i}

/-- Translate a walk to start at the final vertex, then exclude later visits
to any vertex of the prefix. -/
def escapeEvent {d k : ℕ} (z : Fin (k + 1) → Point d) : Set (ℕ → Point d) :=
  {w | ∀ n : ℕ, 0 < n → ∀ i : Fin (k + 1), w n + z (Fin.last k) ≠ z i}

theorem main : ∀ d : ℕ, 2 ≤ d → d ≤ 4 →
    ∃! P : Measure (ℕ → Point d), IsProbabilityMeasure P ∧ P (infiniteWalks d) = 1 ∧
      ∀ k (z : Fin (k + 1) → Point d), IsFiniteWalk z →
        (P (prefixEvent z)).toReal =
          (P (escapeEvent z)).toReal / (connectiveConstant d) ^ k := by
  sorry

end OMA.S_arxiv_2410_01507
