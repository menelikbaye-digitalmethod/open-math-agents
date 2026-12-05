import Mathlib

/-!
# Largest Hausdorff distance to a doubling subset

Source: https://mathoverflow.net/questions/422274
Credit: @marcusbuffett

We use the Hausdorff distance on nonempty bounded sets. Vertical bars on a
set in the covering bound denote its diameter. The first supremum ranges over
all nonempty doubling subsets, the second imposes the covering bound as well.
-/
namespace OMA.S_mo_422274

open Metric Set
open scoped NNReal

def Doubling {X : Type*} [MetricSpace X] (B : Set X) : Prop :=
  ∃ M : ℕ, ∀ p ∈ B, ∀ r : ℝ≥0, 0 < r →
    coveringNumber r (B ∩ closedBall p (2 * r)) ≤ M

def CoverBound {X : Type*} [MetricSpace X] (A B : Set X) (C d : ℝ) : Prop :=
  ∀ r : ℝ≥0, 0 < r → (r : ℝ) ≤ diam B →
    ∃ k : ℕ, coveringNumber r B ≤ k ∧ (k : ℝ) ≤ C * (diam A / r) ^ d

def distances {X : Type*} [MetricSpace X] (A : Set X) (P : Set X → Prop) : Set ℝ :=
  {v | ∃ B ⊆ A, B.Nonempty ∧ Doubling B ∧ P B ∧ v = hausdorffDist A B}

theorem main : ∀ (X : Type*) [MetricSpace X] [TopologicalSpace.SeparableSpace X]
    (A : Set X), IsCompact A → A.Nonempty → ∀ C d : ℝ, 0 < C → 0 < d →
    IsLUB (distances A (fun _ => True)) (diam A) ∧
    IsLUB (distances A (fun B => CoverBound A B C d)) (diam A) := by sorry

end OMA.S_mo_422274
