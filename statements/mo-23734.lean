import Mathlib

/-!
# Structural stability of Markov partitions
Source: https://mathoverflow.net/questions/23734

A structural-stability conjugacy transports the given partition. The local scale is expressed
as an expansive neighborhood of the diagonal, so it can be transported along with the cells.
On a compact metric space this neighborhood may be chosen using the distance.
-/

namespace OMA.S_mo_23734

open Set
open scoped Function

def plaque {X : Type} [TopologicalSpace X] (T : X ≃ₜ X)
    (E : Set (X × X)) (R : Set X) (x : X) : Set X :=
  {y ∈ R | ∀ n : ℕ, ((T : X → X)^[n] x, (T : X → X)^[n] y) ∈ E}

def localScale {X : Type} [TopologicalSpace X] (T : X ≃ₜ X) (E : Set (X × X)) : Prop :=
  IsOpen E ∧ (∀ x : X, (x, x) ∈ E) ∧
  (∀ x y, (x, y) ∈ E → (y, x) ∈ E) ∧
  ∀ x y, y ∈ plaque T E univ x → y ∈ plaque T.symm E univ x → x = y

def MarkovPartition {X : Type} [TopologicalSpace X] {k : ℕ} (T : X ≃ₜ X)
    (E : Set (X × X)) (R : Fin k → Set X) : Prop :=
  (∀ x : X, ∃ i, x ∈ R i) ∧
  (∀ i, (R i).Nonempty ∧ closure (interior (R i)) = R i) ∧
  (∀ i j, i ≠ j → Disjoint (interior (R i)) (interior (R j))) ∧
  (∀ i, ∀ x ∈ R i, ∀ y ∈ R i, (x, y) ∈ E ∧
    ∃! z, z ∈ plaque T E (R i) x ∩ plaque T.symm E (R i) y) ∧
  ∀ i j x, x ∈ interior (R i) → T x ∈ interior (R j) →
    (∀ y ∈ plaque T E (R i) x, T y ∈ plaque T E (R j) (T x)) ∧
    ∀ y ∈ plaque T.symm E (R j) (T x), T.symm y ∈ plaque T.symm E (R i) x

theorem main :
    ∀ (X : Type) [MetricSpace X] (T T' h : X ≃ₜ X),
      Function.Semiconj h T T' →
      ∀ (k : ℕ) (E : Set (X × X)) (R : Fin k → Set X),
        localScale T E → MarkovPartition T E R →
        localScale T' ((h.prodCongr h) '' E) ∧
        MarkovPartition T' ((h.prodCongr h) '' E) (fun i ↦ h '' R i) ∧
        ∀ δ ≥ (0 : ℝ), (∀ x : X, dist x (h x) ≤ δ) →
          ∀ i, Metric.hausdorffDist (R i) (h '' R i) ≤ δ :=
  by sorry

end OMA.S_mo_23734
