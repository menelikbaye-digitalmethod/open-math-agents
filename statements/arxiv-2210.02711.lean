import Mathlib

namespace OMA.S_arxiv_2210_02711

universe u v w

/-- A graph minor model given by connected, disjoint branch sets. -/
structure MinorModel {X : Type u} {Y : Type v} (H : SimpleGraph X) (G : SimpleGraph Y) where
  branch : X → Set Y
  connected : ∀ x, (G.induce (branch x)).Connected
  disjoint : Pairwise (fun x x' => Disjoint (branch x) (branch x'))
  adjacent : ∀ {x x'}, H.Adj x x' →
    ∃ y ∈ branch x, ∃ y' ∈ branch x', G.Adj y y'

/-- Distinct minor models have disjoint unions of their branch sets. -/
def HasPacking {X : Type u} {Y : Type v} (I : Type w)
    (H : SimpleGraph X) (G : SimpleGraph Y) : Prop :=
  ∃ model : I → MinorModel H G,
    Pairwise (fun i j => Disjoint (⋃ x, (model i).branch x) (⋃ x, (model j).branch x))

/-- The connected locally finite case left open in https://arxiv.org/abs/2210.02711. -/
theorem main :
    ∀ (X : Type u) (Y : Type v) (H : SimpleGraph X) (G : SimpleGraph Y),
      H.Connected → (∀ x, (H.neighborSet x).Finite) →
      (∀ n : ℕ, HasPacking (Fin n) H G) → HasPacking ℕ H G := by
  sorry

end OMA.S_arxiv_2210_02711
