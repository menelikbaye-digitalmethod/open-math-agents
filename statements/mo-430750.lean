import Mathlib

namespace OMA.S_mo_430750

def Close {X Y : Type} [MetricSpace Y] (f g : X → Y) : Prop :=
  ∃ C : ℝ, ∀ x, dist (f x) (g x) ≤ C

def CoarseLipschitz {X Y : Type} [MetricSpace X] [MetricSpace Y] (f : X → Y) : Prop :=
  ∃ A B : ℝ, 1 ≤ A ∧ 0 ≤ B ∧ ∀ x y, dist (f x) (f y) ≤ A * dist x y + B

def QuasiEmbedding {X Y : Type} [MetricSpace X] [MetricSpace Y] (f : X → Y) : Prop :=
  CoarseLipschitz f ∧ ∃ A B : ℝ, 1 ≤ A ∧ 0 ≤ B ∧
    ∀ x y, dist x y ≤ A * dist (f x) (f y) + B

/-- Postcomposition by a quasi-isometric embedding reflects closeness,
so every morphism in the more restrictive category is a monomorphism.
Postcomposition by a coarsely Lipschitz map can instead identify two
genuinely distinct classes. -/
theorem main :
    (∀ (W X Y : Type) [MetricSpace X] [MetricSpace Y] (f g : W → X) (h : X → Y),
      QuasiEmbedding h → Close (h ∘ f) (h ∘ g) → Close f g) ∧
    (∃ f g h : ℝ → ℝ, CoarseLipschitz f ∧ CoarseLipschitz g ∧ CoarseLipschitz h ∧
      Close (h ∘ f) (h ∘ g) ∧ ¬ Close f g) := by
  sorry

end OMA.S_mo_430750
