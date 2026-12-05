import Mathlib
/-! Relation between pseudo-dimension and Rademacher complexity.
Source: https://mathoverflow.net/questions/271015 -/
namespace OMA.S_mo_271015
noncomputable section
 def PseudoBound {α : Type} (F : Set (α → ℝ)) (d : ℕ) : Prop :=
  ∀ S : Finset α, (∃ t : α → ℝ, ∀ A : Finset α, A ⊆ S → ∃ f ∈ F, ∀ x ∈ S, (x ∈ A ↔ t x < f x)) → S.card ≤ d
 def VCBound {α : Type} (G : Set (α → ℝ)) (d : ℕ) : Prop :=
  ∀ S : Finset α, (∀ A : Finset α, A ⊆ S → ∃ g ∈ G, ∀ x ∈ S, (x ∈ A ↔ g x = 1)) → S.card ≤ d
 def score {α : Type} {m : ℕ} (x : Fin m → α) (s : Fin m → Bool) (f : α → ℝ) : ℝ :=
  (∑ i, (if s i then (1 : ℝ) else -1) * f (x i)) / m
 def rad {α : Type} {m : ℕ} (x : Fin m → α) (F : Set (α → ℝ)) : ℝ :=
  (∑ s : Fin m → Bool, sSup (score x s '' F)) / (Fintype.card (Fin m → Bool) : ℝ)
 theorem main : ∀ C : ℝ, 0 ≤ C →
    (∀ (α : Type) (G : Set (α → ℝ)) (d m : ℕ), G.Nonempty → (∀ g ∈ G, ∀ a, g a = 0 ∨ g a = 1) → VCBound G d → 0 < m → ∀ x : Fin m → α, rad x G ≤ C * Real.sqrt ((d : ℝ) / m)) →
    ∀ (α : Type) (F : Set (α → ℝ)) (d m : ℕ), F.Nonempty → (∀ f ∈ F, ∀ a, f a ∈ Set.Icc (0 : ℝ) 1) → PseudoBound F d → 0 < m → ∀ x : Fin m → α, rad x F ≤ C * Real.sqrt ((d : ℝ) / m) := by sorry
end
end OMA.S_mo_271015
