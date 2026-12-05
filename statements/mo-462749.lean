import Mathlib

/-! # Instances of c-concavity outside of optimal transport?
https://mathoverflow.net/questions/462749

In metric extension theory the upper McShane extension is a c-transform for the distance cost from the ambient space to the subset. It extends the data, is 1-Lipschitz, and is the largest such extension.
-/
namespace OMA.S_mo_462749

theorem main : ∀ (X : Type*) [MetricSpace X] (A : Set X) (_ : A.Nonempty)
    (f : A → ℝ) (_ : ∀ a b, |f a - f b| ≤ dist a b),
    ∃ F : X → ℝ, (∀ x, F x = ⨅ a : A, dist x (a : X) - (-f a)) ∧
      (∀ a : A, F a = f a) ∧ (∀ x y, |F x - F y| ≤ dist x y) ∧
      ∀ G : X → ℝ, (∀ a : A, G a = f a) → (∀ x y, |G x - G y| ≤ dist x y) → ∀ x, G x ≤ F x := by sorry
end OMA.S_mo_462749
