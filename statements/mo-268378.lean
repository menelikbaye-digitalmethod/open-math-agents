import Mathlib

namespace OMA.S_mo_268378

universe u v w

def IsTestPoint (T : Type w) [TopologicalSpace T] (p : T) : Prop :=
  (∃ q : T, p ≠ q ∧ ∀ t : T, t = p ∨ t = q) ∧
  (¬ ∀ (B : Type w) [TopologicalSpace B] (f : T → B),
    ∃ g : C(T, B), ∀ t, g t = f t) ∧
  (¬ ∀ (B : Type w) [TopologicalSpace B] (f : B → T),
    ∃ g : C(B, T), ∀ b, g b = f b) ∧
  ∃ F : C((ℕ → T), T), ∀ x, F x = p ↔ ∃ n, x n = p

theorem main :
    (∃ (T : Type) (τ : TopologicalSpace T) (p : T), @IsTestPoint T τ p) ∧
    ∀ (T : Type w) [TopologicalSpace T] (p : T), IsTestPoint T p →
    ∀ (U : Type u) (X : Type v) [TopologicalSpace U] [TopologicalSpace X]
      (i : C(U, X)), Topology.IsOpenEmbedding i ↔
      ∃! χ : C(X, T), ∃ e : U ≃ₜ {x : X // χ x = p}, ∀ u, (e u).val = i u := by
  sorry

end OMA.S_mo_268378
