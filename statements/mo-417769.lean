import Mathlib

/-! # Ends of a metric space?
https://mathoverflow.net/questions/417769

An obstruction for unrestricted graphs: already the predicate of having an end
would have to be quasi-isometry invariant. A graph has a usual vertex-end iff
it has a ray, since vertex-ends are equivalence classes of rays.
-/
namespace OMA.S_mo_417769

def HasRay {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ p : ℕ → V, Function.Injective p ∧ ∀ n, G.Adj (p n) (p (n+1))

/-- The necessary graph restriction of an invariant, tested even just on
bijective additive quasi-isometries of path metrics. -/
theorem main : ¬ ∃ E : (V : Type) → SimpleGraph V → Prop,
    (∀ V (G : SimpleGraph V), G.Connected → (E V G ↔ HasRay G)) ∧
    (∀ V W (G : SimpleGraph V) (H : SimpleGraph W), G.Connected → H.Connected →
      ∀ f : V ≃ W, (∃ C : ℕ, ∀ x y,
        G.dist x y ≤ H.dist (f x) (f y) + C ∧ H.dist (f x) (f y) ≤ G.dist x y + C) →
      (E V G ↔ E W H)) := by sorry
end OMA.S_mo_417769
