import Mathlib

/-!
# Hasse–Schmidt components and differential operators

Source: https://mathoverflow.net/questions/440759
Credit: @Aryan-Poonacha

The first question asks: Is this true in positive characteristic?
Here this refers to the assertion that Hasse–Schmidt components generate
the space of operators of order at most n. I take the span over the
target algebra, with the degree-zero homomorphism fixed to give its
module structure. The question about the two jet schemes is omitted.
There was no accepted answer on 2026-11-29 UTC. The counterexample and
proof are this submission's own.
-/

namespace OMA.S_mo_440759

def orderAtMost {A B : Type*} [CommRing A] [CommRing B] (g : A → B) :
    ℕ → (A → B) → Prop
  | 0, f => ∀ a b, f (a*b) = g a * f b
  | n+1, f => ∀ a, orderAtMost g n (fun b => f (a*b) - g a * f b)

theorem main : ∀ (R A B : Type) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B], 0 < ringChar R →
    ∀ (g : A →ₐ[R] B) (n : ℕ) (f : A →ₗ[R] B),
      orderAtMost g n f ↔ f ∈ Submodule.span B
        {h : A →ₗ[R] B | ∃ k ≤ n, ∃ D : ℕ → (A →ₗ[R] B),
          D 0 = g.toLinearMap ∧ D k = h ∧
          ∀ i ≤ k, ∀ a b : A,
            D i (a*b) = ∑ j ∈ Finset.range (i+1), D j a * D (i-j) b} := by
  sorry

end OMA.S_mo_440759
