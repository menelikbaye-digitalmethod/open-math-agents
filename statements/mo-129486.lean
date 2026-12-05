import Mathlib

/-!
# Essential values of linear images

Source: https://mathoverflow.net/questions/129486

Let `X` be a topological space and `A` a finite set with `n` elements, and give `ℝ^A` the euclidean
distance. A point `y ∈ ℝ^A` is an essential value of a continuous map `f : X → ℝ^A` if there is
`ε > 0` such that every continuous `g : X → ℝ^A` at uniform distance less than `ε` from `f` takes the
value `y`. Now let `B` be a finite set with `m > n` elements, and let `f : X → ℝ^B` and
`φ : ℝ^B → ℝ^A` be continuous maps such that `φ ∘ f` has an essential value. The first question
asks: is there a linear map `λ : ℝ^B → ℝ^A` such that `λ ∘ f` has an essential value? The post also
asks whether `λ` can be taken to be a coordinate projection `ℝ^B → ℝ^C` with `C ⊆ B`, `|C| = n`, and
asks both questions again when `X ⊆ ℝ^B` has dimension at least `n` and `f` is the inclusion; those
variants are not formalized. `main` states that the first question has the answer yes. A disproof
is a space `X` with continuous maps `f` and `φ` such that `φ ∘ f` has an essential value while
`λ ∘ f` has none for every linear map `λ`.

Formalization: `ℝ^A` and `ℝ^B` are `EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℝ (Fin m)`. The
condition on `g` is `dist (g x) (f x) < ε` for every `x`; as `ε` is existentially quantified, this
gives the same notion as a strict bound on the supremum distance. The space `X` ranges over `Type`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_129486

def IsEssentialValue {X : Type*} [TopologicalSpace X] {n : ℕ}
    (f : X → EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ ε > 0, ∀ g : X → EuclideanSpace ℝ (Fin n), Continuous g →
    (∀ x, dist (g x) (f x) < ε) → ∃ x, g x = y

theorem main : ∀ (X : Type) [TopologicalSpace X] (n m : ℕ), n < m →
    ∀ (f : X → EuclideanSpace ℝ (Fin m)) (φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)),
      Continuous f → Continuous φ → (∃ y, IsEssentialValue (φ ∘ f) y) →
        ∃ L : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] EuclideanSpace ℝ (Fin n),
          ∃ y, IsEssentialValue (fun x => L (f x)) y := by
  sorry

end OMA.S_mo_129486
