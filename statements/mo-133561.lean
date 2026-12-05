import Mathlib

/-! # Recovering a partition from spectral properties of the graph Laplacian
Source: https://mathoverflow.net/questions/133561 -/
namespace OMA.S_mo_133561

open scoped BigOperators

noncomputable def lap {V : Type} [Fintype V] [DecidableEq V] (W : V → V → ℝ) : V → V → ℝ :=
  fun u v => (if u = v then ∑ w, W u w else 0) - W u v

def pairVertex {V : Type} {k m : ℕ} (e : Fin k × Fin m ≃ V) (i j : Fin k)
    (v : Bool × Fin m) : V := e (if v.1 then j else i, v.2)

noncomputable def energy {V : Type} [Fintype V] (W : V → V → ℝ) (x : V → ℝ) : ℝ :=
  (∑ u, ∑ v, W u v * (x u - x v)^2) / 2

def feasible {V : Type} [Fintype V] (x : V → ℝ) : Prop :=
  (∑ u, x u) = 0 ∧ (∑ u, (x u)^2) = 1

/-- Pairwise goodness measured by squared distance to the span of the two membership
columns (on their union), with an unambiguous minimizing direction. -/
def pairwiseGood {V : Type} {k m : ℕ} (ε : ℝ) (W : V → V → ℝ)
    (e : Fin k × Fin m ≃ V) : Prop :=
  ∀ i j, i ≠ j →
    let A := fun u v => W (pairVertex e i j u) (pairVertex e i j v)
    ∃ z : Bool × Fin m → ℝ, feasible z ∧ energy A z > 0 ∧
      (∀ x, feasible x → energy A z ≤ energy A x) ∧
      (∀ x, feasible x → energy A x = energy A z → x = z ∨ x = -z) ∧
      ∃ a b : ℝ, (∑ u, (z u - (if u.1 then b else a))^2) ≤ ε

/-- Pairwise disagreement count, invariant under renaming the parts. An estimate
may even return an arbitrary Boolean relation, not necessarily a partition. -/
def errors {V : Type} [Fintype V] {k m : ℕ} (e : Fin k × Fin m ≃ V)
    (R : V → V → Bool) : ℕ :=
  ∑ p : V × V, if R p.1 p.2 = decide ((e.symm p.1).1 = (e.symm p.2).1) then 0 else 1

/-- No Laplacian-only method can guarantee arbitrarily small global error, even
when the local two-part spectral errors are arbitrarily small (indeed zero).
The method is allowed to know both the number and the common size of the parts. -/
theorem main : ∀ ε : ℝ, 0 ≤ ε → ¬ (∀ (V : Type) [Fintype V] [DecidableEq V] (k m : ℕ),
    ∃ recover : (V → V → ℝ) → V → V → Bool,
      ∀ (W : V → V → ℝ) (e : Fin k × Fin m ≃ V),
        (∀ u v, 0 ≤ W u v ∧ W u v = W v u) → pairwiseGood ε W e →
        81 * errors e (recover (lap W)) < (Fintype.card V)^2) := by sorry
end OMA.S_mo_133561
