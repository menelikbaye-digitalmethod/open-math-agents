import Mathlib

/-!
# Is it true that a solid, minihedral cone in infinite dimensions cannot be regular?

Source: https://mathoverflow.net/questions/125636
Credit: @0jz

The question (a real Banach space `V`, a subset `C ⊆ V` called a cone if closed, stable under
nonnegative scaling, and with `C ∩ -C = {0}`) asks whether a cone in an infinite-dimensional
real Banach space cannot be at once solid (nonempty interior), minihedral (every finite subset
of `V` has a supremum for the order `x ≤ y ↔ y - x ∈ C`) and regular (every increasing,
order-bounded sequence converges in norm — condition `(*)` of the question). It is Exercise 6.7
on p. 61 of the asker's reference, which the asker doubts.

Formalization notes:
* `IsCone` lists the question's three conditions, plus two that the question's own next
  sentence (`C` induces a partial order `x ≤ y ↔ y - x ∈ C` on all of `V`) forces:
  reflexivity gives `0 ∈ C`, and transitivity gives closure under addition. Both belong to
  the standard definition of a cone; without them `ConeLE` is not an order.
* `Minihedral`: every finite subset (`Finset V`) has a least upper bound for `ConeLE C`,
  spelled out without an order instance.
* `Regular`: exactly condition `(*)`: a sequence with `x n ≤ x (n+1)` for all `n` and `x n ≤ u`
  for all `n` converges in norm (`Tendsto x atTop (nhds L)` in the norm topology of the
  Banach space).
* A real Banach space is a complete normed space over `ℝ`; infinite-dimensional means
  `¬FiniteDimensional ℝ V`.
* `main` states the QUESTION: no cone of an infinite-dimensional real Banach space is
  solid, minihedral and regular at the same time.

Formalization: AI-generated (OpenCode, model GLM-5.3), submitted by @0jz.
-/

namespace OMA.S_mo_125636

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The order induced by the cone `C`: `x ≤ y` iff `y - x ∈ C`. -/
def ConeLE (C : Set V) (x y : V) : Prop := y - x ∈ C

/-- A cone, as in the question: closed, `0 ∈ C`, stable under nonnegative scaling,
pointed (`x, -x ∈ C → x = 0`). Closure under addition (and `0 ∈ C`) is added because the
question itself states that `ConeLE C` is a partial order on `V`, whose transitivity
(and reflexivity) require them. -/
def IsCone (C : Set V) : Prop :=
  IsClosed C ∧ 0 ∈ C ∧ (∀ a : ℝ, 0 ≤ a → ∀ x ∈ C, a • x ∈ C) ∧
    (∀ x ∈ C, -x ∈ C → x = 0) ∧ ∀ x ∈ C, ∀ y ∈ C, x + y ∈ C

/-- Solid: the cone has nonempty interior. -/
def Solid (C : Set V) : Prop := (interior C).Nonempty

/-- `u` is a supremum (least upper bound) of `s` for the cone order. -/
def IsSupCone (C : Set V) (s : Set V) (u : V) : Prop :=
  (∀ x ∈ s, ConeLE C x u) ∧ ∀ w : V, (∀ x ∈ s, ConeLE C x w) → ConeLE C u w

/-- Minihedral: every finite subset of `V` has a supremum for the cone order. -/
def Minihedral (C : Set V) : Prop :=
  ∀ s : Finset V, ∃ u, IsSupCone C (↑s : Set V) u

/-- Regular: every monotone increasing, order-bounded sequence converges in norm —
exactly condition `(*)` of the question. -/
def Regular (C : Set V) : Prop :=
  ∀ (x : ℕ → V) (u : V),
    (∀ n, ConeLE C (x n) (x (n + 1))) → (∀ n, ConeLE C (x n) u) →
      ∃ L : V, Filter.Tendsto x Filter.atTop (nhds L)

/-- The QUESTION of MathOverflow 125636: no cone in an infinite-dimensional real Banach
space is at the same time solid, minihedral and regular. -/
theorem main :
    ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V],
      ¬FiniteDimensional ℝ V →
      ∀ C : Set V, IsCone C → Solid C → Minihedral C → ¬Regular C := by
  sorry

end OMA.S_mo_125636
