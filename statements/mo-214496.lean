import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Convex-hull intersections under a designed linear image

Source: https://mathoverflow.net/questions/214496

The ambient regular triangle is represented by the centered plane
\`(x,y,-x-y)\`. The two coefficient polytopes are segments. Any feasible
vertex assignment gives objective zero, but three distinct interior design
points give a feasible intersection point with positive first coordinate.
The general fiber and polar identities apply to singular maps as well.
-/

open Set

namespace OMA.S_mo_214496

abbrev Point := ℝ × ℝ

noncomputable def first (a b c : Point) (t : ℝ) : Point :=
  (((1 + t) * a.1 + (1 - t) * b.1 + c.1) / 3,
   ((1 + t) * a.2 + (1 - t) * b.2 + c.2) / 3)

noncomputable def second (a b c : Point) (t : ℝ) : Point :=
  first a c b t

def inTriangle (a : Point) : Prop :=
  -1 ≤ a.1 ∧ -1 ≤ a.2 ∧ a.1 + a.2 ≤ 1

def vertex (i : Fin 3) : Point :=
  if i = 0 then (2, -1) else if i = 1 then (-1, 2) else (-1, -1)

theorem main :
    (∀ (i j k : Fin 3) (t₀ t s : ℝ),
      first (vertex i) (vertex j) (vertex k) t₀ = 0 →
      t₀ ∈ Icc (-1 : ℝ) 1 →
      first (vertex i) (vertex j) (vertex k) t =
        second (vertex i) (vertex j) (vertex k) s →
      first (vertex i) (vertex j) (vertex k) t = 0) ∧
    (first (vertex 0) (vertex 1) (vertex 2) 0 = 0 ∧
      second (vertex 0) (vertex 1) (vertex 2) 0 = 0) ∧
    (let a : Point := (1 / 2, 0)
     let b : Point := (-1 / 2, 0)
     let c : Point := (0, 0)
     a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
     inTriangle a ∧ inTriangle b ∧ inTriangle c ∧
     first a b c 0 = 0 ∧ second a b c 0 = 0 ∧
     (1 / 2 : ℝ) ∈ Icc (-1 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (-1 : ℝ) 1 ∧
     first a b c (1 / 2) = second a b c 1 ∧ 0 < (first a b c (1 / 2)).1) ∧
    (∀ {α β : Type} (T : α → β) (P Q : Set α) (x : β),
      x ∈ T '' P ∩ T '' Q ↔
        ∃ p ∈ P, ∃ q ∈ Q, T p = T q ∧ T p = x) ∧
    (∀ {α β : Type} (T : α → β), Function.Injective T → ∀ P Q : Set α,
      T '' (P ∩ Q) = T '' P ∩ T '' Q) ∧
    (∀ {V W : Type} [AddCommMonoid V] [Module ℝ V]
      [AddCommMonoid W] [Module ℝ W] (T : V →ₗ[ℝ] W)
      (P : Set V) (y : W →ₗ[ℝ] ℝ),
      (∀ w ∈ T '' P, y w ≤ 1) ↔ (∀ p ∈ P, (y.comp T) p ≤ 1)) := by
  sorry


end OMA.S_mo_214496
