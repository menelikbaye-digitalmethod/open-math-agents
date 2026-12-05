import Mathlib

/-! # Known Methods for "Mutexing" Antiparallel Arcs in Graphs
Source: https://mathoverflow.net/questions/300026

Two different history-state constructions. Recording used ordered pairs
implements exactly the arc mutex, not a ban on revisiting vertices. Recording
visited vertices instead solves the shortest *simple* path problem, even when
there are longer negative cycles. Neither construction claims polynomial size.
-/
namespace OMA.S_mo_300026

inductive LabelWalk {X E : Type*} (step : X → E → X → Prop) : X → List E → X → Prop
  | nil (x) : LabelWalk step x [] x
  | cons {x y z e es} : step x e y → LabelWalk step y es z → LabelWalk step x (e :: es) z

def Arc {V : Type*} (A : V → V → Prop) (x : V) (e : V × V) (y : V) : Prop :=
  e = (x,y) ∧ A x y

def Locked {V : Type*} [DecidableEq V] (A : V → V → Prop)
    (x : V × Finset (V × V)) (e : V × V) (y : V × Finset (V × V)) : Prop :=
  Arc A x.1 e y.1 ∧ e.swap ∉ x.2 ∧ y.2 = insert e x.2

def Walk {V : Type*} (A : V → V → Prop) : V → List V → V → Prop
  | x, [], t => x = t
  | x, y::ys, t => A x y ∧ Walk A y ys t

def cost {V : Type*} (w : V → V → ℝ) : V → List V → ℝ
  | _, [] => 0
  | x, y::ys => w x y + cost w y ys

def search {V : Type*} [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A]
    (t : V) : ℕ → V → Finset V → Finset (List V)
  | 0, x, _ => if x = t then {[]} else ∅
  | n+1, x, s => (if x = t then {[]} else ∅) ∪
      ((Finset.univ.filter (fun y => A x y ∧ y ∉ s)).biUnion fun y =>
        (search A t n y (insert y s)).image (List.cons y))

theorem main : ∀ (V : Type*) [Fintype V] [DecidableEq V] (A : V → V → Prop) [DecidableRel A],
    Symmetric A → ∀ w : V → V → ℝ, (∀ x y, w x y = w y x) →
    (∀ x y es, (∃ h, LabelWalk (Locked A) (x,∅) es (y,h)) ↔
      LabelWalk (Arc A) x es y ∧ es.Pairwise (fun e f => e.swap ≠ f)) ∧
    (∀ x y, x ≠ y → A x y → w x y < 0 → Walk A x [y,x] x ∧ cost w x [y,x] < 0 ∧
      ∀ b : ℝ, ∃ l, Walk A x l y ∧ cost w x l < b) ∧
    ∀ x t, let paths := search A t (Fintype.card V) x {x}
           (∀ l, l ∈ paths ↔ Walk A x l t ∧ (x::l).Nodup) ∧
           ((∃ l, Walk A x l t ∧ (x::l).Nodup) → ∃ best ∈ paths,
             ∀ l, Walk A x l t → (x::l).Nodup → cost w x best ≤ cost w x l) := by sorry

end OMA.S_mo_300026
