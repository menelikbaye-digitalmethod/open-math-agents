import Mathlib

/-!
# Simple graphs of finite abstract polytopes

Source: https://mathoverflow.net/questions/485811
Credit: @romechenko

An abstract polytope here is a bounded graded poset with the diamond
condition and connected flag graphs in all sections. The skeleton realizes
each edge as a unique rank-one face. Rank-three realizations are described
by their polygonal face cycles and their vertex links.
-/

namespace OMA.S_mo_485811

universe u

def IsSectionChain {P : Type*} [PartialOrder P] (a b : P) (C : Set P) : Prop :=
  C ⊆ {x | a < x ∧ x < b} ∧ IsChain (· ≤ ·) C

def IsSectionFlag {P : Type*} [PartialOrder P] (a b : P) (C : Set P) : Prop :=
  IsSectionChain a b C ∧
  ∀ D : Set P, IsSectionChain a b D → C ⊆ D → D = C

def AdjacentFlags {P : Type*} (C D : Set P) : Prop :=
  Nat.card {x : P // x ∈ C ∧ x ∉ D} = 1 ∧
  Nat.card {x : P // x ∈ D ∧ x ∉ C} = 1

/-- Ranks are shifted by one, so the bottom has rank zero and vertices have rank one. -/
def IsAbstractPolytope {P : Type*} [PartialOrder P] [OrderBot P] [OrderTop P]
    (r : P → ℕ) (d : ℕ) : Prop :=
  r ⊥ = 0 ∧ r ⊤ = d + 1 ∧ StrictMono r ∧
  (∀ a b : P, a ⋖ b → r b = r a + 1) ∧
  (∀ a b : P, a ≤ b → r b = r a + 2 →
    Nat.card {x : P // a < x ∧ x < b} = 2) ∧
  ∀ a b : P, a ≤ b →
    ∀ C D : {F : Set P // IsSectionFlag a b F},
      Relation.ReflTransGen (fun E F : {F : Set P // IsSectionFlag a b F} =>
        AdjacentFlags E.val F.val) C D

def Realizes {V : Type u} (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ (P : Type u) (_ : Finite P) (order : PartialOrder P),
    letI := order
    ∃ (bot : OrderBot P) (top : OrderTop P),
      letI := bot
      letI := top
      ∃ (r : P → ℕ) (e : V ≃ {x : P // r x = 1}),
        IsAbstractPolytope r d ∧
        (∀ v w : V, G.Adj v w ↔ v ≠ w ∧
          ∃ f : P, r f = 2 ∧ (e v).val ≤ f ∧ (e w).val ≤ f) ∧
        (∀ f g : P, r f = 2 → r g = 2 →
          (∀ v : V, (e v).val ≤ f ↔ (e v).val ≤ g) → f = g)

def nextIndex {k : ℕ} (i : Fin k) : Fin k :=
  ⟨(i.val + 1) % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- A polygon uses a simple cycle of the proposed skeleton. -/
structure Polygon {V : Type*} (G : SimpleGraph V) where
  length : ℕ
  length_ge : 3 ≤ length
  vertex : Fin length ↪ V
  edge : ∀ i : Fin length, G.Adj (vertex i) (vertex (nextIndex i))

def UsesEdge {V : Type*} {G : SimpleGraph V} (F : Polygon G) (x y : V) : Prop :=
  ∃ i : Fin F.length,
    (F.vertex i = x ∧ F.vertex (nextIndex i) = y) ∨
    (F.vertex i = y ∧ F.vertex (nextIndex i) = x)

def HasPolygonData {V : Type*} (G : SimpleGraph V) : Prop :=
  G.Connected ∧
  ∃ (k : ℕ) (F : Fin k → Polygon G), 0 < k ∧
    (∀ x y : V, G.Adj x y → Nat.card {i : Fin k // UsesEdge (F i) x y} = 2) ∧
    ∀ x : V, ∀ a b : {v : V // G.Adj x v},
      Relation.ReflTransGen (fun v w : {v : V // G.Adj x v} =>
        v ≠ w ∧ ∃ i : Fin k, UsesEdge (F i) x v.val ∧ UsesEdge (F i) x w.val) a b

/-- In rank at least two the simple skeleton stays connected after deleting
any vertex. In rank three, polygonal face data characterize the skeletons. -/
theorem main :
    ∀ {V : Type u} [Finite V] (G : SimpleGraph V),
      (∀ d : ℕ, 2 ≤ d → Realizes G d →
        3 ≤ Nat.card V ∧ G.Connected ∧
        ∀ v : V, (G.induce {w | w ≠ v}).Connected) ∧
      (Realizes G 3 ↔ HasPolygonData G) := by
  sorry

end OMA.S_mo_485811
