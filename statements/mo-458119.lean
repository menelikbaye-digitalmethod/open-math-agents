import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Minimum installed capacity on trees of cycles and bridges

Source: https://mathoverflow.net/questions/458119

Each edge has a nonnegative capacity limit. An installation pays one
unit per unit of installed capacity. Every nontrivial cut must carry
capacity at least k. On a cycle the cut conditions reduce to the sum of
every pair of distinct edge capacities. If its smallest capacity limit
is at least k/2, use k/2 everywhere. Otherwise saturate a smallest edge
and put k minus that limit on every other edge. A bridge needs k units.

Gluing two graphs at one vertex preserves exactly the two independent
sets of cut conditions. Thus the bridge and cycle rules give an exact
algorithm on connected cactus graphs with arbitrary upper bounds.
-/

namespace OMA.S_mo_458119

open scoped BigOperators

structure Network (V E : Type*) where
  start : E → V
  finish : E → V

def nontrivialCut {V : Type*} (q : V → Bool) : Prop :=
  ∃ a b, q a ≠ q b

noncomputable def cutValue {V E : Type*} [Fintype E]
    (g : Network V E) (x : E → ℝ) (q : V → Bool) : ℝ :=
  ∑ e, if q (g.start e) ≠ q (g.finish e) then x e else 0

def cutConnected {V E : Type*} [Fintype E]
    (g : Network V E) (k : ℝ) (x : E → ℝ) : Prop :=
  ∀ q, nontrivialCut q → k ≤ cutValue g x q

def installation {V E : Type*} [Fintype E]
    (g : Network V E) (k : ℝ) (cap x : E → ℝ) : Prop :=
  (∀ e, 0 ≤ x e ∧ x e ≤ cap e) ∧ cutConnected g k x

def cycle (n : ℕ) : Network (Fin (n+2)) (Fin (n+2)) :=
  ⟨id, fun i => i+1⟩

def bridge : Network (Option Unit) Unit :=
  ⟨fun _ => none, fun _ => some ()⟩

def leftVertex {A B : Type*} (v : Option A) : Option (A ⊕ B) :=
  v.map Sum.inl

def rightVertex {A B : Type*} (v : Option B) : Option (A ⊕ B) :=
  v.map Sum.inr

def glue {A B E F : Type*} (g : Network (Option A) E) (h : Network (Option B) F) :
    Network (Option (A ⊕ B)) (E ⊕ F) :=
  ⟨Sum.elim (leftVertex ∘ g.start) (rightVertex ∘ h.start),
   Sum.elim (leftVertex ∘ g.finish) (rightVertex ∘ h.finish)⟩

def relabel {V W E : Type*} (φ : V ≃ W) (g : Network V E) : Network W E :=
  ⟨φ ∘ g.start, φ ∘ g.finish⟩

def pairCuts {E : Type*} (k : ℝ) (x : E → ℝ) : Prop :=
  ∀ a b, a ≠ b → k ≤ x a + x b

noncomputable def allocateCycle {n : ℕ} (k : ℝ) (cap : Fin (n+2) → ℝ)
    (e : Fin (n+2)) : Fin (n+2) → ℝ :=
  fun i => if k/2 ≤ cap e then k/2 else if i = e then cap e else k-cap e

theorem main :
    (∀ (n : ℕ) (k : ℝ) (x : Fin (n+2) → ℝ), (∀ i, 0 ≤ x i) →
      (cutConnected (cycle n) k x ↔ pairCuts k x)) ∧
    (∀ {E : Type*} (k : ℝ) (cap : E → ℝ) (e f : E),
      e ≠ f → (∀ i, cap e ≤ cap i) → (∀ i, i ≠ e → cap f ≤ cap i) →
      (pairCuts k cap ↔ k ≤ cap e + cap f)) ∧
    (∀ (n : ℕ) (k : ℝ) (cap : Fin (n+2) → ℝ) (e : Fin (n+2)),
      0 ≤ k → (∀ i, 0 ≤ cap i) → (∀ i, cap e ≤ cap i) →
      ((∃ x, installation (cycle n) k cap x) ↔ pairCuts k cap) ∧
      (pairCuts k cap →
        installation (cycle n) k cap (allocateCycle k cap e) ∧
        (∑ i, allocateCycle k cap e i) =
          (if k/2 ≤ cap e then ((n : ℝ)+2)*(k/2) else cap e+((n : ℝ)+1)*(k-cap e)) ∧
        ∀ x, installation (cycle n) k cap x → (∑ i, allocateCycle k cap e i) ≤ ∑ i, x i)) ∧
    (∀ (k : ℝ) (cap x : Unit → ℝ),
      installation bridge k cap x ↔ 0 ≤ x () ∧ x () ≤ cap () ∧ k ≤ x ()) ∧
    (∀ {V W E : Type*} [Fintype E] (φ : V ≃ W) (g : Network V E)
      (k : ℝ) (cap x : E → ℝ),
      installation (relabel φ g) k cap x ↔ installation g k cap x) ∧
    (∀ {A B E F : Type*} [Fintype E] [Fintype F]
      (g : Network (Option A) E) (h : Network (Option B) F) (k : ℝ)
      (ca x : E → ℝ) (cb y : F → ℝ),
      (installation (glue g h) k (Sum.elim ca cb) (Sum.elim x y) ↔
        installation g k ca x ∧ installation h k cb y) ∧
      (∑ i : E ⊕ F, Sum.elim x y i) = (∑ e, x e) + ∑ f, y f) := by
  sorry

end OMA.S_mo_458119
