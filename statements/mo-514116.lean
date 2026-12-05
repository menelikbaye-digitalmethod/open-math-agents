import Mathlib

/-! # When is the intersection of multicurve stabilizers in the mapping class group trivial?
https://mathoverflow.net/questions/514116

A criterion on the curve-complex action: use distinct intersection-number sums into the opposite simplex to mark the components of each multicurve, then require the marked union to generate the vertices by unique common disjointness (rigid expansion). The conclusion is the kernel of the vertex action, hence trivial for a faithful curve action and just the hyperelliptic subgroup when that is the kernel. The action is presented by its vertices, disjointness relation, and geometric intersection numbers. -/
namespace OMA.S_mo_514116

inductive Marked {V : Type*} (D : V → V → Prop) (C : Set V) : V → Prop
| seed {v} : v ∈ C → Marked D C v
| expand (F : Finset V) {v} : (∀ w ∈ F, Marked D C w) → (∀ x, (∀ w ∈ F, D x w) ↔ x = v) → Marked D C v

open scoped Pointwise

theorem main : ∀ {G V : Type*} [Group G] [MulAction G V]
    (I : V → V → ℕ) (D : V → V → Prop),
    (∀ (g : G) x y, I (g • x) (g • y) = I x y) →
    (∀ (g : G) x y, D (g • x) (g • y) ↔ D x y) →
    ∀ (A B : Finset V),
    Set.InjOn (fun x => ∑ y ∈ B, I x y) (A : Set V) →
    Set.InjOn (fun x => ∑ y ∈ A, I x y) (B : Set V) →
    (∀ v, Marked D ((A : Set V) ∪ (B : Set V)) v) →
    MulAction.stabilizer G (A : Set V) ⊓ MulAction.stabilizer G (B : Set V) = (MulAction.toPermHom G V).ker := by sorry
end OMA.S_mo_514116
