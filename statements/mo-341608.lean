import Mathlib

/-!
# Generalization of Menger's theorem to infinite graphs

Source: https://mathoverflow.net/questions/341608
Credit: @marcusbuffett
-/

namespace OMA.S_mo_341608

open scoped BigOperators

def routeVertices {V : Type} (a b : V) (m : Option V) : Set V :=
  {a, b} ∪ {v | m = some v}

def validRoute {V : Type} (edge : V → V → Prop) (A B : Set V) (a b : V) :
    Option V → Prop
  | none => edge a b
  | some m => m ∉ A ∧ m ∉ B ∧ edge a m ∧ edge m b

/-- A Hall criterion for vertex-disjoint paths covering the source set in a
digraph whose paths have at most three vertices. Supply distinct sinks
and finite lists of permissible middle vertices, with a private dummy
for a direct edge. The Hall inequalities on these lists suffice even
when the source set is infinite. -/
theorem main :
    ∀ {V : Type} (edge : V → V → Prop) (A B : Set V), Disjoint A B →
      ∀ (sink : A ↪ B) (choices : A → Finset (V ⊕ A)),
        (∀ a c, c ∈ choices a →
          match c with
          | .inl m => validRoute edge A B a (sink a) (some m)
          | .inr a' => a' = a ∧ validRoute edge A B a (sink a) none) →
        (letI : DecidableEq (V ⊕ A) := Classical.decEq _
         ∀ s : Finset A, s.card ≤ (s.biUnion choices).card) →
        ∃ mid : A → Option V,
          (∀ a : A, validRoute edge A B a (sink a) (mid a)) ∧
          Pairwise (fun a b : A =>
            Disjoint (routeVertices (a : V) (sink a : V) (mid a))
              (routeVertices (b : V) (sink b : V) (mid b))) := by
  sorry

end OMA.S_mo_341608
