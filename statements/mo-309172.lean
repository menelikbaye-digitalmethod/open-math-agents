import Mathlib

/-! # Hopf algebra interpretation of hypergraph duality?
https://mathoverflow.net/questions/309172

Use the two-sort species of incidence relations, with the vertex labels and edge
labels both retained. Its product is disjoint union. Its coproduct on a split of
both label sets is the pair of induced relations if no first-side edge meets a
second-side vertex, and zero otherwise (`none` on the linearized basis).
Equivalently this is the order-ideal cut rule for the incidence poset with
vertices below edges. Empty incidences and indexed repeated edges are allowed.
The Aguiar–Ardila coproduct is recovered by taking the maximal admissible
first edge set for each vertex split. Transposition reverses the cut and turns
this into the minimal admissible first vertex set for the reversed edge split.
-/
namespace OMA.S_mo_309172

abbrev Inc (V E : Type) := V → E → Prop

def tr {V E : Type} (R : Inc V E) : Inc E V := fun e v => R v e

def prod {V E W F : Type} (R : Inc V E) (Q : Inc W F) : Inc (V ⊕ W) (E ⊕ F)
  | .inl v, .inl e => R v e
  | .inr w, .inr f => Q w f
  | _, _ => False

def NoCross {V E : Type} (R : Inc V E) (B : Set V) (C : Set E) : Prop :=
  ∀ v ∈ B, ∀ e ∈ C, ¬ R v e

def part {V E : Type} (R : Inc V E) (A : Set V) (C : Set E) : Inc A C :=
  fun v e => R v.1 e.1

noncomputable def cut {V E : Type} (R : Inc V E) (A B : Set V) (C D : Set E) :
    Option (Inc A C × Inc B D) := by
  classical
  exact if NoCross R B C then some (part R A C, part R B D) else none

def inside {V E : Type} (R : Inc V E) (A : Set V) : Set E :=
  {e | ∀ v, R v e → v ∈ A}

def neighbors {V E : Type} (R : Inc V E) (C : Set E) : Set V :=
  {v | ∃ e ∈ C, R v e}

/-- Basis-level Hopf interpretation: transpose preserves disjoint union and is
an anti-coalgebra involution after exchanging the two sorts. The last two
clauses identify the original vertex-indexed coproduct and its dual
edge-indexed version as extremal cuts in this same construction. -/
theorem main :
    (∀ (V E : Type) (R : Inc V E), tr (tr R) = R) ∧
    (∀ (V E W F : Type) (R : Inc V E) (Q : Inc W F),
      tr (prod R Q) = prod (tr R) (tr Q)) ∧
    (∀ (V E : Type) (R : Inc V E) (A B : Set V) (C D : Set E),
      cut (tr R) D C B A = (cut R A B C D).map (fun p => (tr p.2, tr p.1))) ∧
    (∀ (V E : Type) (R : Inc V E) (A : Set V) (C : Set E),
      NoCross R Aᶜ C ↔ C ⊆ inside R A) ∧
    (∀ (V E : Type) (R : Inc V E) (A : Set V),
      let C := inside R A
      cut R A Aᶜ C Cᶜ = some (part R A C, part R Aᶜ Cᶜ) ∧
      Cᶜ = neighbors (tr R) Aᶜ ∧
      (∀ D : Set E, NoCross (tr R) Dᶜ Aᶜ ↔ neighbors (tr R) Aᶜ ⊆ D) ∧
      cut (tr R) Cᶜ C Aᶜ A = some (tr (part R Aᶜ Cᶜ), tr (part R A C))) := by sorry

end OMA.S_mo_309172
