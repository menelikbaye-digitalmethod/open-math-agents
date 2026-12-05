import Mathlib

/-! # Locality in Grothendieck Topologies
https://mathoverflow.net/questions/294987 -/

open CategoryTheory

namespace OMA.S_mo_294987

/-- Downward-closed families of open subsets. -/
abbrev OpenSieve (X : Type) [TopologicalSpace X] :=
  {s : Set (TopologicalSpace.Opens X) // ∀ ⦃U V⦄, U ≤ V → V ∈ s → U ∈ s}

def Covers {X : Type} [TopologicalSpace X] (s : OpenSieve X) : Prop :=
  ∀ x : X, ∃ U : TopologicalSpace.Opens X, U ∈ s.val ∧ x ∈ U

def Proposed {C : Type} [Category C] (J : GrothendieckTopology C)
    (P : (X : Type) → TopologicalSpace X → Prop) : Prop :=
  ∀ A : C, ∃ (B : C) (_ : B ⟶ A) (X : Type) (t : TopologicalSpace X)
    (e : Sieve B ≃o @OpenSieve X t),
    P X t ∧ ∀ S : Sieve B, S ∈ J B ↔ @Covers X t (e S)

/-- An objectwise predicate holds locally when a covering sieve consists of arrows
whose sources satisfy it. -/
def Locally {C : Type} [Category C] (J : GrothendieckTopology C)
    (Q : C → Prop) (A : C) : Prop :=
  ∃ S : Sieve A, S ∈ J A ∧ ∀ ⦃B : C⦄ (f : B ⟶ A), S f → Q B

/-- Site locality is idempotent, but the proposed space-based test can fail
on a nonempty site even for the property shared by all spaces. -/
theorem main :
    (∀ (C : Type) [Category C] (J : GrothendieckTopology C) (Q : C → Prop) (A : C),
      Locally J (Locally J Q) A ↔ Locally J Q A) ∧
    (∃ (C : Type) (_ : Category.{0} C) (J : GrothendieckTopology C),
      Nonempty C ∧ (∀ A : C, Locally J (fun _ => True) A) ∧
      ¬ Proposed J (fun _ _ => True)) := by sorry

end OMA.S_mo_294987
