import Mathlib

/-!
# Is it possible that all ultrafilters are determined by the meet-semilattice of sub-ultrapowers?

Source: https://mathoverflow.net/questions/194133
Credit: @bry789123-star

The post fixes a filter Z on a set X, the partitions of X with the meet
P ∧ Q = {R ∩ S | R ∈ P, S ∈ Q} \ {∅}, and the relation P ≃_Z Q iff for some S ∈ Z,
{S ∩ R | R ∈ P} \ {∅} = {S ∩ R | R ∈ Q} \ {∅}; it states that ≃_Z is a congruence on the
meet-semilattice of partitions. We state that claim: on partitions (standard definition
`Setoid.IsPartition`), ≃_Z is reflexive, symmetric, transitive, and compatible with the meet.
The post's actual question (whether ultrafilters are determined by the quotient semilattice)
is not stated here.
-/

namespace OMA.S_mo_194133

/-- The meet of two families of sets: all nonempty intersections `R ∩ S` with `R ∈ P`, `S ∈ Q`. -/
def meet {X : Type} (P Q : Set (Set X)) : Set (Set X) :=
  {A | ∃ R ∈ P, ∃ S ∈ Q, A = R ∩ S} \ {∅}

/-- The trace `{S ∩ R | R ∈ P} \ {∅}` of a family `P` on a set `S`. -/
def trace {X : Type} (S : Set X) (P : Set (Set X)) : Set (Set X) :=
  {A | ∃ R ∈ P, A = S ∩ R} \ {∅}

/-- `P ≃_Z Q` iff `P` and `Q` have the same trace on some member of the filter `Z`. -/
def Rel {X : Type} (Z : Filter X) (P Q : Set (Set X)) : Prop :=
  ∃ S ∈ Z, trace S P = trace S Q

theorem main : ∀ (X : Type) (Z : Filter X),
    (∀ P : Set (Set X), Setoid.IsPartition P → Rel Z P P) ∧
    (∀ P Q : Set (Set X), Setoid.IsPartition P → Setoid.IsPartition Q →
      Rel Z P Q → Rel Z Q P) ∧
    (∀ P Q R : Set (Set X), Setoid.IsPartition P → Setoid.IsPartition Q →
      Setoid.IsPartition R → Rel Z P Q → Rel Z Q R → Rel Z P R) ∧
    (∀ P Q P' Q' : Set (Set X), Setoid.IsPartition P → Setoid.IsPartition Q →
      Setoid.IsPartition P' → Setoid.IsPartition Q' →
      Rel Z P Q → Rel Z P' Q' → Rel Z (meet P P') (meet Q Q')) := by
  sorry

end OMA.S_mo_194133
