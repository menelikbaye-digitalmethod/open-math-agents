import Mathlib.Algebra.Group.Submonoid.Operations
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Data.Finset.Basic

/-!
Two characterizations for https://mathoverflow.net/questions/438314.
A multiset is a finitely supported vector of natural-number multiplicities.
An additive grading fixes the number of entries used to represent each element.
The first test uses only sums and inequalities visible in a finite set.
The second tests whole finitely generated submonoids with the same grading.
-/

namespace OMA.S_mo_438314

universe u

variable (M : Type u) [AddMonoid M]

def EmbedsInFree : Prop :=
  ∃ (A : Type u) (f : M →+ Multiset A), Function.Injective f

def FiniteTests (d : M →+ ℕ) : Prop :=
  ∀ S : Finset M, ∃ v : M → Multiset ℕ,
    (∀ x, (v x).card = d x) ∧
    (∀ x ∈ S, ∀ y ∈ S, x + y ∈ S → v (x + y) = v x + v y) ∧
    (∀ x ∈ S, ∀ y ∈ S, v x = v y → x = y)

def SubmonoidTests (d : M →+ ℕ) : Prop :=
  ∀ S : Finset M,
    ∃ f : AddSubmonoid.closure (S : Set M) →+ Multiset ℕ,
      Function.Injective f ∧ ∀ x, (f x).card = d x

theorem main : ∀ (M : Type u) [AddMonoid M],
    (EmbedsInFree M ↔ ∃ d : M →+ ℕ, FiniteTests M d) ∧
    (EmbedsInFree M ↔ ∃ d : M →+ ℕ, SubmonoidTests M d) := by
  sorry

end OMA.S_mo_438314
