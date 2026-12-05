import Mathlib

/-!
# Algorithm for finding the fewest cartesian products to partition a set of points

Source: https://mathoverflow.net/questions/227120
Credit: @marcusbuffett

Enumerate the nonempty Cartesian products from the two finite axes.
Filter their families by exact coverage, with pairwise disjointness
required for a partition. Minimize the family size over the survivors.
The same computation handles a Boolean function via its true entries.
-/

namespace OMA.S_mo_227120

def rectangles {A B : Type*} [DecidableEq A] [DecidableEq B]
    (points : Finset (A × B)) : Finset (Finset (A × B)) :=
  ((points.image Prod.fst).powerset ×ˢ (points.image Prod.snd).powerset).image
    (fun (a, b) => a ×ˢ b) |>.filter (fun r => r.Nonempty ∧ r ⊆ points)

def feasible {A B : Type*} [DecidableEq A] [DecidableEq B]
    (points : Finset (A × B)) (partition : Bool)
    (family : Finset (Finset (A × B))) : Prop :=
  family.biUnion id = points ∧
    (partition = true → ∀ r ∈ family, ∀ s ∈ family, r ≠ s → Disjoint r s)

instance {A B : Type*} [DecidableEq A] [DecidableEq B]
    (points : Finset (A × B)) (partition : Bool)
    (family : Finset (Finset (A × B))) : Decidable (feasible points partition family) :=
  inferInstanceAs (Decidable (_ ∧ (_ → ∀ r ∈ family, ∀ s ∈ family, _ → Disjoint r s)))

def sizes {A B : Type*} [DecidableEq A] [DecidableEq B]
    (points : Finset (A × B)) (partition : Bool) : Finset ℕ :=
  ((rectangles points).powerset.filter (feasible points partition)).image Finset.card

def minimum {A B : Type*} [DecidableEq A] [DecidableEq B]
    (points : Finset (A × B)) (partition : Bool) : ℕ :=
  if h : (sizes points partition).Nonempty then (sizes points partition).min' h else 0

theorem main : ∀ {A B : Type*} [DecidableEq A] [DecidableEq B]
    (points : Finset (A × B)) (partition : Bool),
    (∃ family ⊆ rectangles points, feasible points partition family ∧
      family.card = minimum points partition) ∧
    ∀ family : Finset (Finset (A × B)),
      (∀ r ∈ family, r.Nonempty ∧ ∃ a : Finset A, ∃ b : Finset B, r = a ×ˢ b) →
      feasible points partition family → minimum points partition ≤ family.card := by
  sorry

end OMA.S_mo_227120
