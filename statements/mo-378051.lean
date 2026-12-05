import Mathlib

/-!
# Counting matchings in the middle levels of the Boolean lattice

Source: https://mathoverflow.net/questions/378051
Credit: @saphitv

A perfect matching pairs each `k`-subset of a `2k + 1` element ground set with a
unique containing `(k + 1)`-subset. We give a recursive enumeration for every `k`
and counts for `k = 0, 1, 2`, as the question asks for evaluations even in
specific cases. The recursion chooses a compatible upper subset for each lower
subset and removes it from the remaining pool.
-/

namespace OMA.S_mo_378051

/-- Ordered representatives of assignments from a list of left vertices to available right vertices. -/
def assignments {α β : Type} [DecidableEq β] (r : α → β → Prop) [DecidableRel r] :
    List α → Finset β → Finset (List β)
  | [], B => if B = ∅ then {[]} else ∅
  | a :: as, B => (B.filter (r a)).biUnion fun b =>
      (assignments r as (B.erase b)).image (List.cons b)

/-- All subsets of size `k`, in a fixed order. -/
def levelList (m k : ℕ) : List (Finset (Fin m)) :=
  (((List.finRange m).sublistsLen k).map List.toFinset).dedup

/-- The column choices of perfect matchings in the fixed order of the lower level. -/
def middleAssignments (k : ℕ) : Finset (List (Finset (Fin (2*k + 1)))) :=
  assignments (· ⊆ ·) (levelList (2*k + 1) k)
    ((Finset.univ : Finset (Fin (2*k + 1))).powersetCard (k + 1))

abbrev Level (m t : ℕ) := {S : Finset (Fin m) // S.card = t}

/-- A perfect matching is an inclusion-preserving bijection between the two levels. -/
abbrev Perfect (k : ℕ) :=
  {f : Level (2*k + 1) k ≃ Level (2*k + 1) (k + 1) // ∀ S, S.val ⊆ (f S).val}

theorem main :
    (∀ k : ℕ, Nat.card (Perfect k) = (middleAssignments k).card) ∧
    Nat.card (Perfect 0) = 1 ∧ Nat.card (Perfect 1) = 2 ∧ Nat.card (Perfect 2) = 60 := by
  sorry

end OMA.S_mo_378051
