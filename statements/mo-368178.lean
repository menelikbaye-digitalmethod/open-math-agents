import Mathlib

/-!
# Degree sequences after vertex removals

Source: https://mathoverflow.net/questions/368178
Credit: @marcusbuffett
-/

namespace OMA.S_mo_368178

open scoped BigOperators

def remainingDegree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (order : Equiv.Perm (Fin n)) (step position : Fin n) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter
    (fun j => step < j ∧ G.Adj (order position) (order j))).card

def greedy {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (order : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, i ≤ j →
    remainingDegree G order i j ≤ remainingDegree G order i i

/-- The sum of the k largest entries of the right profile must be no
greater than the corresponding sum of the left profile, for every k.
Equivalently, every k-element subset on the right has a k-element subset
on the left with at least as large a sum. The total is the edge count,
independent of the removal ordering. -/
def majorizes {n : ℕ} (a b : Fin n → ℕ) : Prop :=
  ∀ s : Finset (Fin n), ∃ t : Finset (Fin n),
    t.card = s.card ∧ (∑ i ∈ s, b i) ≤ ∑ i ∈ t, a i

/-- Does successive removal of a maximum-degree vertex always yield a
maximal removal profile in the majorization order? -/
theorem main :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (order : Equiv.Perm (Fin n)), greedy G order →
      ∀ other : Equiv.Perm (Fin n),
        majorizes (fun i => remainingDegree G other i i)
          (fun i => remainingDegree G order i i) →
        majorizes (fun i => remainingDegree G order i i)
          (fun i => remainingDegree G other i i) := by
  sorry

end OMA.S_mo_368178
