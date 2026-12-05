import Mathlib

/-!
# Number of maximal chains in Bruhat order

Source: https://mathoverflow.net/questions/184948
Credit: @marcusbuffett
-/

namespace OMA.S_mo_184948

open scoped BigOperators

def inversions {n : ℕ} (w : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter
    (fun p => p.1 < p.2 ∧ w p.2 < w p.1)).card

def covers {n : ℕ} (u v : Equiv.Perm (Fin n)) : Prop :=
  (∃ i j : Fin n, i ≠ j ∧ v = u * Equiv.swap i j) ∧
    inversions v = inversions u + 1

noncomputable def coverGraph (n : ℕ) : SimpleGraph (Equiv.Perm (Fin n)) where
  Adj u v := covers u v ∨ covers v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u => by
    rintro (h | h) <;> have := h.2 <;> omega⟩

def ascends {n : ℕ} {u v : Equiv.Perm (Fin n)} :
    (coverGraph n).Walk u v → Prop
  | .nil => True
  | .cons (u := a) (v := b) _ p => covers a b ∧ ascends p

/-- A maximal chain in the interval from u to v follows ascending strong Bruhat
covers. Its count is an entry of a power of the undirected cover matrix. -/
theorem main :
    ∀ (n : ℕ) (u v : Equiv.Perm (Fin n)), inversions u ≤ inversions v →
      letI : DecidableRel (coverGraph n).Adj := Classical.decRel _
      Nat.card {p : (coverGraph n).Walk u v // ascends p} =
        ((coverGraph n).adjMatrix ℕ ^ (inversions v - inversions u)) u v := by
  sorry

end OMA.S_mo_184948
