import Mathlib

/-! Source: https://mathoverflow.net/questions/421897 -/

namespace OMA.S_mo_421897

open Finset

/-- The number of entries strictly between two values in the permutation. -/
def gap {n : ℕ} (p : Equiv.Perm (Fin n)) (a b : Fin n) : ℕ :=
  max (p.symm a).val (p.symm b).val - min (p.symm a).val (p.symm b).val - 1

def pairs (n : ℕ) : Finset (Fin n × Fin n) :=
  univ.filter (fun ab => ab.1 ≠ ab.2)

def covers {n : ℕ} (k : ℕ) (S : Finset (Equiv.Perm (Fin n))) : Prop :=
  ∀ ab ∈ pairs n, ∃ p ∈ S, gap p ab.1 ab.2 ≤ k

/-- Permutations that fail every distance constraint in a given set of pairs. -/
noncomputable def avoiding {n : ℕ} (k : ℕ) (T : Finset (Fin n × Fin n)) :
    Finset (Equiv.Perm (Fin n)) := by
  classical
  exact univ.filter (fun p => ∀ ab ∈ T, k < gap p ab.1 ab.2)

/-- Inclusion-exclusion formula for the number of covers of a given cardinality.
The requested minimum is the first cardinality at which this count is positive. -/
noncomputable def coverCount (n k r : ℕ) : ℤ :=
  ∑ T ∈ (pairs n).powerset, (-1 : ℤ) ^ T.card * ((avoiding k T).card.choose r : ℤ)

theorem main : ∀ n k r : ℕ,
    (0 < coverCount n k r) ↔
      ∃ S : Finset (Equiv.Perm (Fin n)), S.card = r ∧ covers k S := by sorry

end OMA.S_mo_421897
