import Mathlib

namespace OMA.S_mo_144528

open Finset Polynomial

abbrev Edge (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

def graph {n : ℕ} (A : Finset (Edge n)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun v w => ∃ e ∈ A, e.val = (v,w)

noncomputable def trees (n : ℕ) : Finset (Finset (Edge n)) := by
  classical
  exact univ.filter fun T => (graph T).IsTree

noncomputable def count {n : ℕ} (A : Finset (Edge n)) : ℕ :=
  ((trees n).filter (· ⊆ A)).card

noncomputable def enumerator (n : ℕ) : ℤ[X] :=
  ∑ F ∈ (trees n).powerset,
    C ((2 : ℤ) ^ (Fintype.card (Edge n) - (F.biUnion id).card)) * (X - 1) ^ F.card

theorem main : ∀ n k : ℕ, (∃ A : Finset (Edge n), count A = k) ↔
    0 < (enumerator n).coeff k := by
  sorry

end OMA.S_mo_144528
