import OMAStatements.S_mo_173033
import Mathlib

open OMA.S_mo_173033

namespace OMA.P_mo_173033

def deletions {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : GraphProperty n) : Finset (Finset (Sym2 (Fin n))) :=
  G.edgeFinset.powerset.filter fun S => p (G.deleteEdges S) = false

def localCost {n : ℕ} (S : Finset (Sym2 (Fin n))) : ℕ :=
  Finset.univ.sup fun v : Fin n => (S.filter fun e => v ∈ e).card

def compute (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : GraphProperty n) : WithTop ℕ × WithTop ℕ :=
  ((deletions G p |>.image Finset.card).min, (deletions G p |>.image localCost).min)

lemma min_le_iff_exists {α : Type} [DecidableEq α]
    (T : Finset α) (cost : α → ℕ) (r : ℕ) :
    (T.image cost).min ≤ r ↔ ∃ S ∈ T, cost S ≤ r := by
  simp [Finset.min, Finset.inf_le_iff]

end OMA.P_mo_173033

open OMA.P_mo_173033

theorem OMA.solution : type_of% @OMA.S_mo_173033.main := by
  refine ⟨compute, ?_⟩
  intro n G _ p r
  constructor
  · change ((deletions G p).image Finset.card).min ≤ r ↔ _
    rw [min_le_iff_exists]
    simp only [deletions, Finset.mem_filter, Finset.mem_powerset, CanDestroy]
  · change ((deletions G p).image localCost).min ≤ r ↔ _
    rw [min_le_iff_exists]
    simp only [deletions, Finset.mem_filter, Finset.mem_powerset, CanDestroy, localCost,
      Finset.sup_le_iff, Finset.mem_univ, true_implies]

