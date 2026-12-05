import Mathlib

namespace OMA.S_mo_485351

open scoped ENNReal

abbrev Network (m n : ℕ) := Fin m → Fin n → ℕ

def statistics {m n : ℕ} (w : Network m n) :=
  ((fun i => ((Finset.univ.filter (fun j => w i j ≠ 0)).card, ∑ j, w i j)),
   (fun j => ((Finset.univ.filter (fun i => w i j ≠ 0)).card, ∑ i, w i j)))

theorem main : ∀ (m n : ℕ) (w : Network m n),
    ∃ (s : Finset (Network m n)) (P : PMF (Network m n)),
      (∀ v, v ∈ s ↔ statistics v = statistics w) ∧
      (∀ v ∈ s, P v = (s.card : ℝ≥0∞)⁻¹) ∧
      (∀ v ∉ s, P v = 0) := by
  sorry

end OMA.S_mo_485351
