import Mathlib

open Filter
open scoped BigOperators

namespace OMA.S_arxiv_2212_04444

abbrev Configuration (N : ℕ) := Fin N → Fin 2 → ℝ

def UnitConfiguration {N : ℕ} (X : Configuration N) : Prop :=
  ∀ i : Fin N, ∑ c : Fin 2, X i c ^ 2 = 1

noncomputable def framePotential {N : ℕ} (p : ℝ) (X : Configuration N) : ℝ :=
  ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
    Real.rpow |∑ c : Fin 2, X i c * X j c| p

def repeatedAxes (k : ℕ) : Configuration (2 * k + 1) :=
  fun i c => if c = (if i.val ≤ k then 0 else 1) then 1 else 0

noncomputable def transition (k : ℕ) : ℝ :=
  sSup {p₀ : ℝ | ∀ p : ℝ, 0 < p → p < p₀ →
    ∀ X : Configuration (2 * k + 1),
      UnitConfiguration X → framePotential p (repeatedAxes k) ≤ framePotential p X}

/-- Conjecture 3.3 on the first transition exponents for odd planar frame sizes. -/
theorem main :
    MonotoneOn transition (Set.Ici 1) ∧ Tendsto transition atTop (nhds 2) := by
  sorry

end OMA.S_arxiv_2212_04444
