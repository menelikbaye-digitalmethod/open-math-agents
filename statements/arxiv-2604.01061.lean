import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_2604_01061

def affineForm {d n : ℕ} (normal : Fin n → Fin d → ℝ) (offset : Fin n → ℝ)
    (i : Fin n) (x : Fin d → ℝ) : ℝ :=
  (∑ j, normal i j * x j) - offset i

def GeneralPosition {d n : ℕ} (normal : Fin n → Fin d → ℝ) (offset : Fin n → ℝ) : Prop :=
  (∀ I : Finset (Fin n), I.card ≤ d →
    LinearIndependent ℝ (fun i : {i : Fin n // i ∈ I} => normal i.val)) ∧
  (∀ I : Finset (Fin n), I.card = d + 1 →
    ¬ ∃ x : Fin d → ℝ, ∀ i ∈ I, affineForm normal offset i x = 0)

noncomputable def chambers {d n : ℕ} (normal : Fin n → Fin d → ℝ) (offset : Fin n → ℝ) :
    Finset (Fin n → Bool) := by
  classical
  exact Finset.univ.filter fun signs =>
    ∃ x : Fin d → ℝ, ∀ i : Fin n,
      if signs i then 0 < affineForm normal offset i x
      else affineForm normal offset i x < 0

noncomputable def boundaryCard {n : ℕ} (allChambers selected : Finset (Fin n → Bool)) : ℕ := by
  classical
  exact ((selected ×ˢ (allChambers \ selected)).filter fun pair =>
    ∃! i : Fin n, pair.1 i ≠ pair.2 i).card

noncomputable def realChoose (x : ℝ) (i : ℕ) : ℝ :=
  (∏ j ∈ Finset.range i, (x - (j : ℝ))) / (Nat.factorial i : ℝ)

noncomputable def binomialSum (x : ℝ) (r : ℕ) : ℝ :=
  ∑ i ∈ Finset.range r, realChoose x i

/-- Conjecture 1 on the edge boundary of a subset of arrangement chambers. -/
theorem main :
    ∀ (d n : ℕ), 1 ≤ d →
      ∀ (normal : Fin n → Fin d → ℝ) (offset : Fin n → ℝ),
        GeneralPosition normal offset →
        ∀ selected : Finset (Fin n → Bool), selected ⊆ chambers normal offset →
          2 * selected.card ≤ (chambers normal offset).card →
          ∀ k : ℝ, (d : ℝ) - 1 ≤ k →
            (selected.card : ℝ) = binomialSum k (d + 1) →
            binomialSum k d ≤ (boundaryCard (chambers normal offset) selected : ℝ) := by
  sorry

end OMA.S_arxiv_2604_01061
