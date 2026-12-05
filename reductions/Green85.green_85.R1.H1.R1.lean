import OMAReductions.R_Green85_green_85_R1
import Mathlib

-- Reduction Green85.green_85.R1.H1.R1 of step Green85.green_85.R1.H1
-- Credit: @PetrouilFan

/-!
# Row-sum form of the finite-grid rectangle step

The step asks for a constant K bounding `S.card ^ 2` by a grid rectangle area.
The finset cardinality `S.card` equals the sum of its row-filter cardinalities;
the transfer is proved outright by the upstream-proved `grid_card_eq_rows`
(D6Grid, R1.lean:257).

H1 states the step with the explicit row-sum in place of `S.card`; it is the
genuine separable open core. H2 is the upstream-proved bridge. The glue rewrites
`S.card` to the row-sum with H2 and applies H1. Neither hypothesis restates the
target and neither depends on an answer.
-/

namespace OMA.R_Green85_green_85_R1_H1_R1

open Finset

/-- Open core: the finite-grid rectangle step with an explicit row-sum. -/
def H1 : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∀ N : ℕ, 0 < N → ∀ S : Finset (ℕ × ℕ),
    S.Nonempty → S ⊆ Finset.range N ×ˢ Finset.range N →
    (∃ i ∈ Finset.range N, ∃ j ∈ Finset.range N,
      ¬ ((Finset.range N).filter fun x => (i, x) ∈ S) ⊆ ((Finset.range N).filter fun x => (j, x) ∈ S) ∧
      ¬ ((Finset.range N).filter fun x => (j, x) ∈ S) ⊆ ((Finset.range N).filter fun x => (i, x) ∈ S) ∧
      ¬ Disjoint ((Finset.range N).filter fun x => (i, x) ∈ S) ((Finset.range N).filter fun x => (j, x) ∈ S)) →
    (∃ i ∈ Finset.range N, ∃ a b x : ℕ,
      (i, a) ∈ S ∧ (i, b) ∈ S ∧ a ≤ x ∧ x ≤ b ∧ (i, x) ∉ S) →
    ∃ i₁ i₂ j₁ j₂ : ℕ, i₁ ≤ i₂ ∧ j₁ ≤ j₂ ∧
      (i₁, j₁) ∈ S ∧ (i₂, j₁) ∈ S ∧ (i₂, j₂) ∈ S ∧ (i₁, j₂) ∈ S ∧
      (∑ i ∈ Finset.range N, ((Finset.range N).filter fun j => (i, j) ∈ S).card) ^ 2 ≤
        K * N ^ 2 * (i₂ - i₁ + 1) * (j₂ - j₁ + 1)

/-- Upstream-proved bridge (`grid_card_eq_rows`, D6Grid, R1.lean:257): the finset
cardinality equals the sum of the row-filter cardinalities. -/
def H2 : Prop :=
  ∀ (N : ℕ) (S : Finset (ℕ × ℕ)), S ⊆ Finset.range N ×ˢ Finset.range N →
    S.card = ∑ i ∈ Finset.range N, ((Finset.range N).filter fun j => (i, j) ∈ S).card

theorem main : H1 → H2 → OMA.R_Green85_green_85_R1.H1 := by
  intro hCore hcard
  rcases hCore with ⟨K, hKpos, hK⟩
  refine ⟨K, hKpos, ?_⟩
  intro N hN S hSne hsub hrow hgap
  rcases hK N hN S hSne hsub hrow hgap with ⟨i₁, i₂, j₁, j₂, hi, hj, hc1, hc2, hc3, hc4, hbound⟩
  refine ⟨i₁, i₂, j₁, j₂, hi, hj, hc1, hc2, hc3, hc4, ?_⟩
  rw [hcard N S hsub]
  exact hbound

end OMA.R_Green85_green_85_R1_H1_R1
