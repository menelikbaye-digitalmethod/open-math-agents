import OMAReductions.R_Erdos104_erdos_104_R1_H1_R1
import Mathlib

-- Reduction Erdos104.erdos_104.R1.H1.R1.H1.R1 of step Erdos104.erdos_104.R1.H1.R1.H1
-- Credit: @PetrouilFan

/-!
# Filter-cardinality form of the well-spread localized step

The target hypothesis states the exact-three contact condition on a unit circle
`s` with the set-intersection cardinality `{p ∈ (Q : Set ℝ²) | p ∈ s}.ncard = 3`.
The imported parent reduction exports the upstream-proved bridge `contacts_card`
(Erdos104...R1.H1.R1.lean:54):

  (P.filter fun p => p ∈ s).card = {p ∈ (P : Set ℝ²) | p ∈ s}.ncard

`H1` restates the step with the circle-contact condition written in the finset
filter-cardinality form `(Q.filter fun p => p ∈ s).card = 3`; this is the genuine
separable open core and asks for no answer. `H2` is the upstream-proved bridge.
The glue converts the filter-form premise of `H1` into the set-form premise of
the target using `H2`, leaving the minimum-degree conclusion untouched. Neither
hypothesis restates the target and neither depends on an answer.
-/

namespace OMA.R_Erdos104_erdos_104_R1_H1_R1_H1_R1

open EuclideanGeometry Finset
open scoped EuclideanGeometry Classical

/-- Open core: the well-spread localized step written with finset filter cardinality. -/
def H1 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ N : ℕ, ∀ Q : Finset ℝ², N ≤ Q.card →
    (∀ p ∈ Q, 0 ≤ p 0 ∧ p 0 < 6 ∧ 0 ≤ p 1 ∧ p 1 < 6) →
    ∀ T : Finset (Sphere ℝ²),
      (∀ s ∈ T, s.radius = 1 ∧ (Q.filter fun p => p ∈ s).card = 3 ∧
        (∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → a ∈ s → b ∈ s → (1 / 2 : ℝ) ≤ dist a b ∧ dist a b ≠ 2)) →
      ¬ (∀ p ∈ Q, c * (Q.card : ℝ) ≤ ((T.filter (fun s => p ∈ s)).card : ℝ))

/-- Upstream-proved bridge (parent Erdos104...R1.H1.R1.lean:54 `contacts_card`):
filter cardinality equals the set-intersection ncard. -/
def H2 : Prop :=
  ∀ (P : Finset ℝ²) (s : Sphere ℝ²),
    (P.filter fun p => p ∈ s).card = {p ∈ (P : Set ℝ²) | p ∈ s}.ncard

theorem main : H1 → H2 → OMA.R_Erdos104_erdos_104_R1_H1_R1.H1 := by
  intro hOpen hBridge c hc
  obtain ⟨N, hN⟩ := hOpen c hc
  refine ⟨N, ?_⟩
  intro Q hNQ hbox T hT
  apply hN Q hNQ hbox T
  intro s hs
  rcases hT s hs with ⟨hrad, hncard, hpair⟩
  refine ⟨hrad, ?_, hpair⟩
  rw [hBridge Q s]
  exact hncard

end OMA.R_Erdos104_erdos_104_R1_H1_R1_H1_R1
