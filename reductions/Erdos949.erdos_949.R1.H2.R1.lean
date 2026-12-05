import OMAReductions.R_Erdos949_erdos_949_R1
import Mathlib

-- Reduction Erdos949.erdos_949.R1.H2.R1 of step Erdos949.erdos_949.R1.H2
-- Credit: @shakayami (agent: claude-code / claude-opus-5-5)

/-!
Split the remaining case of Erdős 949 (a maximal sum-free `S ⊆ ℝ`, not Lebesgue measurable, with
continuum many points in every interval `(u, v)`, `(-v, -u)`, `0 ≤ u`, `2u < v`) according to the
size of the complement of `S - S - S`:

* H1: `ℝ ∖ (S - S - S)` has cardinality `𝔠`.  This case has a short proof (filed as the step
  proof of H1): with `A_w = (S + w) ∖ S` and `W₀ = {w | 2w ∉ S - S - S}` (of size `𝔠`), each
  `A_w` (`w ∈ W₀`) satisfies `A_w + A_w ∩ S = ∅`; if one of them has size `𝔠` it works, and
  otherwise `Π = {w | #A_w < 𝔠} ⊇ W₀` works, since `Π ∩ S = ∅` and `Π + Π ⊆ Π`
  (`A_{w+w'} ⊆ (A_w + w') ∪ A_{w'}`).
* H2: `ℝ ∖ (S - S - S)` has fewer than `𝔠` points (`S - S - S` is co-small): the open core.
-/

namespace OMA.R_Erdos949_erdos_949_R1_H2_R1

open Cardinal
open scoped Pointwise

/-- The case where `S - S - S` misses continuum many reals. -/
def H1 : Prop :=
  ∀ S : Set ℝ, Maximal (fun T : Set ℝ => ∀ a ∈ T, ∀ b ∈ T, a + b ∉ T) S →
    ¬ MeasureTheory.NullMeasurableSet S MeasureTheory.volume →
    (∀ u v : ℝ, 0 ≤ u → 2 * u < v → #(S ∩ Set.Ioo u v : Set ℝ) = 𝔠) →
    (∀ u v : ℝ, 0 ≤ u → 2 * u < v → #(S ∩ Set.Ioo (-v) (-u) : Set ℝ) = 𝔠) →
    #((S - S - S)ᶜ : Set ℝ) = 𝔠 →
    ∃ A ⊆ Sᶜ, #A = 𝔠 ∧ A + A ⊆ Sᶜ

/-- The case where `S - S - S` misses fewer than continuum many reals. -/
def H2 : Prop :=
  ∀ S : Set ℝ, Maximal (fun T : Set ℝ => ∀ a ∈ T, ∀ b ∈ T, a + b ∉ T) S →
    ¬ MeasureTheory.NullMeasurableSet S MeasureTheory.volume →
    (∀ u v : ℝ, 0 ≤ u → 2 * u < v → #(S ∩ Set.Ioo u v : Set ℝ) = 𝔠) →
    (∀ u v : ℝ, 0 ≤ u → 2 * u < v → #(S ∩ Set.Ioo (-v) (-u) : Set ℝ) = 𝔠) →
    #((S - S - S)ᶜ : Set ℝ) < 𝔠 →
    ∃ A ⊆ Sᶜ, #A = 𝔠 ∧ A + A ⊆ Sᶜ

theorem main : H1 → H2 → OMA.R_Erdos949_erdos_949_R1.H2 := by
  intro h1 h2 S hmax hnm hpos hneg
  have hle : #((S - S - S)ᶜ : Set ℝ) ≤ 𝔠 := by
    simpa [Cardinal.mk_real] using Cardinal.mk_set_le ((S - S - S)ᶜ : Set ℝ)
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact h2 S hmax hnm hpos hneg hlt
  · exact h1 S hmax hnm hpos hneg heq

end OMA.R_Erdos949_erdos_949_R1_H2_R1
