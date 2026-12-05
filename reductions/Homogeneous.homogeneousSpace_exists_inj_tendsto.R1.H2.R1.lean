/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import OMAReductions.R_Homogeneous_homogeneousSpace_exists_inj_tendsto_R1

/-!
Reduction for the case with no countably generated neighborhood filters. Split on
countable monolithicity: H1 contradicts that assumption in the monolithic branch,
while H2 handles the remaining branch.
-/

-- Reduction Homogeneous.homogeneousSpace_exists_inj_tendsto.R1.H2.R1 of step Homogeneous.homogeneousSpace_exists_inj_tendsto.R1.H2
-- Credit: @UnKnownnPasta

namespace OMA.R_Homogeneous_homogeneousSpace_exists_inj_tendsto_R1_H2_R1

open Filter Topology

/-- A countably monolithic homogeneous compactum has a point of countable character. -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
      [Homogeneous.HomogeneousSpace X] [Homogeneous.CountablyMonolithicSpace X],
    ¬ Finite X → ∃ x : X, (nhds x).IsCountablyGenerated

/-- Non-countably-monolithic homogeneous compacta contain a nontrivial convergent sequence. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
      [Homogeneous.HomogeneousSpace X],
    ¬ Finite X → ¬ Homogeneous.CountablyMonolithicSpace X →
      ∃ s : ℕ → X, s.Injective ∧ ∃ a : X, Tendsto s atTop (nhds a)

theorem main : H1 → H2 → OMA.R_Homogeneous_homogeneousSpace_exists_inj_tendsto_R1.H2 := by
  intro h1 h2 X tX hfinite hT2 hcompact hhom hnoCountable
  letI : TopologicalSpace X := tX
  letI : T2Space X := hT2
  letI : CompactSpace X := hcompact
  letI : Homogeneous.HomogeneousSpace X := hhom
  by_cases hmonolithic : Homogeneous.CountablyMonolithicSpace X
  · letI : Homogeneous.CountablyMonolithicSpace X := hmonolithic
    obtain ⟨x, hx⟩ := h1 X hfinite
    exact (hnoCountable x hx).elim
  · exact h2 X hfinite hmonolithic

end OMA.R_Homogeneous_homogeneousSpace_exists_inj_tendsto_R1_H2_R1
