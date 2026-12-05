import Mathlib.Dynamics.TopologicalEntropy.Semiconj
import Mathlib.Dynamics.TopologicalEntropy.Subset

namespace OMA.S_arxiv_2208_14597

open Dynamics Set

/-- Bowen entropy on a possibly noncompact metric space, taken over compact subsets. -/
noncomputable def compactSubsetEntropy {X : Type*} [MetricSpace X] (T : X → X) : EReal :=
  ⨆ K : {K : Set X // IsCompact K}, coverEntropy T K.1

/-- Section 2.3. A compact invariant set containing the support captures all entropy. -/
theorem main : ∀ {X : Type*} [MetricSpace X] (T : X → X) (K : Set X),
    IsCompact K → K.Nonempty → (∀ x ∉ K, T x = x) →
    ∀ hK : MapsTo T K K,
      coverEntropy (hK.restrict T K K) univ = compactSubsetEntropy T := by
  sorry

end OMA.S_arxiv_2208_14597
