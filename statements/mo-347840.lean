import Mathlib

/-!
# When is the exponential of a map proper?

Source: https://mathoverflow.net/questions/347840
Credit: @harryxo

Tim Campion asks for classes of continuous maps `f : A → B` for which
precomposition from `X^B` to `X^A` is proper for every compact Hausdorff target `X`.
The author clarifies in the comments that the intended examples have neither
`A` nor `B` discrete.

Formalization notes:
* `main` states the existence of such a map between two nondiscrete locally
  compact Hausdorff spaces. The source identifies locally compact Hausdorff
  spaces as exponentiable domains. A disproof would rule out all such examples
  within that setting.
* The exponents are spaces of continuous maps with the compact-open topology.
  Precomposition is `fun g => g.comp f`. Properness is the compact-preimage
  property specified by the author.
-/

namespace OMA.S_mo_347840

theorem main :
    ∃ (A B : Type) (tA : TopologicalSpace A) (tB : TopologicalSpace B),
      letI := tA
      letI := tB
      LocallyCompactSpace A ∧ LocallyCompactSpace B ∧ T2Space A ∧ T2Space B ∧
        ¬ DiscreteTopology A ∧ ¬ DiscreteTopology B ∧
        ∃ f : C(A, B), ∀ (X : Type*) [TopologicalSpace X] [CompactSpace X] [T2Space X]
          (K : Set C(A, X)), IsCompact K →
            IsCompact ((fun g : C(B, X) => g.comp f) ⁻¹' K) := by
  sorry

end OMA.S_mo_347840
