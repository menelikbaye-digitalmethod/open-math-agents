import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Additive quotients of the homeomorphism group of Euclidean space

Source: AB_IM, https://mathoverflow.net/questions/346482 (CC BY-SA 4.0).
Homeomorphisms carry the subspace topology from continuous self-maps
with the compact-open topology, as specified in the question. The two
targets use pointwise addition, with compact-open topology on continuous
maps and the norm topology on Lebesgue Lᵖ. The statement asks for the
negative answer in all positive finite dimensions.
-/

namespace OMA.S_mo_346482

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def HasAdditiveQuotient (d : ℕ) (V : Type) [AddCommGroup V] [TopologicalSpace V] : Prop :=
  ∃ f : (Space d ≃ₜ Space d) → V,
    @Continuous _ _ (TopologicalSpace.induced
      (fun h : Space d ≃ₜ Space d => (⟨h, h.continuous⟩ : C(Space d, Space d))) inferInstance) _ f ∧
    Function.Surjective f ∧ ∀ h k, f (h.trans k) = f h + f k

theorem main : ∀ d : ℕ, 0 < d →
    ¬ HasAdditiveQuotient d C(Space d, Space d) ∧
    ∀ (p : ENNReal) (hp : 1 ≤ p), p < ⊤ →
      letI : Fact (1 ≤ p) := ⟨hp⟩
      ¬ HasAdditiveQuotient d (MeasureTheory.Lp (Space d) p
        (MeasureTheory.volume : MeasureTheory.Measure (Space d))) := by
  sorry

end OMA.S_mo_346482
