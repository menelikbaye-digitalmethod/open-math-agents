import Mathlib

/-! Source: https://mathoverflow.net/questions/272806 -/

namespace OMA.S_mo_272806

open MeasureTheory ProbabilityTheory unitInterval

/-- A prescribed subgraph can be forced in the binomial random graph while all other possible edges retain their independent Bernoulli law. -/
theorem main : ∀ {V : Type*} [Fintype V] (H : SimpleGraph V) (p : I),
    ∃ P : Measure (SimpleGraph V),
      IsProbabilityMeasure P ∧ (∀ᵐ G ∂P, H ≤ G) ∧
      P.map (fun G => G.edgeSet \ H.edgeSet) =
        setBernoulli (Sym2.diagSetᶜ \ H.edgeSet) p := by sorry

end OMA.S_mo_272806
