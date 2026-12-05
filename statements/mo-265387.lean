import Mathlib.Topology.Bornology.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Data.Real.Basic

/-!
# Tensor product of bornological spaces and linear functionals

Source: https://mathoverflow.net/questions/265387
Credit: @yhay81

The question opens with a side remark: the dual space of a bornological space `V` (the space
of bounded linear functionals) may be zero, "just take any vector space with the power set as
bornology". That remark is stated here for real vector spaces.

With the power set as bornology every subset of `V` is bounded. A linear functional
`f : V → ℝ` is bounded when it maps bounded sets to bounded subsets of `ℝ`, so here it is
bounded exactly when `f '' S` is bounded in `ℝ` for every `S : Set V`. The claim is that the
only such functional is `0`, so the dual of `V` with this bornology is the zero space.

Not stated here: the actual question, whether an element `z` of the completed bornological
tensor product `V ⊗̂ V'` with `⟨A, z⟩ = 0` for all functionals `A` must be `0`.
-/

namespace OMA.S_mo_265387

/-- With the power set bornology on `V` (every subset bounded), a linear functional is bounded
exactly when the image of every subset is bounded in `ℝ`; every such functional is zero. -/
theorem main :
    ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (f : V →ₗ[ℝ] ℝ),
      (∀ S : Set V, Bornology.IsBounded (f '' S)) → f = 0 := by
  sorry

end OMA.S_mo_265387
