import Mathlib

namespace OMA.S_mo_324669

open Filter Topology

noncomputable abbrev H := lp (fun _ : ℕ => ℂ) 2

/-- Keep the first n coordinates of a square-summable complex sequence. -/
noncomputable def cut (n : ℕ) : H →L[ℂ] H :=
  ∑ i ∈ Finset.range n, (lp.singleContinuousLinearMap ℂ (fun _ : ℕ => ℂ) 2 i).comp
    (lp.evalCLM ℂ (fun _ : ℕ => ℂ) 2 i)

/-- The leading principal block, extended by zero to the whole space. -/
noncomputable def sectionOp (T : H →L[ℂ] H) (n : ℕ) : H →L[ℂ] H :=
  (cut n).comp (T.comp (cut n))

theorem main : ∀ (T : H →L[ℂ] H), IsCompactOperator T →
    ∀ μ : ℂ, Module.End.HasEigenvalue T.toLinearMap μ →
      ∃ ν : ℕ → ℂ, (∀ n, Module.End.HasEigenvalue (sectionOp T n).toLinearMap (ν n)) ∧
        Tendsto ν atTop (𝓝 μ) := by sorry

end OMA.S_mo_324669
