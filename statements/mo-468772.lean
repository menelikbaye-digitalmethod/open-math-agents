import Mathlib

/-! # Characterizing the complex structure on a non-compact Riemann surface
https://mathoverflow.net/questions/468772

Counterexample to determination by the period matrix: contractibility gives an empty
integral homology basis in degree one, hence no period entries for either surface.
The homeomorphism identifies their underlying topological surfaces.
-/
namespace OMA.S_mo_468772

abbrev disk := Metric.ball (0 : ℂ) 1

theorem main : Nonempty (ℂ ≃ₜ disk) ∧ ContractibleSpace ℂ ∧ ContractibleSpace disk ∧
    ¬ ∃ e : ℂ ≃ disk, Differentiable ℂ (fun z => (e z : ℂ)) ∧
      ∃ g : ℂ → ℂ, DifferentiableOn ℂ g disk ∧ ∀ z : disk, g z = e.symm z := by sorry

end OMA.S_mo_468772
