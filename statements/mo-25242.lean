import Mathlib

/-! # Multiplicity of zero (higher dimensional analog)
https://mathoverflow.net/questions/25242

We test the proposed bound for **any** holomorphic perturbation, as stated
(with no specified smallness restriction). The unperturbed system is
`(z,w) ↦ (z,0)`, with smooth one-dimensional zero set. The test counts
only perturbations with particularly simple zero sets: disjoint unions of
complex line slices. These slices are their connected smooth strata.
-/
namespace OMA.S_mo_25242

def zeros (F : ℂ × ℂ → ℂ × ℂ) (r : ℝ) : Set (ℂ × ℂ) :=
  {p | ‖p.1‖ < r ∧ ‖p.2‖ < r ∧ F p = 0}

def slice (r : ℝ) (a : ℂ) : Set (ℂ × ℂ) :=
  {p | p.1 = a ∧ ‖p.2‖ < r}

theorem main :
    (∃ r : ℝ, 0 < r ∧ ∃ M : ℕ,
      ∀ H : ℂ × ℂ → ℂ × ℂ, (∀ p, AnalyticAt ℂ H p) →
      ∀ (m : ℕ) (a : Fin m ↪ ℂ), (∀ i, ‖a i‖ < r) →
      zeros (fun p => (p.1, 0) + H p) r = ⋃ i, slice r (a i) → m ≤ M) := by
  sorry

end OMA.S_mo_25242
