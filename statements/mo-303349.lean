import Mathlib

/-! Source: https://mathoverflow.net/questions/303349 -/

namespace OMA.S_mo_303349

def param (z : ℂ) : ℂ × ℂ := (z ^ 2, z ^ 3)

def Cusp := Set.range param

def origin : Cusp := ⟨(0, 0), 0, by simp [param]⟩

/-- Holomorphicity on a closed analytic subspace is local restriction of an
ambient holomorphic function. The cusp gives a counterexample to extension
across a closed analytic subspace, here its singular point. -/
def HolomorphicAt (f : Cusp → ℂ) (p : Cusp) : Prop :=
  ∃ (U : Set (ℂ × ℂ)) (F : ℂ × ℂ → ℂ), IsOpen U ∧ p.val ∈ U ∧
    DifferentiableOn ℂ F U ∧ ∀ q : Cusp, q.val ∈ U → F q.val = f q

theorem main : ∃ f : Cusp → ℂ, Continuous f ∧
    (∀ p : Cusp, p ≠ origin → HolomorphicAt f p) ∧ ¬ HolomorphicAt f origin := by sorry

end OMA.S_mo_303349
