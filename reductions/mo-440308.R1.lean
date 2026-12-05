import OMAStatements.S_mo_440308

/-! Reduction to Haiyang Wang’s finiteness theorem for the critical points of an isotropic Gaussian mixture (arXiv:2608.16675) and a topological isolation lemma. The desk note by matteson identified Wang’s theorem. -/
namespace OMA.R_mo_440308_R1
open Filter Set Topology OMA.S_mo_440308

/-- Finite critical set for a finite nonempty Gaussian location mixture with equal weights. -/
def H1 : Prop := ∀ (p n : ℕ), 1 ≤ n → ∀ x : Fin n → EuclideanSpace ℝ (Fin p),
  {y | fderiv ℝ (gaussSum x) y = 0}.Finite

/-- In a T1 space, a real function with finitely many local maxima has only strict local maxima. -/
def H2 : Prop := ∀ (X : Type) [TopologicalSpace X] [T1Space X] (f : X → ℝ),
  {z | IsLocalMax f z}.Finite → ∀ y, IsLocalMax f y → ∀ᶠ z in 𝓝[≠] y, f z < f y

theorem main : H1 → H2 → type_of% @OMA.S_mo_440308.main := by
  intro hc isolate p n hn x y hy
  apply isolate _ (gaussSum x) _ y hy
  exact (hc p n hn x).subset (fun z hz => IsLocalMax.fderiv_eq_zero hz)
end OMA.R_mo_440308_R1
