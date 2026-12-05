import Mathlib

namespace OMA.S_mo_403908

/-- Each η(x) is a probability on F. The error sums over F ∪ sF, which
contains the supports of both terms in the difference. -/
def AdmitsWeights {G : Type} [Group G] (E F : Finset G) (ε : ℝ) : Prop := by
  classical
  exact ∃ η : G → G → ℝ,
    (∀ x y : G, 0 ≤ η x y) ∧
    (∀ x y : G, y ∉ F → η x y = 0) ∧
    (∀ x : G, (∑ y ∈ F, η x y) = 1) ∧
    ∀ s ∈ E, ∀ x : G,
      (∑ y ∈ F ∪ F.image (fun z => s * z), |η x (s⁻¹ * y) - η (s * x) y|) ≤ ε

def UniformlyExact (G : Type) [Group G] : Prop :=
  ∃ bound : ℕ → ℝ → ℕ, ∀ (E : Finset G) (ε : ℝ), 0 < ε →
    ∃ F : Finset G, F.card ≤ bound E.card ε ∧ AdmitsWeights E F ε

/-- MathOverflow 403908. Every linear group is conjectured to be uniformly
amenable at infinity, with a support bound depending on the group, the
number of tested translations, and the error tolerance. -/
theorem main :
    ∀ (n : ℕ) (K : Type) [Field K]
      (G : Subgroup (Matrix.GeneralLinearGroup (Fin n) K)), UniformlyExact G := by
  sorry

end OMA.S_mo_403908
