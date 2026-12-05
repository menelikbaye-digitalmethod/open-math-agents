import Mathlib

namespace OMA.S_wp_varieties

open Filter
open scoped Topology

noncomputable section

abbrev Space (n : ℕ) := Fin n → ℂ

/-- A nonzero holomorphic germ through the origin with no square of a
nonunit holomorphic germ dividing it. -/
def ReducedAtOrigin {n : ℕ} (f : Space n → ℂ) : Prop :=
  AnalyticAt ℂ f 0 ∧ f 0 = 0 ∧ (¬ ∀ᶠ z in 𝓝 0, f z = 0) ∧
    ∀ h k : Space n → ℂ, AnalyticAt ℂ h 0 → AnalyticAt ℂ k 0 →
      (∀ᶠ z in 𝓝 0, f z = h z ^ 2 * k z) → h 0 ≠ 0

/-- The least total Taylor degree with a nonzero coefficient. -/
def multiplicity {n : ℕ} (f : Space n → ℂ) : ℕ :=
  sInf {k : ℕ | iteratedFDeriv ℂ k f 0 ≠ 0}

/-- Ambient topological equivalence of the two hypersurface germs. -/
def AmbientEquivalent {n : ℕ} (f g : Space n → ℂ) : Prop :=
  ∃ e : OpenPartialHomeomorph (Space n) (Space n),
    0 ∈ e.source ∧ e 0 = 0 ∧
      ∀ z ∈ e.source, f z = 0 ↔ g (e z) = 0

/-- The original equimultiplicity assertion for reduced complex hypersurface germs. -/
def MultiplicityIsTopological : Prop :=
  ∀ (n : ℕ) (f g : Space n → ℂ), 1 ≤ n →
    ReducedAtOrigin f → ReducedAtOrigin g → AmbientEquivalent f g →
    multiplicity f = multiplicity g

/-- The negative answer to the original embedded Zariski multiplicity question. -/
theorem main : ¬MultiplicityIsTopological := by
  sorry

end

end OMA.S_wp_varieties
