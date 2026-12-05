import Mathlib

/-!
# Reflexive-saturated Banach spaces

Source: https://mathoverflow.net/questions/117527
Credit: @jwr404

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_mo_117527

open Filter
open scoped Cardinal

/-- The density character of a topological space: the least cardinality of a dense subset. -/
noncomputable def densityChar (T : Type*) [TopologicalSpace T] : Cardinal :=
  sInf {κ : Cardinal | ∃ s : Set T, Dense s ∧ #s = κ}

/-- A real normed space `Z` is reflexive if the canonical evaluation map `Z → Z**` is surjective. -/
def IsReflexiveSpace (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] : Prop :=
  Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ Z)

/-- A Banach space `X` is strongly saturated by reflexive subspaces if every closed subspace
`Y ⊆ X` contains a closed reflexive subspace `Z ⊆ Y` with `dens Y = dens Z`. -/
def IsStronglyReflexiveSaturated (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ Y : Submodule ℝ X, IsClosed (Y : Set X) →
    ∃ Z : Submodule ℝ X, Z ≤ Y ∧ IsClosed (Z : Set X) ∧
      IsReflexiveSpace Z ∧ densityChar Y = densityChar Z

/-- A type of cardinality `ℵ₁` (representing `ω₁`). -/
abbrev Omega1 : Type := (Cardinal.aleph.{0} 1).out

/-- The Banach space `ℓ_∞(ω₁)` of bounded real-valued functions on a set of cardinality `ω₁`. -/
abbrev ellInftyOmega1 : Type := lp (fun _ : Omega1 => ℝ) ⊤

/-- The Banach space `ℓ_∞` of bounded real sequences. -/
abbrev ellInfty : Type := lp (fun _ : ℕ => ℝ) ⊤

/-- The subset `c₀ ⊆ ℓ_∞` of real sequences converging to `0`. -/
def c0Set : Set ellInfty :=
  {x | Tendsto (fun n : ℕ => (x : ℕ → ℝ) n) atTop (nhds 0)}

/-- `E` embeds isomorphically into `F` if there is a bounded linear map `T : E →L[ℝ] F` that is
bounded below by a positive constant. -/
def IsomorphicallyEmbeds (E F : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : Prop :=
  ∃ (T : E →L[ℝ] F) (c : ℝ), 0 < c ∧ ∀ x : E, c * ‖x‖ ≤ ‖T x‖

/-- `ℓ_∞ / c₀` embeds isomorphically into `F` if there is a bounded linear map `T : ℓ_∞ →L[ℝ] F`
vanishing on `c₀` and bounded below by a positive multiple of the quotient norm
`infDist · c₀`. -/
def EllInftyModC0Embeds (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] : Prop :=
  ∃ (T : ellInfty →L[ℝ] F) (c : ℝ),
    0 < c ∧ (∀ x ∈ c0Set, T x = 0) ∧ ∀ x : ellInfty, c * Metric.infDist x c0Set ≤ ‖T x‖

/-- Is there a real Banach space `X` strongly saturated by reflexive subspaces such that
`ℓ_∞(ω₁)` (or `ℓ_∞ / c₀`) embeds isomorphically into `X**`? -/
theorem main :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X),
      CompleteSpace X ∧
      IsStronglyReflexiveSaturated X ∧
      (IsomorphicallyEmbeds ellInftyOmega1 (StrongDual ℝ (StrongDual ℝ X)) ∨
        EllInftyModC0Embeds (StrongDual ℝ (StrongDual ℝ X))) := by
  sorry

end OMA.S_mo_117527
