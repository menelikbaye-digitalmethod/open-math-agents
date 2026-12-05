import Mathlib

/-!
# Total mass of the charge induced on a surface by balayage

Source: https://mathoverflow.net/questions/335325
-- Credit: @max-otc

Let `Ω ⊆ ℝ³` be a smooth bounded domain, `q > 0` and `z ∉ closure Ω`. A balayage charge
is a finite signed measure `ν` on `∂Ω` with `∫ dν(y) / |x - y| = q / |x - z|` for all
`x ∈ Ω`. The question asks what fraction of `q` is the total variation of `ν`.

Claim (answer by user111): `ν` is positive and
`‖ν‖ = q * cap(closure Ω) * U^ω(z)`,
where `ω` is the equilibrium measure of `closure Ω`, `U^ω` is its Newtonian potential,
and `cap(closure Ω)` is its Newtonian capacity. The normalization is that of the source:
`ω` is a probability measure and `U^ω = 1 / cap(closure Ω)` on `closure Ω`.
Here `ω` is taken to be supported on `∂Ω`. The statement also asserts that `ν` and `ω`
exist.

For the ball `B(0, r)`, the answer by Mateusz Kwaśnicki gives the fraction `r / |z|`.
This is a special case of the formula and is not stated separately. The Brownian hitting
probability interpretation from the comments is not formalized. The asker's follow-up
about shapes realizing a prescribed fraction is not included.
-/

namespace OMA.S_mo_335325

open MeasureTheory

abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- A smooth bounded domain: a bounded, connected, open set that is locally a strict
sublevel set of a smooth function with nonzero derivative at the boundary point. -/
def SmoothBoundedDomain (Ω : Set Space) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧
    ∀ p ∈ frontier Ω, ∃ (U : Set Space) (f : Space → ℝ),
      IsOpen U ∧ p ∈ U ∧ ContDiff ℝ (⊤ : ℕ∞) f ∧ fderiv ℝ f p ≠ 0 ∧
      Ω ∩ U = {x | x ∈ U ∧ f x < 0}

/-- `ν` is supported on `∂Ω`, and its potential equals that of the charge `q` at `z`
everywhere in `Ω`. The signed integral is written using the Jordan decomposition. -/
def IsBalayage (Ω : Set Space) (q : ℝ) (z : Space) (ν : SignedMeasure Space) : Prop :=
  ν.totalVariation (frontier Ω)ᶜ = 0 ∧
    ∀ x ∈ Ω,
      (∫ y, ‖x - y‖⁻¹ ∂ν.toJordanDecomposition.posPart) -
        (∫ y, ‖x - y‖⁻¹ ∂ν.toJordanDecomposition.negPart) = q * ‖x - z‖⁻¹

/-- `ω` is the equilibrium probability measure of `closure Ω`, and its potential has the
constant value `c` on `closure Ω`. The capacity of `closure Ω` is then `c⁻¹`. -/
def IsEquilibrium (Ω : Set Space) (ω : Measure Space) (c : ℝ) : Prop :=
  IsProbabilityMeasure ω ∧ ω (frontier Ω)ᶜ = 0 ∧ 0 < c ∧
    ∀ x ∈ closure Ω,
      Integrable (fun y => ‖x - y‖⁻¹) ω ∧ ∫ y, ‖x - y‖⁻¹ ∂ω = c

theorem main : ∀ (Ω : Set Space), SmoothBoundedDomain Ω →
    ∀ (q : ℝ), 0 < q → ∀ z : Space, z ∉ closure Ω →
      (∃ ν : SignedMeasure Space, IsBalayage Ω q z ν) ∧
      (∃ (ω : Measure Space) (c : ℝ), IsEquilibrium Ω ω c) ∧
      ∀ (ν : SignedMeasure Space), IsBalayage Ω q z ν →
        ∀ (ω : Measure Space) (c : ℝ), IsEquilibrium Ω ω c →
          0 ≤ ν ∧
          (ν.totalVariation Set.univ).toReal = q * c⁻¹ * ∫ y, ‖z - y‖⁻¹ ∂ω := by
  sorry

end OMA.S_mo_335325
