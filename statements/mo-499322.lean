import Mathlib

/-!
# Rotations that destroy Henstock–Kurzweil integrability in the plane

Source: https://mathoverflow.net/questions/499322

Question: the Henstock–Kurzweil (HK) integral on `ℝ²` has no satisfactory change of variables
formula: composing an integrable function with a rotation can destroy integrability. For an
HK-integrable `f : ℝ² → ℝ` let `S(f)` be the set of angles `θ ∈ [0, 2π)` such that `f ∘ R_θ` is
not HK-integrable, where `R_θ` is the rotation by `θ`. The classical examples have a finite
`S(f)`, and an adaptation gives a countably infinite one. Can `S(f)` be uncountable? Can `S(f)`
have positive Lebesgue measure? `main` states that `S(f)` always has measure zero (a negative
answer to the second question), for functions vanishing outside the closed unit disk.

Conventions:
* Points of the plane are `v : Fin 2 → ℝ`, and `R_θ v = (v₀ cos θ - v₁ sin θ, v₀ sin θ + v₁ cos θ)`.
* HK-integrability is Mathlib's box integrability with the Henstock integration parameters
  (`BoxIntegral.IntegrationParams.Henstock`: tagged partitions subordinate to an arbitrary positive
  gauge, tags in the closed boxes) and Lebesgue volume, on the square `[-1, 1]²`.
* `main` only considers functions vanishing outside the closed unit disk. Such an `f` and all its
  rotations vanish outside the square `[-1, 1]²`, so their HK-integrability on the plane is their
  HK-integrability on that square; this avoids choosing among the extensions of the HK integral to
  unbounded domains. A counterexample to `main` therefore answers the second question positively
  on the whole plane, and then also the first one, since a set of positive measure is
  uncountable.
* The measure of `S(f)` is its Lebesgue outer measure (`volume` on `ℝ`), so `S(f)` need not be
  measurable.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_499322

open Real

/-- The rotation `R_θ` of the plane by the angle `θ`. -/
noncomputable def rotation (θ : ℝ) (v : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![v 0 * cos θ - v 1 * sin θ, v 0 * sin θ + v 1 * cos θ]

/-- The square `[-1, 1]²` as a box. -/
def square : BoxIntegral.Box (Fin 2) :=
  ⟨fun _ => -1, fun _ => 1, fun _ => by norm_num⟩

/-- `f` is Henstock–Kurzweil integrable on the square `[-1, 1]²`. -/
def HKIntegrable (f : (Fin 2 → ℝ) → ℝ) : Prop :=
  BoxIntegral.Integrable square BoxIntegral.IntegrationParams.Henstock f
    BoxIntegral.BoxAdditiveMap.volume

/-- The set `S(f)` of angles `θ ∈ [0, 2π)` such that `f ∘ R_θ` is not HK-integrable. -/
def badAngles (f : (Fin 2 → ℝ) → ℝ) : Set ℝ :=
  {θ | θ ∈ Set.Ico 0 (2 * π) ∧ ¬ HKIntegrable (fun v => f (rotation θ v))}

theorem main :
    ∀ f : (Fin 2 → ℝ) → ℝ, (∀ v, f v ≠ 0 → v 0 ^ 2 + v 1 ^ 2 ≤ 1) → HKIntegrable f →
      MeasureTheory.volume (badAngles f) = 0 := by
  sorry

end OMA.S_mo_499322
