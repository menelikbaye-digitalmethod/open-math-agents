import Mathlib

/-!
# `-1` is not an asymptotic value of `R * exp P`

Source: https://mathoverflow.net/questions/512585

The post asks: if `R` is a non-constant rational function and `P` is a non-constant polynomial,
can `-1` be an asymptotic value of `R e^P` for some suitable `R` and `P`? The asker believes it
cannot. `main` states that it cannot, for every such `R` and `P`.

Reading choices:
* An asymptotic value of `f : ℂ → ℂ` is a value `w` such that `f` tends to `w` along some
  continuous curve `γ : [0, ∞) → ℂ` tending to infinity (`‖γ t‖ → ∞` as `t → ∞`). The curve is a
  map `ℝ → ℂ` required to be continuous on `[0, ∞)`; its values at negative `t` play no role.
* The rational function is `R = A / B` with complex polynomials `A` and `B ≠ 0`, evaluated as
  `A z / B z`. At the finitely many poles this is Lean's `x / 0 = 0`, which does not matter
  because the curve leaves every bounded set. Non-constant means `A` is not a constant multiple
  of `B`; for `P` it means `P` is not a constant polynomial.
-/

namespace OMA.S_mo_512585

open Filter Topology Polynomial

/-- `w` is an asymptotic value of `f`: there is a continuous curve `γ : [0, ∞) → ℂ` tending to
infinity along which `f` tends to `w`. -/
def IsAsymptoticValue (f : ℂ → ℂ) (w : ℂ) : Prop :=
  ∃ γ : ℝ → ℂ, ContinuousOn γ (Set.Ici 0) ∧ Tendsto (fun t => ‖γ t‖) atTop atTop ∧
    Tendsto (fun t => f (γ t)) atTop (𝓝 w)

/-- For a non-constant rational function `R = A / B` and a non-constant polynomial `P`, the value
`-1` is not an asymptotic value of `R * exp P`. -/
theorem main : ∀ A B P : ℂ[X], B ≠ 0 → (∀ c : ℂ, A ≠ C c * B) → (∀ c : ℂ, P ≠ C c) →
    ¬ IsAsymptoticValue (fun z => A.eval z / B.eval z * Complex.exp (P.eval z)) (-1) := by
  sorry

end OMA.S_mo_512585
