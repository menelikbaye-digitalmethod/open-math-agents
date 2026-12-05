import Mathlib

/-!
# Derivatives of $O$-regular varying functions are $O$-regular varying functions?

Source: https://mathoverflow.net/questions/218595
Credit: @thomasfredrickson

The question asks whether the Monotone Density Theorem survives when "regularly varying" is
replaced by "$O$-regularly varying": if `f` is a differentiable $O$-regularly varying function
on `[a, +∞)` (`a ≥ 0`) and `f'` is asymptotically monotone, must `f'` be $O$-regularly varying?
(The question asks whether Bingham's Proposition 2.10.3 implies this; since that proposition is
a theorem, this is the same as asking whether the $O$-version holds.)

Formalization notes.
* Following the post, a function `g` is $O$-regularly varying when it is positive on some
  half-line `[b, +∞)` and `g (λ x) ≍ g x` as `x → +∞` for every `λ > 0`; we read `≍` as
  Mathlib's `Asymptotics.IsTheta` along `atTop` (each side is `O` of the other).
* `f` is only relevant on `[a, +∞)`: we take `f : ℝ → ℝ`, positive and differentiable at every
  point of `[a, +∞)`, and `f'` is `deriv f`.
* "Asymptotically monotone" means monotone (nondecreasing) or antitone on some `[b, +∞)`.
* We also assume `f'` is eventually positive, as Bingham's Proposition 2.10.3 does. This only
  adds a hypothesis, so it makes the claim weaker (a refutation of this form refutes the version
  without it).
-/

namespace OMA.S_mo_218595

/-- `g` is $O$-regularly varying: eventually positive and `g (λ x) ≍ g x` as `x → +∞`
for every `λ > 0`. -/
def IsORV (g : ℝ → ℝ) : Prop :=
  (∃ b : ℝ, ∀ x : ℝ, b ≤ x → 0 < g x) ∧
    ∀ c : ℝ, 0 < c → (fun x => g (c * x)) =Θ[Filter.atTop] g

theorem main :
    ∀ (f : ℝ → ℝ) (a : ℝ), 0 ≤ a →
      (∀ x : ℝ, a ≤ x → 0 < f x) →
      (∀ x : ℝ, a ≤ x → DifferentiableAt ℝ f x) →
      IsORV f →
      (∃ b : ℝ, ∀ x : ℝ, b ≤ x → 0 < deriv f x) →
      (∃ b : ℝ, MonotoneOn (deriv f) (Set.Ici b) ∨ AntitoneOn (deriv f) (Set.Ici b)) →
      IsORV (deriv f) := by
  sorry

end OMA.S_mo_218595
