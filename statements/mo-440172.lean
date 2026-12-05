import Mathlib

/-!
# Reverse Sobolev inequality for a family of holomorphic functions

Source: https://mathoverflow.net/questions/440172

Let `U ⊆ ℂ²` be open, `m > 0`, `K ⊆ ℂ` compact with `[0,1] × K ⊆ U`, and let `f(x,y)` be
holomorphic on `U` such that `x ↦ f(x,y)` is a polynomial of degree at most `m` (an element of
`P_m`) for every `y ∈ K`. Then there is a constant `C < ∞` such that for all `0 ≤ a < b ≤ 1`
and all `y ∈ K`,
`∫_a^b |f_x(x,y)| dx ≤ C/(b-a) ∫_a^b |f(x,y)| dx`.

Translation choices:
* `ℂ²` is `ℂ × ℂ`; `f : ℂ × ℂ → ℂ` is holomorphic on the open set `U`
  (`DifferentiableOn ℂ f U`); values of `f` outside `U` are irrelevant.
* Condition (1): for each `y ∈ K` there is a polynomial `p` with `p.natDegree ≤ m` such that
  `f (x, y) = p.eval x` for every `x` with `(x, y) ∈ U` (the slice of the domain).
* `f_x(x,y)` is the complex partial derivative `deriv (fun z => f (z, y)) x`, evaluated at the
  real points `x ∈ [a,b]` (viewed in `ℂ`); the integrals are real interval integrals.
* The constant `C` is a real number, chosen before `a`, `b`, `y`.
-/

namespace OMA.S_mo_440172

theorem main :
    ∀ (U : Set (ℂ × ℂ)), IsOpen U → ∀ (m : ℕ), 0 < m → ∀ (K : Set ℂ), IsCompact K →
    (∀ x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → ∀ y ∈ K, ((x : ℂ), y) ∈ U) →
    ∀ (f : ℂ × ℂ → ℂ), DifferentiableOn ℂ f U →
    (∀ y ∈ K, ∃ p : Polynomial ℂ, p.natDegree ≤ m ∧
      ∀ x : ℂ, (x, y) ∈ U → f (x, y) = p.eval x) →
    ∃ C : ℝ, ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∀ y ∈ K,
      ∫ x in a..b, ‖deriv (fun z : ℂ => f (z, y)) (x : ℂ)‖ ≤
        C / (b - a) * ∫ x in a..b, ‖f ((x : ℂ), y)‖ := by
  sorry

end OMA.S_mo_440172
