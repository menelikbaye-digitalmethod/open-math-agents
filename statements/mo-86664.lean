import Mathlib

/-!
# Estimating oscillatory integral

Source: https://mathoverflow.net/questions/86664
Credit: @lucataco

The question considers the oscillatory integral
`Ψ(x) = ∫_{-∞}^{∞} e^{i ψ(x,t)} a(t) dt`, where `a(t)` is a sufficiently nice function.
The asker notes that when `|ψ_t(x,t)| ≫ x^α` uniformly in `t` for some `α > 0`, `Ψ(x)` is
rapidly decreasing as `x → ∞`, and writes: “My question here is to determine if we can find a
constant `c > 0` and `C > 0` such that `Ψ(x) ≪ e^{-c x^C}`”, that is, whether the decay can in
general be improved beyond every polynomial rate to a stretched exponential rate (the examples
with Bessel functions in the question are instances where this happens).

Status on the page: one answer, by Michael Greenblatt (answer 86731, not accepted), stating
that such a bound does not hold in general.

What `main` states (the affirmative reading of the question):
for every Schwartz function `a : ℝ → ℂ` (our reading of “sufficiently nice”) and every real
phase `ψ : ℝ → ℝ → ℝ` that is jointly smooth on `ℝ × ℝ`, if there are `α > 0` and `K > 0` with
`K x^α ≤ |∂ψ/∂t (x,t)|` for all `t` and all sufficiently large `x` (the hypothesis
`|ψ_t(x,t)| ≫ x^α` uniformly in `t`), and if `Ψ` is rapidly decreasing (`Ψ(x) = O(x^{-N})` as
`x → +∞` for every `N`, the decay the asker says one can prove), then there are `c > 0` and
`C > 0` with `Ψ(x) = O(e^{-c x^C})` as `x → +∞`.
Here `Ψ(x) = ∫ t, exp(i ψ(x,t)) a(t)` is the Bochner integral over `ℝ` (the integrand is
integrable because `a` is Schwartz), `∂ψ/∂t (x,t)` is `deriv (ψ x) t`, and `≪` is read as big-O
as `x → +∞`. The joint smoothness of `ψ` and the rapid decay of `Ψ` are not written as
hypotheses in the question but are its standing setting (it differentiates `ψ` in `t` and says
that `Ψ` is then rapidly decreasing); they only restrict the claim. Not stated: the request for
general methods beyond integration by parts, and the two Bessel function examples, which the
asker quotes as known facts.
-/

open SchwartzMap Filter Asymptotics

namespace OMA.S_mo_86664

/-- The oscillatory integral `Ψ(x) = ∫ e^{i ψ(x,t)} a(t) dt` over the real line. -/
noncomputable def Psi (ψ : ℝ → ℝ → ℝ) (a : 𝓢(ℝ, ℂ)) (x : ℝ) : ℂ :=
  ∫ t : ℝ, Complex.exp (Complex.I * (ψ x t : ℂ)) * a t

theorem main :
    ∀ (a : 𝓢(ℝ, ℂ)) (ψ : ℝ → ℝ → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => ψ p.1 p.2) →
      (∃ α : ℝ, 0 < α ∧ ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop, ∀ t : ℝ,
          K * x ^ α ≤ |deriv (ψ x) t|) →
      (∀ N : ℕ, Psi ψ a =O[atTop] fun x : ℝ => x ^ (-(N : ℝ))) →
      ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
        Psi ψ a =O[atTop] fun x : ℝ => Real.exp (-c * x ^ C) := by
  sorry

end OMA.S_mo_86664
