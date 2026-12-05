import Mathlib

/-!
# Conditions for Mellin inversion

Source: https://mathoverflow.net/questions/216152 (asked 2015-09-01 by axl)
Credit: Brandon Bodily (@brandonbodily · https://www.linkedin.com/in/brandon-bodily)

The question, quoted:

> Under which conditions is the function
> $$ g(s)=a^{c(s-1)}\Gamma(s),\qquad a>0,c\in \mathbb{R} $$
> the Mellin transform of a probability density function $f$? If $c=-1$, then $f$ is the
> exponential density. But what if $c\neq -1$?

How each notion is read:

* **Mellin transform.** Mathlib's `mellin f s = ∫ t in Ioi 0, (t : ℂ) ^ (s - 1) • f t`, for complex
  `s`. We also require `MellinConvergent f s`, i.e. the defining integral really converges (it is
  not just the junk value of a divergent Bochner integral).
* **g(s).** `(a : ℂ) ^ ((c : ℂ) * (s - 1)) * Complex.Gamma s`, where `a > 0` is real and `c` is
  real. Because `a > 0` this complex power is the principal value `exp (c (s - 1) log a)`.
* **"g is the Mellin transform of f".** The two agree on the whole right half-plane `0 < Re s`,
  where `Γ` is given by its Euler integral. This is the largest half-plane we could ask for,
  because `Γ` has a pole at `s = 0`.
* **Probability density.** The Mellin transform only sees `(0, ∞)`, so a density is a measurable
  `f : ℝ → ℝ` that is `≥ 0` on `(0, ∞)`, integrable on `(0, ∞)`, and has total mass
  `∫ x in Ioi 0, f x = 1`. Values of `f` at `x ≤ 0` do not matter.
* **"Under which conditions?"** The expected answer is *always*: for every `a > 0` and every real
  `c` such a density exists, namely the exponential density with rate `b = a ^ (-c)`. The case
  `c = -1` (rate `a`) is not special. So `main` says that for every `a > 0` and every real `c`
  there is such a density. Only existence is claimed. Uniqueness of `f`, which would follow from
  Mellin inversion, is not part of this statement.
-/

namespace OMA.S_mo_216152

open MeasureTheory Set

/-- `f` is a probability density on `(0, ∞)`. -/
def IsProbDensityOnIoi (f : ℝ → ℝ) : Prop :=
  Measurable f ∧ (∀ x : ℝ, 0 < x → 0 ≤ f x) ∧ IntegrableOn f (Ioi 0) ∧
    ∫ x in Ioi (0 : ℝ), f x = 1

theorem main : ∀ a c : ℝ, 0 < a →
    ∃ f : ℝ → ℝ, IsProbDensityOnIoi f ∧
      ∀ s : ℂ, 0 < s.re →
        MellinConvergent (fun x => (f x : ℂ)) s ∧
          mellin (fun x => (f x : ℂ)) s = (a : ℂ) ^ ((c : ℂ) * (s - 1)) * Complex.Gamma s := by
  sorry

end OMA.S_mo_216152
