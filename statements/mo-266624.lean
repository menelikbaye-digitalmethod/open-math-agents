import Mathlib

/-!
# Asymptotics of Bessel functions

Source: https://mathoverflow.net/questions/266624 (Bazin, 7 April 2017)
Credit: @sobrien032

Bazin defines `f_n(ρ) = ∫₀^π J_n(ρ sin θ) sin θ dθ` for the Bessel function
of the first kind of natural order `n`.
Question. “Assuming $1\ll\rho\ll n$, I would like to find an equivalent of $f_n(\rho)$.
Is it a straightforward consequence of the known expansions?”

`main` states that the integral is asymptotic to `exp(s)/n * (ρ/(n+s))^n`,
where `s = sqrt(n² - ρ²)`. This is the leading term obtained from the uniform
large-order expansions cited by David Wright (https://mathoverflow.net/a/267036)
using the product identity in Robert Israel's comment.

`besselJ` is the standard factorial power series for the real Bessel function
of the first kind at nonnegative integer order. It factors out `(x/2)^n`
and writes the remaining series as `core n (x²/4)`. The integral uses the real
sine and Mathlib's interval integral from zero to π with respect to volume.

The standard limit reading of `1 ≪ ρ ≪ n` is a joint limit with `ρ → +∞`
and `ρ/n → 0`. The natural order tends to infinity, and all sequences of
orders and radii with these limits are quantified. The ratio of the integral
to the stated equivalent tends to one. In this regime `0 < ρ < n` eventually,
so the square root and ratios use their ordinary real values. The question
about whether the derivation is straightforward is expository.
-/

namespace OMA.S_mo_266624

open Filter Real
open scoped Topology Nat Interval

/-- One coefficient times its monomial in the factorial power series. -/
noncomputable def term (n : ℕ) (t : ℝ) (k : ℕ) : ℝ :=
  (-t) ^ k / ((k ! : ℝ) * ((n + k)! : ℝ))

/-- The factor in the Bessel series after removing the initial power of the argument. -/
noncomputable def core (n : ℕ) (t : ℝ) : ℝ :=
  ∑' k, term n t k

/-- The real Bessel function of the first kind at natural order. -/
noncomputable def besselJ (n : ℕ) (x : ℝ) : ℝ :=
  (x / 2) ^ n * core n (x ^ 2 / 4)

/-- Bazin's integral. -/
noncomputable def fIntegral (n : ℕ) (r : ℝ) : ℝ :=
  ∫ θ in 0..π, besselJ n (r * sin θ) * sin θ

/-- An asymptotic equivalent in the joint limit. -/
noncomputable def leading (n : ℕ) (r : ℝ) : ℝ :=
  let s := sqrt ((n : ℝ) ^ 2 - r ^ 2)
  exp s / (n : ℝ) * (r / ((n : ℝ) + s)) ^ n

/-- The ratio to the explicit equivalent tends to one in the full joint regime. -/
theorem main : ∀ (order : ℕ → ℕ) (ρ : ℕ → ℝ),
    Tendsto order atTop atTop → Tendsto ρ atTop atTop →
    Tendsto (fun k => ρ k / (order k : ℝ)) atTop (𝓝 0) →
    Tendsto (fun k => fIntegral (order k) (ρ k) / leading (order k) (ρ k))
      atTop (𝓝 1) := by
  sorry

end OMA.S_mo_266624
