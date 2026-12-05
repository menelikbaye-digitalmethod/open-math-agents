import Mathlib

/-!
# A specific projection and compactness on the Bargmann-Fock space

Source: https://mathoverflow.net/questions/85150/a-specific-projection-and-compactness-on-the-bargmann-fock-space
Credit: @xor2k

The question (MathOverflow 85150) considers on the Bargmann-Fock space the projection
S(sum a_k z^k) = sum a_(2^k) z^(2^k) and reads:
  Computing the above limit for this S gives the limit
  lim_(|z| -> infinity) e^(-|z|^2) sum_(k = 0)^infinity |z|^(2^(k + 1)) / (2^k)!
  I've tried a few things but I can't seem to show this limit is 0 [...]
  Does anyone know if this is true, or if this is in the literature anywhere?

What is stated: the limit is 0, that is, the displayed expression tends to 0 as |z| tends to
infinity, z complex. The further request of the post (other examples of a bounded non-compact
operator S with the norm of S k_z tending to 0) is open-ended and is not stated; the
computation of the norm of S k_z that leads to this expression is the asker's and is not stated.

Conventions: |z| is the complex norm; |z| tending to infinity is the filter
`Filter.comap (fun z => norm z) Filter.atTop` on the complex numbers; the infinite sum is the
`tsum` over k = 0, 1, 2, ... of the nonnegative real terms (the series converges for every z,
since its terms are part of the exponential series of |z|^2).
-/

namespace OMA.S_mo_85150

/-- `e^(-|z|^2) * sum over k of |z|^(2^(k+1)) / (2^k)!` tends to `0` as `|z|` tends to
infinity. -/
theorem main :
    Filter.Tendsto
      (fun z : ℂ => Real.exp (-‖z‖ ^ 2) *
        ∑' k : ℕ, ‖z‖ ^ (2 ^ (k + 1)) / ((2 ^ k).factorial : ℝ))
      (Filter.comap (fun z : ℂ => ‖z‖) Filter.atTop) (nhds 0) := by
  sorry

end OMA.S_mo_85150
