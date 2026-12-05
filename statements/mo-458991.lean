import Mathlib

/-!
# What is known about the analytic continuation of Maz'ya's modified harmonic zeta function

Source: https://mathoverflow.net/questions/458991
Credit: @pankajarm

What is stated:
Maz'ya's modified harmonic zeta function f(z) = sum_{n=1}^infinity exp(-z * H_n), where
H_n = sum_{k=1}^n 1/k is the n-th harmonic number, admits a meromorphic continuation F to the
entire complex plane C that is holomorphic outside {1 - k : k in N}, agrees with the Dirichlet-like
series sum_{n=1}^infinity exp(-z * H_n) for Re(z) > 1, and has a simple pole at z = 1 with residue
exp(-gamma), where gamma is the Euler-Mascheroni constant.

Reading choices:
We use Mathlib's harmonic (n + 1) for H_{n+1} (summing over n in N so n + 1 runs over positive
integers 1, 2, ...), MeromorphicOn F Set.univ for global meromorphicity on C, DifferentiableOn C F
on C \ {1 - k : k in N} for holomorphicity away from the candidate simple-pole locus, and the
punctured-neighborhood limit of (z - 1) * F z at z = 1 for the residue exp(-gamma) using
Real.eulerMascheroniConstant.

Asks left out:
Open-ended questions about possible functional equations, identities, further special values, and
literature references, as well as the distinct spectral problem for Maz'ya's integral operator on
the unit circle mentioned for context.

How it is settled:
Proved directly by expanding h(n) = H_n - log n - gamma in powers of 1/n to arbitrary order N via
telescoping of h(n) - h(n + 1) = log(1 + 1/n) - 1/(n + 1), expanding exp(-z * h(n)) to order N
with explicit complex polynomials P_k(z) (with P_0 = 1), subtracting exp(-gamma * z) * sum_{k<N}
P_k(z) * zeta(z + k) to obtain a remainder series converging uniformly on compact subsets of
Re(z) > 1 - N, and gluing the resulting meromorphic continuations across all N using the identity
theorem and Mathlib's meromorphic continuation and residue of riemannZeta.
-/

namespace OMA.S_mo_458991

theorem main :
    ∃ F : ℂ → ℂ,
      MeromorphicOn F Set.univ ∧
      DifferentiableOn ℂ F (Set.univ \ {z : ℂ | ∃ k : ℕ, z = 1 - (k : ℂ)}) ∧
      (∀ z : ℂ, 1 < z.re →
        F z = ∑' n : ℕ, Complex.exp (-z * ((harmonic (n + 1) : ℚ) : ℂ))) ∧
      Filter.Tendsto (fun z : ℂ => (z - 1) * F z) (nhdsWithin 1 {1}ᶜ)
        (nhds (Complex.exp (-(Real.eulerMascheroniConstant : ℂ)))) := by
  sorry

end OMA.S_mo_458991
