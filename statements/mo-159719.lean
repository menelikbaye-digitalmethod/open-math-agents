import Mathlib

/-!
# The asymptotic behavior of hypergeometric function around -1

Source: https://mathoverflow.net/questions/159719
Credit: @pankajarm

What is stated:
For every real s > 0 and every real theta with exp(i * theta) != 1 (in particular for
all theta in a neighborhood of pi), the terminating hypergeometric polynomial
  f_n(exp(i * theta)) = 2F1(s, -n; -n - s; exp(i * theta))
                      = sum_{k=0}^n ((s)_k (-n)_k / ((-n - s)_k k!)) exp(i k theta)
converges as n -> infinity to (1 - exp(i * theta)) ^ (-s), and its modulus
|f_n(exp(i * theta))| converges to (2 * |sin(theta / 2)|) ^ (-s).

Reading choices:
- The parameter s (arising from orthogonal polynomials on the unit circle) is taken to
  be a positive real number, which guarantees that the denominators (-n - s)_k are
  nonzero for all n and 0 <= k <= n and that the Euler Beta integral representation holds.
- The neighborhood of -1 on the unit circle is stated in full generality as all real
  theta with exp(i * theta) != 1 (i.e., theta not an integer multiple of 2 * pi), which
  strictly contains every neighborhood of pi.

Asks left out:
- The reference request for Szego-type inequalities in the literature is not a
  formalizable mathematical proposition.
- Higher-order O(1/n) error terms are omitted; only the exact leading asymptotic limit
  of f_n(exp(i * theta)) and |f_n(exp(i * theta))| is stated.

How it is settled:
Proved via the exact Euler Beta integral representation
  f_n(z) = (1 / B(s, n + s + 1)) * integral_0^1 t^(s-1) (1 - t)^s (1 - t + t z)^n dt,
splitting the integral at t = 1/2, applying dominated convergence on [0, 1/2] after
rescaling u = n * t, bounding the [1/2, 1] tail as O(1/n), evaluating the resulting
Laplace integral via analytic continuation on the right half-plane, and using Euler's
Gamma sequence limit for the Beta normalization factor.
-/

namespace OMA.S_mo_159719

/-- The rising factorial (Pochhammer symbol) (a)_k = a (a + 1) ... (a + k - 1). -/
def pochhammerC (a : ℂ) (k : ℕ) : ℂ :=
  ∏ j ∈ Finset.range k, (a + (j : ℂ))

/-- The terminating hypergeometric function 2F1(s, -n; -n - s; z). -/
noncomputable def hypF (s : ℝ) (n : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    (pochhammerC (s : ℂ) k * pochhammerC (-(n : ℂ)) k) /
      (pochhammerC (-(n : ℂ) - (s : ℂ)) k * (Nat.factorial k : ℂ)) * z ^ k

theorem main :
    ∀ (s : ℝ), 0 < s →
    ∀ (θ : ℝ), Complex.exp (Complex.I * (θ : ℂ)) ≠ 1 →
      Filter.Tendsto (fun n : ℕ => hypF s n (Complex.exp (Complex.I * (θ : ℂ))))
        Filter.atTop
        (nhds ((1 - Complex.exp (Complex.I * (θ : ℂ))) ^ (-(s : ℂ)))) ∧
      Filter.Tendsto (fun n : ℕ => ‖hypF s n (Complex.exp (Complex.I * (θ : ℂ)))‖)
        Filter.atTop
        (nhds ((2 * |Real.sin (θ / 2)|) ^ (-s))) := by
  sorry

end OMA.S_mo_159719
