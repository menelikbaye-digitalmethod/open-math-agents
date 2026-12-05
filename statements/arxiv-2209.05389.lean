import Mathlib

/-!
# The Nehari–Pohozaev computation for the fractional NLS with harmonic potential

Source: https://arxiv.org/abs/2209.05389 (Hichem Hajaiej, Linjie Song, Comment on the Uniqueness of
the Ground State Solutions of a Fractional NLS with a Harmonic Potential, proof of Lemma 2.2, using
the Pohozaev identity of Lemma 2.1)

The paper considers `(−Δ)^s u + |x|²u = λu + |u|^{q−2}u` in `ℝ^N` with `0 < s ≤ 1`,
`2 + 4s/N < q < 2_s^*`, the functional
`Φ_λ(u) = ½∫[|(−Δ)^{s/2}u|² + |x|²u² − λu²] − (1/q)∫|u|^q`, and the Pohozaev identity (Lemma 2.1)

> (N-2s)\int|(-\Delta)^{s/2} u|^{2} + (N+2)\int|x|^{2}u^{2} = N\lambda\int u^{2} + \frac{2N}{q}\int|u|^{q}.

The proof of Lemma 2.2 reads:

> Since $u_{\lambda}$ solves (2.1), we have
> $$ \int|(-\Delta)^{\frac{s}{2}} u_{\lambda}|^{2} + \int|x|^{2}u_{\lambda}^{2} = \lambda\int u_{\lambda}^{2}
> + \int|u_{\lambda}|^{q}. $$
> The latter, together with (2.2), imply that
> $$ s\int|(-\Delta)^{\frac{s}{2}} u_{\lambda}|^{2} = \int|x|^{2}u_{\lambda}^{2}
> + \frac{q-2}{2q}N\int|u_{\lambda}|^{q}, $$
> $$ 2(1+s)\int|x|^{2}u_{\lambda}^{2} - 2s\lambda\int u_{\lambda}^{2}
> = [\frac{2N}{q}-(N-2s)]\int|u_{\lambda}|^{q} $$
> yielding to
> $$ \Phi_{\lambda}(u_{\lambda}) = \frac{1+s}{2s}(1 + k)\int|x|^{2}u_{\lambda}^{2}
> - (1 + k)\frac{\lambda}{2}\int u_{\lambda}^{2} \geq - (1 + k)\frac{\lambda}{2}\int u_{\lambda}^{2}, $$
> where $k = \frac{(q-2)N-4s}{2N-(N-2s)q}$. Since $2 + 4s/N < q < 2_{s}^{\ast}$, we have that $k > 0$.

What is stated: exactly this computation, with the four integrals of the solution replaced by real
numbers `A = ∫|(−Δ)^{s/2}u|²`, `B = ∫|x|²u²`, `C = ∫u²`, `D = ∫|u|^q` (all nonnegative) that satisfy
the two displayed identities (the first one, and the Pohozaev identity (2.2)). The conclusion of
Lemma 2.2 itself (`∫u_λ² → 0` as `λ → −∞`), which the paper deduces from a theorem of another paper,
is not stated here.

Conventions: `N : ℕ` with `1 ≤ N` is the dimension, `lam` is `λ`, `Φ lam q A B C D` is
`Φ_λ(u) = ½(A + B − λC) − D/q` and `kexp N s q` is `k`. The critical exponent is
`2_s^* = 2N/(N − 2s)` if `N > 2s` and `2_s^* = +∞` if `N ≤ 2s`; since `q > 0`, the condition
`q < 2_s^*` is written `(N − 2s) q < 2N`, which is equivalent to it in both cases.
-/

namespace OMA.S_arxiv_2209_05389

/-- The exponent `k = ((q − 2)N − 4s) / (2N − (N − 2s)q)`. -/
noncomputable def kexp (N : ℕ) (s q : ℝ) : ℝ := ((q - 2) * N - 4 * s) / (2 * N - (N - 2 * s) * q)

/-- `Φ_λ(u) = ½(∫|(−Δ)^{s/2}u|² + ∫|x|²u² − λ∫u²) − (1/q)∫|u|^q` in terms of `A, B, C, D`. -/
noncomputable def Φ (lam q A B C D : ℝ) : ℝ := 1 / 2 * (A + B - lam * C) - 1 / q * D

theorem main : ∀ (N : ℕ) (s q lam A B C D : ℝ), 1 ≤ N → 0 < s → s ≤ 1 →
    2 + 4 * s / N < q → (N - 2 * s) * q < 2 * N →
    0 ≤ A → 0 ≤ B → 0 ≤ C → 0 ≤ D →
    A + B = lam * C + D →
    (N - 2 * s) * A + (N + 2) * B = N * lam * C + 2 * N / q * D →
    s * A = B + (q - 2) / (2 * q) * N * D ∧
    2 * (1 + s) * B - 2 * s * lam * C = (2 * N / q - (N - 2 * s)) * D ∧
    0 < kexp N s q ∧
    Φ lam q A B C D = (1 + s) / (2 * s) * (1 + kexp N s q) * B - (1 + kexp N s q) * lam / 2 * C ∧
    - (1 + kexp N s q) * lam / 2 * C ≤ Φ lam q A B C D := by
  sorry

end OMA.S_arxiv_2209_05389
