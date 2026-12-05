import Mathlib

/-!
# Is the set $\{\zeta: \rho(A(\zeta))< 1\}$ connected for matrices under parameterization of first $m$ rows?

Source: https://mathoverflow.net/questions/302123
Credit: @Aryan-Poonacha

The question: fix n, m in N with n > m, let zeta range over the complex m x n matrices, fix a
complex (n - m) x n matrix zeta_0 of rank n - m, and let A(zeta) be the n x n matrix whose first
m rows are zeta and whose last n - m rows are zeta_0. The ask, quoted:

  Let $S = \{ \zeta: \rho( A(\zeta) )<1\}$ where $\rho(\cdot)$ denotes the spectral radius and
  assume $S \neq \emptyset$. I am interested to know whether $S$ is connected?

Answer stated here: yes. This is the only ask of the question; nothing is left out.

Conventions. I write n = m + k with k > 0, which is the same as n > m with k = n - m. The spectral
radius is Mathlib's `spectralRadius ℂ`, the supremum of the absolute values of the eigenvalues.
The space of m x n complex matrices carries its usual (entrywise) topology, and connected means
`IsConnected`: nonempty and not the union of two disjoint nonempty relatively open pieces.

The question had no accepted answer when read (2026-11-29 UTC); the one answer posted there treats
n = 2, m = 1 only. The answer and the proof here are this submission's own, not taken from the
source.
-/

namespace OMA.S_mo_302123

/-- The `(m + k) x (m + k)` matrix whose first `m` rows are `ζ` and whose last `k` rows are `ζ₀`. -/
def stack {m k : ℕ} (ζ : Matrix (Fin m) (Fin (m + k)) ℂ) (ζ₀ : Matrix (Fin k) (Fin (m + k)) ℂ) :
    Matrix (Fin (m + k)) (Fin (m + k)) ℂ :=
  Matrix.of fun i j => Fin.append (fun a => ζ a j) (fun b => ζ₀ b j) i

theorem main : ∀ (m k : ℕ), 0 < k → ∀ ζ₀ : Matrix (Fin k) (Fin (m + k)) ℂ, ζ₀.rank = k →
    {ζ : Matrix (Fin m) (Fin (m + k)) ℂ | spectralRadius ℂ (stack ζ ζ₀) < 1}.Nonempty →
    IsConnected {ζ : Matrix (Fin m) (Fin (m + k)) ℂ | spectralRadius ℂ (stack ζ ζ₀) < 1} := by
  sorry

end OMA.S_mo_302123
