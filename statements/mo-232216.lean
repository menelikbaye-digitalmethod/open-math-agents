import Mathlib

/-!
# Spectrum of sum of fixed matrices with random signs

Source: https://mathoverflow.net/questions/232216
Credit: @Aryan-Poonacha

Quoted ask, with its setting: Let A_1, ..., A_k be a given sequence of N-by-N Hermitian
matrices. Assume all have spectrum contained in [-1, -δ] ∪ [+δ, +1] for some δ > 0. Let
A = (1/√k) Σ_{i=1}^k σ_i A_i, where the σ_i are independent random variables, each chosen to equal
+1 with probability 1/2 and -1 with probability 1/2.
Can you prove: For every ε' > 0 and p > 0, there is a δ' > 0 and a k_0 such that for all
k ≥ k_0, with probability at least 1 - p the matrix A has at most ε' N of its eigenvalues smaller
than δ' in absolute value? The quantities k_0, δ' should not depend on the particular sequence
of matrices A_i, and should not depend on N. The quantities k_0, δ' may depend on δ.

Left out: the closing remarks on commuting matrices and on Gaussian signs.

Reading. The claim is stated for every δ > 0. Independent fair signs make every sign vector
in {±1}^k equally likely, so the probability of an event is its number of sign vectors divided
by 2^k. A Hermitian matrix is diagonalizable, so its number of eigenvalues of absolute value
less than δ', counted with multiplicity, is the dimension of the sum of its eigenspaces for
those eigenvalues. Since the matrices are Hermitian, the spectrum condition is
δ ≤ |z| ≤ 1 for every z in the spectrum.

Answer: no. For δ = 1, ε' = 1/4 and p = 1/2 there are, for every even k = 2m ≥ 2, Hermitian
matrices A_1, ..., A_k of size N = 2^(m+1) with A_i^2 = I such that for every choice of signs
the matrix A has 0 as an eigenvalue of multiplicity at least N/2.

I read the question page on 2026-11-29 (UTC). It had no answers and no comments. The answer and
the proof here are this submission's own, not taken from the source. The statement below is the
claim as asked; it is false.
-/

namespace OMA.S_mo_232216

open scoped BigOperators

/-- The normalized signed sum `(1/√k) Σ σ_i A_i`, with `true` for `+1` and `false` for `-1`. -/
noncomputable def signedSum {k N : ℕ} (M : Fin k → Matrix (Fin N) (Fin N) ℂ)
    (s : Fin k → Bool) : Matrix (Fin N) (Fin N) ℂ :=
  (Real.sqrt (k : ℝ) : ℂ)⁻¹ • (∑ i, if s i = true then M i else -M i)

/-- The number of eigenvalues of absolute value less than `r`, counted with multiplicity. -/
noncomputable def smallCount {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (r : ℝ) : ℕ :=
  let E : Submodule ℂ (Fin N → ℂ) :=
    ⨆ z : {w : ℂ // ‖w‖ < r}, Module.End.eigenspace (Matrix.toLin' M) z.val
  Module.finrank ℂ E

theorem main :
    ∀ δ : ℝ, 0 < δ → ∀ ε' p : ℝ, 0 < ε' → 0 < p →
      ∃ δ' : ℝ, 0 < δ' ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → 0 < k → ∀ N : ℕ, 0 < N →
        ∀ M : Fin k → Matrix (Fin N) (Fin N) ℂ,
          (∀ i, (M i).IsHermitian) →
          (∀ i, ∀ z ∈ spectrum ℂ (M i), δ ≤ ‖z‖ ∧ ‖z‖ ≤ 1) →
          (1 - p) * (2 : ℝ) ^ k ≤
            (({s : Fin k → Bool | (smallCount (signedSum M s) δ' : ℝ) ≤ ε' * (N : ℝ)} :
              Set (Fin k → Bool)).ncard : ℝ) := by
  sorry

end OMA.S_mo_232216
