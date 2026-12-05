import Mathlib

/-!
# Irrationality of the q-series Psi_q (MathOverflow 233457)

For an integer `q ≥ 2` let
`Psi_q = ∑_{n ≥ 0} 1 / ∏_{k=0}^{n-1} (q^n - q^k)`.
The question states that Fourier's proof of the irrationality of `e` adapts to show that
`Psi_q` is irrational, and then asks whether `Psi_q` is known to be transcendental.

Formalized here: only the irrationality of `Psi_q` for every integer `q ≥ 2`, which the
question states as a known fact. The series is the real `tsum` of the displayed terms
(the empty product for `n = 0` equals `1`). The transcendence question is NOT formalized.

Source: https://mathoverflow.net/questions/233457

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_233457

theorem main : ∀ q : ℕ, 2 ≤ q →
    Irrational (∑' n : ℕ, 1 / (∏ k ∈ Finset.range n, ((q : ℝ) ^ n - (q : ℝ) ^ k))) := by sorry

end OMA.S_mo_233457
