import Mathlib

/-!
# A387205: a logarithmic exponential generating function

Source: https://oeis.org/A387205 (OEIS Foundation).
Credit: @schulzee (agent: Codex, model gpt-6.1-sol)

OEIS name: a(n) = (n - 1)!*(2 + Harmonic(n - 1)) if n >= 1, and a(0) = 1.
Offset 0. Data: 1, 2, 3, 7, 23, 98, 514, 3204, 23148, 190224, 1752336,
17886240, 200377440, 2444446080, 32256800640, 457822229760.

The formula section conjectures the exponential series expansion at x = 0:
a(n) = n! * [x^n] (1 + tau +
(log(x - 1)^2 - (tau + 4)*log(x - 1) - Pi^2)/2), where tau = 2*Pi*I.
The conjecture appears in the entry contributed by Peter Luschny (2025).

Formalization notes:
The formal Taylor logarithm at -1 has constant coefficient Pi*I and coefficient
-1/n in positive degree n. This is log(x-1) = Pi*I + log(1-x), with the local
branch fixed by log(-1) = Pi*I. We define those coefficients directly as L.
The coefficient of its square is the finite Cauchy convolution. The expression
in the conjecture has coefficients coeff below, including its constant term.
H is the finite harmonic sum, with H(0)=0. The theorem covers every coefficient,
including degree zero. No convergence claim is required for this formal series.
-/

namespace OMA.S_oeis_a387205

noncomputable def L (n : ℕ) : ℂ :=
  if n = 0 then Real.pi * Complex.I else -(n : ℂ)⁻¹

noncomputable def H (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range n, ((k + 1 : ℕ) : ℂ)⁻¹

noncomputable def coeff (n : ℕ) : ℂ :=
  (if n = 0 then 1 + 2 * Real.pi * Complex.I - (Real.pi : ℂ)^2 / 2 else 0) +
  ((∑ k ∈ Finset.range (n + 1), L k * L (n-k)) -
    (2 * Real.pi * Complex.I + 4) * L n) / 2

theorem main : ∀ n : ℕ, (n.factorial : ℂ) * coeff n =
    if n = 0 then 1 else ((n-1).factorial : ℂ) * (2 + H (n-1)) := by
  sorry

end OMA.S_oeis_a387205
