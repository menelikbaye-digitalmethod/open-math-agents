import Mathlib

/-!
# Fixed-degree sharpness of the Weil bound for prime-field exponential sums

Source: https://mathoverflow.net/questions/182599
Credit: @romechenko

For each fixed degree d at least two, the largest possible absolute sum
over degree-d polynomials approaches (d - 1) times the square root of p
as p tends to infinity through primes. The lower bound is a fixed-degree
consequence of the moments for Sidon–Morse polynomials in
Fouvry–Kowalski–Michel–Sawin, https://people.math.ethz.ch/~kowalski/exp-sums.pdf.
-/

open Polynomial

namespace OMA.S_mo_182599

noncomputable def sumNorm {p : ℕ} [NeZero p] (ψ : AddChar (ZMod p) ℂ)
    (f : (ZMod p)[X]) : ℝ :=
  ‖∑ x : ZMod p, ψ (f.eval x)‖

theorem main :
    (∀ (p d : ℕ) [Fact p.Prime], 1 ≤ d → d < p →
      ∀ (ψ : AddChar (ZMod p) ℂ) (f : (ZMod p)[X]),
        ψ ≠ 1 → f.natDegree = d →
          sumNorm ψ f ≤ min (p : ℝ) (((d : ℝ) - 1) * Real.sqrt p)) ∧
    (∀ d : ℕ, 2 ≤ d → ∀ ε : ℝ, 0 < ε → ∃ P : ℕ,
      ∀ (p : ℕ) [Fact p.Prime], P ≤ p →
        ∀ ψ : AddChar (ZMod p) ℂ, ψ ≠ 1 →
          ∃ f : (ZMod p)[X], f.natDegree = d ∧
            ((d : ℝ) - 1 - ε) * Real.sqrt p ≤ sumNorm ψ f) := by
  sorry

end OMA.S_mo_182599
