import Mathlib

/-!
# Telescoping and finite-difference series for the Riemann zeta function

Source: https://mathoverflow.net/questions/192124
Credit: @romechenko

The symmetric summand in the question starts at the integer two. Grouping
the sum-integral errors using the trapezoid rule gives a second form on the
same half-plane. The Hasse finite-difference series provides a separate
expansion throughout the complex plane away from the pole.
-/

namespace OMA.S_mo_192124

noncomputable def symmetricTerm (s : ℂ) (n : ℕ) : ℂ :=
  let k : ℂ := (n : ℂ) + 2
  (k + s) / (k + 1) ^ s - (k - s) / (k - 1) ^ s

noncomputable def invPower (s : ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) ^ (-s)

noncomputable def trapezoidTerm (s : ℂ) (n : ℕ) : ℂ :=
  let a : ℝ := (n : ℝ) + 1
  (invPower s a + invPower s (a + 1)) / 2 -
    ∫ x in a..(a + 1), invPower s x

noncomputable def hasseTerm (s : ℂ) (n : ℕ) : ℂ :=
  (∑ j ∈ Finset.range (n + 1),
    (-1 : ℂ) ^ j * (n.choose j : ℂ) * ((j : ℂ) + 1) ^ (1 - s)) / ((n : ℂ) + 1)

theorem main :
    (∀ s : ℂ, -1 < s.re → s ≠ 1 →
      Summable (fun n : ℕ => ‖symmetricTerm s n‖) ∧
      Summable (fun n : ℕ => ‖trapezoidTerm s n‖) ∧
      riemannZeta s =
        (s + (s + 1) / (2 : ℂ) ^ s + ∑' n : ℕ, symmetricTerm s n) / (2 * (s - 1)) ∧
      riemannZeta s = 1 / (s - 1) + 1 / 2 + ∑' n : ℕ, trapezoidTerm s n) ∧
    (∀ s : ℂ, s ≠ 1 →
      Summable (fun n : ℕ => ‖hasseTerm s n‖) ∧
      riemannZeta s = (∑' n : ℕ, hasseTerm s n) / (s - 1)) := by
  sorry

end OMA.S_mo_192124
