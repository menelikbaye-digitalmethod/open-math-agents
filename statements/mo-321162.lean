import Mathlib

/-!
# On the determinant det[sec 2 pi jk/p]_{0<=j,k<=(p-1)/2}

Source: https://mathoverflow.net/questions/321162
Credit: @JeremyDevs

Question (MathOverflow 321162, Zhi-Wei Sun, 2019). Conjecture. Let `p` be an odd prime and
define `S_p := det[sec(2π jk/p)]_{0 ≤ j,k ≤ (p-1)/2}`. If `p ≡ 1 (mod 4)`, then `S_p = 0`. If
`p ≡ 3 (mod 4)`, then `s_p = (2/p) S_p / (2^{(p-3)/2} p^{(p+1)/4})` is a positive odd integer
(here `(2/p)` is the Legendre symbol; `s_3 = s_7 = s_11 = 1` and `s_19 = 19`).

`main` states the conjecture.

Conventions:
* `sec x = 1 / cos x`; the matrix is indexed by `Fin ((p-1)/2 + 1)`, i.e. `0, ..., (p-1)/2`.
* "`s_p` is a positive odd integer" is stated multiplied out: there is an odd natural number `m`
  with `(2/p) S_p = m * 2^{(p-3)/2} * p^{(p+1)/4}` (an odd natural number is positive).
-/

namespace OMA.S_mo_321162

/-- `S_p = det[sec(2π jk/p)]_{0 ≤ j,k ≤ (p-1)/2}`. -/
noncomputable def S (p : ℕ) : ℝ :=
  (Matrix.of fun j k : Fin ((p - 1) / 2 + 1) =>
    1 / Real.cos (2 * Real.pi * (((j : ℕ) * (k : ℕ) : ℕ) : ℝ) / p)).det

/-- Sun's conjecture on the secant determinant `S_p`. -/
theorem main : ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
    (p % 4 = 1 → S p = 0) ∧
    (p % 4 = 3 → ∃ m : ℕ, Odd m ∧
      (legendreSym p 2 : ℝ) * S p = (m : ℝ) * 2 ^ ((p - 3) / 2) * (p : ℝ) ^ ((p + 1) / 4)) := by
  sorry

end OMA.S_mo_321162
