import Mathlib

/-!
# The l^p norm of the Riesz-Titchmarsh discrete Hilbert transform

Source: https://arxiv.org/abs/2210.00027
(Banuelos, Kwasnicki, The l^p norm of the Riesz-Titchmarsh transform for even integer p)
Credit: @faddat

From the paper. The Riesz-Titchmarsh operator is
  (R a)_n = (1/pi) * sum_{m in Z} a_{n-m} / (m + 1/2).
A conjecture that has remained open for almost a century states that for p in
(1, infinity) the norm of R on l^p(Z) equals the norm of the (continuous) Hilbert
transform on L^p(R).

The norm of the Hilbert transform on L^p(R) was found by Pichorides and by Cole: it is
tan(pi / (2p)) for 1 < p <= 2 and cot(pi / (2p)) for p >= 2. The conjecture is stated
below with this explicit value.

The operator norm on l^p(Z) is computed on finitely supported real sequences, which are
dense in l^p(Z); a bounded operator with a real kernel has the same norm on real and on
complex l^p. Substituting j = n - m, (R a)_n = (1/pi) * sum_j a_j / (n - j + 1/2).
-/

namespace OMA.S_arxiv_2210_00027

/-- The Riesz–Titchmarsh transform of a finitely supported sequence. -/
noncomputable def R (a : ℤ →₀ ℝ) (n : ℤ) : ℝ :=
  1 / Real.pi * a.sum (fun j x => x / (((n : ℝ) - (j : ℝ)) + 1 / 2))

/-- The norm of the Hilbert transform on `L^p(ℝ)` (Pichorides, Cole). -/
noncomputable def hilbertNorm (p : ℝ) : ℝ :=
  if p ≤ 2 then Real.tan (Real.pi / (2 * p)) else 1 / Real.tan (Real.pi / (2 * p))

/-- The constants `C` for which `‖R a‖_p ≤ C ‖a‖_p` for all finitely supported `a`. -/
def boundConstants (p : ℝ) : Set ℝ :=
  {C : ℝ | 0 ≤ C ∧ ∀ a : ℤ →₀ ℝ, Summable (fun n : ℤ => |R a n| ^ p) ∧
    (∑' n : ℤ, |R a n| ^ p) ≤ C ^ p * a.sum (fun _ x => |x| ^ p)}

/-- Conjecture: for `1 < p < ∞` the `ℓ^p(ℤ)` operator norm of `R` equals the `L^p(ℝ)`
norm of the Hilbert transform. -/
theorem main : ∀ p : ℝ, 1 < p → IsLeast (boundConstants p) (hilbertNorm p) := by
  sorry

end OMA.S_arxiv_2210_00027
