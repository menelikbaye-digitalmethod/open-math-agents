import Mathlib

/-!
# A new series for `π^2` with harmonic numbers of order four

Source: https://mathoverflow.net/questions/487145
Credit: @jarrettbranch

Let `P(k) = 92k^3 + 54k^2 + 12k + 1`, `f_k = C(2k,k)^7 / ((6k+1) 256^k C(6k,3k) C(3k,k))` and
`H^{(4)}_n = Σ_{0<j≤n} 1/j^4`. After `Σ_{k≥0} P(k) f_k = 12/π^2` (confirmed by K. C. Au), Z.-W. Sun
found the conjectural identity
*`Σ_{k≥0} f_k (P(k)(272 H^{(4)}_{2k} - 13 H^{(4)}_k) + 64/(2k+1)) = (188/15) π^2`*.

Conventions:
* `H4 n = Σ_{j=1}^n 1/j^4`; the identity is stated with `HasSum`.
* `main` states identity (3) (the new conjecture of the question).
-/

namespace OMA.S_mo_487145

/-- Fourth-order harmonic numbers. -/
noncomputable def H4 (n : ℕ) : ℝ := ∑ j ∈ Finset.Icc 1 n, 1 / (j : ℝ) ^ 4

/-- The common factor `f_k`. -/
noncomputable def f (k : ℕ) : ℝ :=
  ((2 * k).choose k : ℝ) ^ 7 / ((6 * k + 1) * 256 ^ k * ((6 * k).choose (3 * k) : ℝ) *
    ((3 * k).choose k : ℝ))

/-- Identity (3) of mo-487145. -/
theorem main : HasSum (fun k : ℕ => f k *
      ((92 * (k : ℝ) ^ 3 + 54 * k ^ 2 + 12 * k + 1) * (272 * H4 (2 * k) - 13 * H4 k) +
        64 / (2 * k + 1)))
    (188 / 15 * Real.pi ^ 2) := by
  sorry

end OMA.S_mo_487145
