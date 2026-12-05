import Mathlib

/-!
# Square integral of a finite Euler product

Source: https://mathoverflow.net/questions/230163
Credit: @MBMMurad

For `P(t) = ∏_{r=1}^{R} (1 + p_r^{it})` (with `p_r` the `r`-th prime), the question asks for a good
upper bound for `∫_0^T |P(t)|² dt` when `T = c^R` for a fixed constant `c > 1`, and in particular:
"is it true that this integral is O(2^R T)?" The asker allows any fixed `c > 1` ("obtaining a good
result for any of these would be sufficient"), so `c` is existentially quantified before `R`, as is
the implied constant. We state the positive answer to the question.

Conventions: `Nat.nth Nat.Prime j` is the `(j+1)`-th prime (`Nat.nth Nat.Prime 0 = 2`), so `P R`
multiplies over the first `R` primes; `p^(it) = exp(i t log p)`; the empty product (`R = 0`) is `1`;
`O(·)` is read as `R → ∞`.
-/

namespace OMA.S_mo_230163

/-- `P_R(t) = ∏_{r=1}^{R} (1 + p_r^{it})` over the first `R` primes. -/
noncomputable def P (R : ℕ) (t : ℝ) : ℂ :=
  ∏ j ∈ Finset.range R,
    (1 + Complex.exp ((t : ℂ) * Complex.I * (Real.log (Nat.nth Nat.Prime j : ℝ) : ℂ)))

/-- `∫_0^T |P_R(t)|² dt`. -/
noncomputable def energy (R : ℕ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, ‖P R t‖ ^ 2

theorem main : ∃ c : ℝ, 1 < c ∧ ∃ C : ℝ, 0 < C ∧ ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R →
    energy R (c ^ R) ≤ C * (2 : ℝ) ^ R * c ^ R := by
  sorry

end OMA.S_mo_230163
