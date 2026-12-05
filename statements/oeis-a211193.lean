import Mathlib

/-!
# A211193: E.g.f.: exp((1+x)^(1+x)-1).

Source: https://oeis.org/A211193
Credit: @thatoneguy006

The conjecture stated here, from the entry:

  Conjecture: For n > 1, a(n) == 1 (mod n). - Mélika Tebni, Aug 22 2021

Definitions (over ℚ).
* log(1+x) is the power series Sum_{k>=1} (-1)^(k+1) x^k / k, and
  (1+x)^(1+x) = exp((1+x) log(1+x)); both inner series have constant term 0, so the
  substitutions below are the usual composition of formal power series.
* The e.g.f. is exp((1+x)^(1+x) - 1), and a(n) = n! [x^n] of it (offset 0). This gives the data
  1, 1, 3, 10, 45, 221, 1315, 8324, ... (all integers).
* The congruence a(n) == 1 (mod n) is stated as: a(n) = 1 + n*k for some integer k.
-/

namespace OMA.S_oeis_a211193

open PowerSeries

/-- `log (1 + x) = Sum_{k ≥ 1} (-1)^(k+1) x^k / k`. -/
noncomputable def logOnePlus : ℚ⟦X⟧ :=
  mk fun k => if k = 0 then 0 else (-1 : ℚ) ^ (k + 1) / (k : ℚ)

/-- `(1 + x)^(1 + x) = exp ((1 + x) log (1 + x))`. -/
noncomputable def powSelf : ℚ⟦X⟧ := (exp ℚ).subst ((1 + X) * logOnePlus)

/-- The e.g.f. `exp ((1 + x)^(1 + x) - 1)`. -/
noncomputable def egf : ℚ⟦X⟧ := (exp ℚ).subst (powSelf - 1)

/-- A211193(n) = n! [x^n] egf. -/
noncomputable def a (n : ℕ) : ℚ := (n.factorial : ℚ) * coeff n egf

/-- Tebni's conjecture: `a(n) ≡ 1 (mod n)` for `n > 1`. -/
theorem main : ∀ n : ℕ, 1 < n → ∃ k : ℤ, a n = 1 + (n : ℚ) * k := by
  sorry

end OMA.S_oeis_a211193
