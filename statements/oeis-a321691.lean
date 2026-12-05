import Mathlib

/-!
# A321691: Approximations up to 2^n for the 2-adic integer log(-3).

Source: https://oeis.org/A321691
Credit: @xor2k

R. J. Mathar (Aug 06 2023), in the formula section of A321691:
  Conjecture: a(n) = 2*A309753(n-1).

Referenced sequence: A309753, Approximation of the 2-adic integer arctanh(2) up to 2^n.

Conventions:
* Following the comment of A321691, log(x) = -Sum_{k>=1} (1 - x)^k/k in the 2-adic field; for
  x = -3 this is the 2-adically convergent series -Sum_{k>=1} 4^k/k. `logNeg3` is this series,
  summed in Mathlib's ℚ_[2] (`tsum`; the terms tend to 0, so the series is summable).
* Following the comment of A309753, arctanh(x) = x + x^3/3 + x^5/5 + ...; `arctanh2` is this
  series at x = 2, summed in ℚ_[2].
* The approximation up to 2^n of a 2-adic integer z is the unique natural number r < 2^n with
  z ≡ r (mod 2^n), which is Mathlib's `PadicInt.appr z n` (the lift of PARI's z + O(2^n), as in the
  PARI programs of both entries). The definitions take this approximation if the number has norm
  at most 1 (it does; both are 2-adic integers) and 0 otherwise.
* Offsets 0 for both sequences; the conjecture is stated for n ≥ 1, where A309753(n-1) is defined.

Numerical check: a Python copy of the definitions (exact rational partial sums reduced mod 2^n,
with enough terms that the omitted tail is divisible by 2^n) gives for A321691
0, 0, 0, 4, 4, 20, 52, 116, 244, 244, 244, 244, 2292, 2292, 10484, 26868, 59636, 59636, 190708, ...;
compared with DATA: identical for all 34 terms of A321691 and all 35 terms of A309753.
The conjectured identity holds for 1 ≤ n < 300.
-/

namespace OMA.S_oeis_a321691

/-- The 2-adic number log(-3) = -Sum_{k>=1} (1 - (-3))^k / k. -/
noncomputable def logNeg3 : ℚ_[2] :=
  -∑' k : ℕ, (1 - (-3 : ℚ_[2])) ^ (k + 1) / ((k : ℚ_[2]) + 1)

/-- The 2-adic number arctanh(2) = Sum_{j>=0} 2^(2j+1) / (2j+1). -/
noncomputable def arctanh2 : ℚ_[2] :=
  ∑' j : ℕ, (2 : ℚ_[2]) ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℚ_[2])

/-- The approximation up to 2^n (the representative in [0, 2^n)) of a 2-adic integer. -/
noncomputable def approx (z : ℚ_[2]) (n : ℕ) : ℕ :=
  if h : ‖z‖ ≤ 1 then PadicInt.appr (⟨z, h⟩ : ℤ_[2]) n else 0

/-- A321691: approximations up to 2^n for the 2-adic integer log(-3). -/
noncomputable def a (n : ℕ) : ℕ := approx logNeg3 n

/-- A309753: approximation of the 2-adic integer arctanh(2) up to 2^n. -/
noncomputable def a309753 (n : ℕ) : ℕ := approx arctanh2 n

/-- Mathar's conjecture: a(n) = 2*A309753(n-1) for n ≥ 1. -/
theorem main : ∀ n : ℕ, 1 ≤ n → a n = 2 * a309753 (n - 1) := by
  sorry

end OMA.S_oeis_a321691
