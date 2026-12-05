import Mathlib

/-!
# OEIS A341687: Expansion of the 7-adic integer Sum_{k>=0} k!

Source: https://oeis.org/A341687
Credit: Sudharsan Rajendiran

A341687 lists the base-7 digits (least significant first) of the 7-adic integer `Sum_{k>=0} k!`, which is
well defined since the 7-adic valuation of `k!` tends to infinity. The entry states two
conjectures: this constant is transcendental (it is not the root of any nonzero polynomial with
integer coefficients), and it is normal: for every septenary (base-7) string `s` of length `k`, if
`N(s, n)` is the number of occurrences of `s` in the first `n` digits, then
`lim_{n -> inf} N(s, n)/n = 1/7^k`. We state both, as a conjunction.

Conventions: the constant is the `tsum` of `k!` in `ℤ_[7]` (the series is summable there). Its
digit at position `k` (`k ≥ 0`, the first digit being `a(0)` in the entry) is read off the image of
the constant in `ZMod (7^(k+1))`. A string is a list of natural numbers below `7`; an occurrence in
the first `n` digits is a start position `i` with `i + length s ≤ n` at which the digits agree with
`s`. Transcendence is `Transcendental ℤ` in `ℤ_[7]`.
-/

namespace OMA.S_oeis_a341687

/-- 7 is prime. -/
instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- The 7-adic integer `Sum_{k>=0} k!`. -/
noncomputable def c : ℤ_[7] := ∑' k : ℕ, (k.factorial : ℤ_[7])

/-- The base-7 digit of `c` at position `k` (A341687(k)). -/
noncomputable def digit (k : ℕ) : ℕ := (PadicInt.toZModPow (k + 1) c).val / 7 ^ k

open Classical in
/-- The number of occurrences of the string `s` in the first `n` digits of `c`. -/
noncomputable def occ (s : List ℕ) (n : ℕ) : ℕ :=
  ((Finset.range n).filter fun i =>
    i + s.length ≤ n ∧ ∀ j ∈ Finset.range s.length, digit (i + j) = s.getD j 0).card

open Filter Topology in
theorem main : Transcendental ℤ c ∧
    ∀ s : List ℕ, (∀ d ∈ s, d < 7) →
      Tendsto (fun n : ℕ => (occ s n : ℝ) / n) atTop (𝓝 (1 / (7 : ℝ) ^ s.length)) := by
  sorry

end OMA.S_oeis_a341687
