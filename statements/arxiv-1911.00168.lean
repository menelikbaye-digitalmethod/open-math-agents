import Mathlib

/-!
# The radical of the least common multiple of polynomial values

Source: https://arxiv.org/abs/1911.00168
(An improved bound on the least common multiple of polynomial sequences)
Credit: @faddat

From the abstract. Cilleruelo conjectured that if f in Z[x] of degree d >= 2 is
irreducible over the rationals, then log lcm(f(1), ..., f(N)) ~ (d - 1) N log N as
N -> infinity. The authors make the stronger conjecture that, for such f,

  log rad lcm(f(1), ..., f(N)) ~ (d - 1) N log N   as N -> infinity,

where rad(m) is the product of the distinct primes dividing m.

An irreducible polynomial of degree at least 2 has no rational root, so no f(n)
vanishes and the least common multiple is a positive integer; it is taken here of the
absolute values |f(1)|, ..., |f(N)|.
-/

namespace OMA.S_arxiv_1911_00168

open Polynomial in
/-- `lcm(f(1), ..., f(N))`, as a natural number. -/
noncomputable def lcmValues (f : ℤ[X]) (N : ℕ) : ℕ :=
  (Finset.Icc 1 N).lcm (fun n : ℕ => (f.eval (n : ℤ)).natAbs)

/-- The radical of a natural number: the product of its distinct prime divisors. -/
def rad (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

open Polynomial in
/-- Conjecture: `log rad lcm(f(1), ..., f(N)) ~ (d - 1) N log N` for every `f ∈ ℤ[x]` of
degree `d ≥ 2` that is irreducible over the rationals. -/
theorem main : ∀ f : ℤ[X], 2 ≤ f.natDegree →
    Irreducible (f.map (Int.castRingHom ℚ)) →
    Asymptotics.IsEquivalent Filter.atTop
      (fun N : ℕ => Real.log (rad (lcmValues f N) : ℝ))
      (fun N : ℕ => ((f.natDegree : ℝ) - 1) * (N : ℝ) * Real.log (N : ℝ)) := by
  sorry

end OMA.S_arxiv_1911_00168
