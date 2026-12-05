import Mathlib

/-!
# Szpiro's conjecture

Source: https://en.wikipedia.org/wiki/Szpiro's_conjecture
Credit: @LordMike

"The conjecture states that given ε > 0, there exists a constant C(ε) such that for any elliptic
curve E defined over ℚ with minimal discriminant Δ and conductor f, |Δ| ≤ C(ε) · f^(6+ε)."

Reading used here: E is given by a Weierstrass equation `W` over ℤ with nonzero discriminant that is
minimal at every prime `p` (over ℤ_[p]); a global minimal model exists over ℚ, so this covers every E.
Mathlib has no conductor. At a prime p | Δ the conductor exponent is 1 for multiplicative and ≥ 2 for
additive reduction; I use `p` resp. `p ^ 2`. The true exponent at p = 2, 3 is at most 8 resp. 5, so
`N` differs from the conductor by a bounded factor, absorbed in `C(ε)`: equivalent to the original.
-/

namespace OMA.S_wp_szpiro_s_conjecture

open Classical in
/-- Conductor, up to a bounded factor: `p` at multiplicative, `p ^ 2` at additive primes. -/
noncomputable def N (W : WeierstrassCurve ℤ) : ℕ :=
  ∏ p ∈ W.Δ.natAbs.primeFactors, if h : p.Prime then
    (haveI := Fact.mk h
     if (W.map (algebraMap ℤ ℚ_[p])).HasMultiplicativeReduction ℤ_[p] then p else p ^ 2)
  else 1

theorem main : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ W : WeierstrassCurve ℤ, W.Δ ≠ 0 →
    (∀ (p : ℕ) [Fact p.Prime], (W.map (algebraMap ℤ ℚ_[p])).IsMinimal ℤ_[p]) →
    (W.Δ.natAbs : ℝ) ≤ C * (N W : ℝ) ^ (6 + ε) := by
  sorry

end OMA.S_wp_szpiro_s_conjecture
