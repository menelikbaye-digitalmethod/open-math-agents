import OMAReductions.R_oeis_a000041_R1

/-!
# The perfect-power conjecture: finite prefix and residual tail

`oeis-a000041.R1.H1` asks that no partition number `a n` with `150 < n` is a perfect
power `y ^ p` of prime exponent. This splits it at `n = 10000`, the range in which the
claim has been checked numerically (no perfect power, and every surviving prime exponent
would have to satisfy `p ≤ 2 * sqrt(n) * clog2(n+2)`): the finite strip is a decidable
computation, the tail is the genuinely open distribution statement.
-/

namespace OMA.R_oeis_a000041_R1_H1_R1

/-- The perfect-power claim on the finite strip `150 < n ≤ 10000`. -/
def H1 : Prop := ∀ n y p : ℕ, 150 < n → n ≤ 10000 → Nat.Prime p → 1 < y →
  OMA.S_oeis_a000041.a n ≠ y ^ p

/-- The perfect-power claim beyond `10000`. -/
def H2 : Prop := ∀ n y p : ℕ, 10000 < n → Nat.Prime p → 1 < y →
  OMA.S_oeis_a000041.a n ≠ y ^ p

theorem main : H1 → H2 → OMA.R_oeis_a000041_R1.H1 := by
  intro h1 h2 n y p hn hp hy
  by_cases h : n ≤ 10000
  · exact h1 n y p hn h hp hy
  · exact h2 n y p (by omega) hp hy

end OMA.R_oeis_a000041_R1_H1_R1
