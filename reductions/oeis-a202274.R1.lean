import OMAStatements.S_oeis_a202274

/-!
# Reduction of A202274 (odd prime powers with sigma equal to 2^m - 1)

The case of odd exponent is settled: then `sigma(p^e)` is a sum of an even number of odd
terms, hence even, while `2^m - 1` is odd or zero. The even exponents remain. The exponent
`e = 2` is the equation `p^2 + p + 2 = 2^m`, that is `(2p+1)^2 + 7 = 2^(m+2)`, an instance of
the Ramanujan-Nagell equation; it is split off as `H1`. The exponents `e >= 4` form `H2`.
-/

namespace OMA.R_oeis_a202274_R1

open Finset

/-- Exponent two: the Ramanujan-Nagell case. -/
def H1 : Prop := ∀ p m : ℕ, p.Prime → Odd p →
    ArithmeticFunction.sigma 1 (p ^ 2) = 2 ^ m - 1 → p = 5

/-- Even exponents at least four admit no solution. -/
def H2 : Prop := ∀ p e m : ℕ, p.Prime → Odd p → Even e → 4 ≤ e →
    ArithmeticFunction.sigma 1 (p ^ e) ≠ 2 ^ m - 1

theorem geom_mod_two (p : ℕ) (hp : Odd p) (n : ℕ) :
    (∑ k ∈ range n, p ^ k) % 2 = n % 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.add_mod, ih]
    have : p ^ n % 2 = 1 := Nat.odd_iff.mp (hp.pow)
    rw [this]; omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a202274.main := by
  intro h1 h2 p e m hp hpo he hs
  rcases Nat.even_or_odd e with hev | hod
  · by_cases h4 : 4 ≤ e
    · exact absurd hs (h2 p e m hp hpo hev h4)
    · have : e = 2 := by obtain ⟨k, hk⟩ := hev; omega
      subst this
      rw [h1 p m hp hpo hs]; norm_num
  · exfalso
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp] at hs
    have hmod := geom_mod_two p hpo (e + 1)
    have hpos : 0 < ∑ k ∈ range (e + 1), p ^ k :=
      sum_pos (fun k _ => pow_pos hp.pos k) ⟨0, by simp⟩
    obtain ⟨k, hk⟩ := hod
    rw [hs] at hmod hpos
    rcases m with _ | m
    · simp at hpos
    · have h2m : 2 ^ (m + 1) % 2 = 0 := by simp [Nat.pow_succ, Nat.mul_mod_left]
      have h2p : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
      omega

end OMA.R_oeis_a202274_R1
