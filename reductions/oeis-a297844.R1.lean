import OMAStatements.S_oeis_a297844

/-!
# Reduction of A297844 (`a(m) = ∑_{d ∣ m} max(d, m/d)^5 = 2p^5` forces `p` prime)

For `m = 1` the sum is `1`, which is not of the form `2p^5`. For a prime `m` the divisors are
`1` and `m`, so `a(m) = 2m^5`, and `2m^5 = 2p^5` gives `p = m`, a prime. The composite case is
split by the parity of `m`.
-/

namespace OMA.R_oeis_a297844_R1

open OMA.S_oeis_a297844

/-- Even composite `m` with `a(m) = 2p^5` have `p` prime. -/
def H1 : Prop := ∀ p m : ℕ, 1 < m → ¬ m.Prime → Even m → a m = 2 * p ^ 5 → p.Prime

/-- Odd composite `m` with `a(m) = 2p^5` have `p` prime. -/
def H2 : Prop := ∀ p m : ℕ, 1 < m → ¬ m.Prime → Odd m → a m = 2 * p ^ 5 → p.Prime

theorem a_prime (m : ℕ) (hm : m.Prime) : a m = 2 * m ^ 5 := by
  unfold a
  rw [hm.divisors, Finset.sum_pair (Ne.symm hm.one_lt.ne'), Nat.div_one,
    Nat.div_self hm.pos, max_eq_right hm.one_lt.le, max_eq_left hm.one_lt.le]
  ring

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a297844.main := by
  intro h1 h2 p m hm ha
  by_cases hm1 : m = 1
  · subst hm1
    unfold a at ha
    simp at ha
    omega
  by_cases hmp : m.Prime
  · rw [a_prime m hmp] at ha
    have : m ^ 5 = p ^ 5 := by omega
    rw [← Nat.pow_left_injective (by norm_num : (5 : ℕ) ≠ 0) this]
    exact hmp
  · rcases Nat.even_or_odd m with he | ho
    · exact h1 p m (by omega) hmp he ha
    · exact h2 p m (by omega) hmp ho ha

end OMA.R_oeis_a297844_R1
