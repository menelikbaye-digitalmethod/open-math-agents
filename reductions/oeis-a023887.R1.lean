import OMAStatements.S_oeis_a023887

/-!
# Reduction R1 for oeis-a023887

`H1`: if `σ_n(n)` is prime then `n` is a prime power `q ^ e`.
Proved here: `e = 0` gives `σ_1(1) = 1`; for `e = 1`, `σ_q(q) = 1 + q ^ q`, which is `5` for
`q = 2` and is divisible by `q + 1` for odd `q`; and `σ_2(2) = 5` gives the converse.
`H2` is the remaining case `n = q ^ e` with `e ≥ 2`.
-/

namespace OMA.R_oeis_a023887_R1

open OMA.S_oeis_a023887

/-- If `σ_n(n)` is prime then `n` is a prime power. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → (ArithmeticFunction.sigma n n).Prime → ∃ q e : ℕ, q.Prime ∧ n = q ^ e

/-- Prime powers with exponent at least `2`. -/
def H2 : Prop :=
  ∀ q e : ℕ, q.Prime → 2 ≤ e → ¬ (ArithmeticFunction.sigma (q ^ e) (q ^ e)).Prime

theorem sigma_prime_self (q : ℕ) (hq : q.Prime) : ArithmeticFunction.sigma q q = 1 + q ^ q := by
  have := ArithmeticFunction.sigma_apply_prime_pow (k := q) (i := 1) hq
  rw [pow_one] at this
  rw [this]
  simp [Finset.sum_range_succ]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a023887.main := by
  intro h1 h2 p hp
  constructor
  · rintro ⟨n, hn, hpn⟩
    unfold a at hpn
    subst hpn
    obtain ⟨q, e, hq, rfl⟩ := h1 _ hn hp
    rcases Nat.lt_or_ge e 2 with he | he
    · interval_cases e
      · simp at hp
        exact absurd hp Nat.not_prime_one
      · rw [pow_one] at hp ⊢
        rw [sigma_prime_self q hq] at hp ⊢
        rcases hq.eq_two_or_odd' with rfl | hodd
        · norm_num
        · exfalso
          have hdvd : 1 + q ∣ 1 ^ q + q ^ q := Odd.nat_add_dvd_pow_add_pow 1 q hodd
          rw [one_pow] at hdvd
          have hq3 : 3 ≤ q := by
            have := hq.two_le
            rcases hodd with ⟨t, ht⟩
            omega
          have hlt : q < q ^ q := Nat.lt_pow_self (by omega)
          rcases hp.eq_one_or_self_of_dvd _ hdvd with h | h <;> omega
    · exact absurd hp (h2 q e hq he)
  · rintro rfl
    refine ⟨2, by norm_num, ?_⟩
    unfold a
    rw [sigma_prime_self 2 Nat.prime_two]
    norm_num

end OMA.R_oeis_a023887_R1
