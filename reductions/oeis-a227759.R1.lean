import OMAStatements.S_oeis_a227759

/-!
# Reduction R1 for oeis-a227759

`f n = 0` means `σ(σ(n)) = σ(n) + n`.
* If `n = 2 ^ k - 1` is prime then `σ(n) = 2 ^ k` and `σ(2 ^ k) = 2 ^ (k + 1) - 1 = σ(n) + n`;
  this direction is proved below.
* If `n` is prime and `σ(σ(n)) = σ(n) + n`, then `σ(n + 1) = 2 (n + 1) - 1`, so `n + 1` is
  almost perfect. `H1` is the almost-perfect-number conjecture (every almost perfect number is a
  power of two), which gives `n = 2 ^ q - 1`. `H2` is the case where `n` is not prime.
-/

namespace OMA.R_oeis_a227759_R1

open OMA.S_oeis_a227759

/-- The almost-perfect-number conjecture. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ArithmeticFunction.sigma 1 k = 2 * k - 1 → ∃ q : ℕ, k = 2 ^ q

/-- No composite `n` (or `n = 1`) satisfies `σ(σ(n)) = σ(n) + n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ¬ n.Prime →
    ArithmeticFunction.sigma 1 (ArithmeticFunction.sigma 1 n) ≠ ArithmeticFunction.sigma 1 n + n

theorem sigma_prime {p : ℕ} (hp : p.Prime) : ArithmeticFunction.sigma 1 p = p + 1 := by
  rw [ArithmeticFunction.sigma_one_apply, Nat.Prime.sum_divisors hp, add_comm]

theorem geom_two (q : ℕ) : (∑ i ∈ Finset.range q, 2 ^ i) + 1 = 2 ^ q := by
  induction q with
  | zero => simp
  | succ q ih => rw [Finset.sum_range_succ, pow_succ]; omega

theorem sigma_two_pow (q : ℕ) : ArithmeticFunction.sigma 1 (2 ^ q) = 2 ^ (q + 1) - 1 := by
  rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_prime_pow Nat.prime_two]
  have := geom_two (q + 1)
  omega

theorem f_eq_zero (n : ℕ) : f n = 0 ↔
    ArithmeticFunction.sigma 1 (ArithmeticFunction.sigma 1 n) = ArithmeticFunction.sigma 1 n + n := by
  unfold f
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a227759.main := by
  intro h1 h2 n hn
  rw [f_eq_zero]
  constructor
  · intro h
    by_cases hp : n.Prime
    · rw [sigma_prime hp] at h
      have h2n : 2 ≤ n + 1 := by have := hp.two_le; omega
      obtain ⟨q, hq⟩ := h1 (n + 1) h2n (by omega)
      exact ⟨hp, q, by omega⟩
    · exact absurd h (h2 n hn hp)
  · rintro ⟨hp, k, hk⟩
    have hk1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hs : ArithmeticFunction.sigma 1 n = 2 ^ k := by rw [sigma_prime hp]; omega
    rw [hs, sigma_two_pow, pow_succ]
    omega

end OMA.R_oeis_a227759_R1
