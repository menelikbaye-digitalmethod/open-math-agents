import OMAStatements.S_oeis_a190786

/-!
# Reduction of A190786 (`σ(2m - 1) = 3m` forces `m` even)

If `m` is odd then `σ(2m - 1) = 3m` is odd. For odd `k = 2m - 1`, a prime `p` occurring to an
odd power `e` makes `σ(p^e) = 1 + p + ... + p^e` even (an even number of odd terms), and by
multiplicativity `σ(k)` would be even. So every exponent of `2m - 1` is even. The remaining
case is split into prime powers and the rest.
-/

namespace OMA.R_oeis_a190786_R1

open ArithmeticFunction Finset

/-- No odd `m` makes `2m - 1` a prime power with `σ(2m - 1) = 3m`. -/
def H1 : Prop := ∀ m : ℕ, 0 < m → Odd m → (∀ p, Even ((2 * m - 1).factorization p)) →
    IsPrimePow (2 * m - 1) → sigma 1 (2 * m - 1) ≠ 3 * m

/-- No odd `m` with `2m - 1` not a prime power and all exponents even has `σ(2m - 1) = 3m`. -/
def H2 : Prop := ∀ m : ℕ, 0 < m → Odd m → (∀ p, Even ((2 * m - 1).factorization p)) →
    ¬ IsPrimePow (2 * m - 1) → sigma 1 (2 * m - 1) ≠ 3 * m

theorem geom_mod_two (p : ℕ) (hp : Odd p) (n : ℕ) :
    (∑ i ∈ range n, p ^ i) % 2 = n % 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.add_mod, ih]
    have : p ^ n % 2 = 1 := Nat.odd_iff.mp (hp.pow)
    rw [this]; omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a190786.main := by
  intro h1 h2 m hm hs
  by_contra hev
  have hmo : Odd m := Nat.not_even_iff_odd.mp hev
  have hk0 : 2 * m - 1 ≠ 0 := by omega
  have hkodd : Odd (2 * m - 1) := ⟨m - 1, by omega⟩
  have hexp : ∀ p, Even ((2 * m - 1).factorization p) := by
    intro p
    by_contra hpe
    have hpo : Odd ((2 * m - 1).factorization p) := Nat.not_even_iff_odd.mp hpe
    have hsupp : p ∈ (2 * m - 1).factorization.support := by
      rw [Finsupp.mem_support_iff]; intro h0; rw [h0] at hpo; simp at hpo
    have hpk : p ∈ (2 * m - 1).primeFactors := by rwa [← Nat.support_factorization]
    have hpp := (Nat.mem_primeFactors.mp hpk).1
    have hpodd : Odd p := Odd.of_dvd_nat hkodd (Nat.mem_primeFactors.mp hpk).2.1
    have h2p : 2 ∣ sigma 1 (p ^ (2 * m - 1).factorization p) := by
      rw [sigma_one_apply_prime_pow hpp]
      apply Nat.dvd_of_mod_eq_zero
      rw [geom_mod_two p hpodd]
      obtain ⟨t, ht⟩ := hpo
      omega
    have h2s : 2 ∣ sigma 1 (2 * m - 1) := by
      rw [IsMultiplicative.multiplicative_factorization _ isMultiplicative_sigma hk0]
      exact h2p.trans (Finset.dvd_prod_of_mem _ hsupp)
    rw [hs] at h2s
    obtain ⟨t, ht⟩ := hmo
    omega
  by_cases hpp : IsPrimePow (2 * m - 1)
  · exact h1 m hm hmo hexp hpp hs
  · exact h2 m hm hmo hexp hpp hs

end OMA.R_oeis_a190786_R1
