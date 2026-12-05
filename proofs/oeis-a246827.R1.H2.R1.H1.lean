import OMAReductions.R_oeis_a246827_R1_H2_R1
import Mathlib

/-! An even perfect number `2^k M` (`M = 2^(k+1) - 1` prime) coprime to the odd `n` doubles
its abundancy: `σ(2^k M n) = (2^(k+1) - 1) 2^(k+1) σ(n)`. -/

lemma OMA.A246827H2.perfect (k M n : ℕ) (hM : M.Prime) (hM2 : M ≠ 2) (hk : M + 1 = 2 ^ (k + 1))
    (hn : Odd n) (hMn : ¬ M ∣ n) :
    ∃ x : ℕ, 0 < x ∧
      (ArithmeticFunction.sigma 1 x : ℚ) / x = 2 * (ArithmeticFunction.sigma 1 n : ℚ) / n := by
  have h2k : ArithmeticFunction.sigma 1 (2 ^ k) = M := by
    rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two, Nat.geomSum_eq le_rfl]
    omega
  have hσM : ArithmeticFunction.sigma 1 M = M + 1 := by
    have := ArithmeticFunction.sigma_one_apply_prime_pow hM (i := 1)
    rw [pow_one] at this
    rw [this]
    simp [Finset.sum_range_succ]
    ring
  have hc1 : Nat.Coprime (2 ^ k) M :=
    Nat.Coprime.pow_left _ ((Nat.coprime_primes Nat.prime_two hM).2 (Ne.symm hM2))
  have hcop : Nat.Coprime (2 ^ k * M) n :=
    Nat.Coprime.mul (Nat.Coprime.pow_left _ (Nat.coprime_two_left.2 hn))
      ((Nat.Prime.coprime_iff_not_dvd hM).2 hMn)
  have hn0 : 0 < n := hn.pos
  have hPpos : 0 < 2 ^ k * M := Nat.mul_pos (by positivity) hM.pos
  refine ⟨2 ^ k * M * n, Nat.mul_pos hPpos hn0, ?_⟩
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc1, h2k, hσM, hk]
  have hM0 : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne_zero
  have hn0' : (n : ℚ) ≠ 0 := by exact_mod_cast hn0.ne'
  push_cast
  field_simp
  ring

lemma OMA.A246827H2.cop {a p n : ℕ} (ha : a ∣ n) (hp : p ∣ n) (hc : Nat.Coprime a p) :
    a * p ∣ n :=
  Nat.Coprime.mul_dvd_of_dvd_of_dvd hc ha hp

set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a246827_R1_H2_R1.H1 := by
  intro n _ hodd _ hN
  by_contra hno
  have T : ∀ k M : ℕ, M.Prime → M ≠ 2 → M + 1 = 2 ^ (k + 1) → M ∣ n := by
    intro k M hM hM2 hk
    by_contra hMn
    exact hno (OMA.A246827H2.perfect k M n hM hM2 hk hodd hMn)
  have d3 : 3 ∣ n := T 1 3 (by norm_num) (by norm_num) (by norm_num)
  have d7 : 7 ∣ n := T 2 7 (by norm_num) (by norm_num) (by norm_num)
  have d31 : 31 ∣ n := T 4 31 (by norm_num) (by norm_num) (by norm_num)
  have d127 : 127 ∣ n := T 6 127 (by norm_num) (by norm_num) (by norm_num)
  have d8191 : 8191 ∣ n := T 12 8191 (by norm_num) (by norm_num) (by norm_num)
  have d131071 : 131071 ∣ n := T 16 131071 (by norm_num) (by norm_num) (by norm_num)
  have d524287 : 524287 ∣ n := T 18 524287 (by norm_num) (by norm_num) (by norm_num)
  have d2147483647 : 2147483647 ∣ n := T 30 2147483647 (by norm_num) (by norm_num) (by norm_num)
  apply hN
  have e1 := OMA.A246827H2.cop d3 d7 (by norm_num)
  have e2 := OMA.A246827H2.cop e1 d31 (by norm_num)
  have e3 := OMA.A246827H2.cop e2 d127 (by norm_num)
  have e4 := OMA.A246827H2.cop e3 d8191 (by norm_num)
  have e5 := OMA.A246827H2.cop e4 d131071 (by norm_num)
  have e6 := OMA.A246827H2.cop e5 d524287 (by norm_num)
  exact OMA.A246827H2.cop e6 d2147483647 (by norm_num)
