import OMAStatements.S_mse_1402023
import Mathlib

/-! Reduction of the divisor identity to two statements about the prime
factorizations of a number and its divisor sum. -/

-- Credit: @perturbedmuffin

namespace OMA.R_mse_1402023_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

theorem prod_divisors_sq (n : ℕ) :
    (∏ d ∈ n.divisors, d ^ 2) = n ^ σ 0 n := by
  rw [ArithmeticFunction.sigma_zero_apply]
  calc
    (∏ d ∈ n.divisors, d ^ 2) =
        (∏ d ∈ n.divisors, d) * (∏ d ∈ n.divisors, n / d) := by
      rw [Nat.prod_div_divisors n (fun d => d), ← Finset.prod_mul_distrib]
      simp only [pow_two]
    _ = n ^ n.divisors.card := by
      rw [← Finset.prod_mul_distrib]
      rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun d hd => Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1

private theorem sigma_two_pow (b : ℕ) : σ 1 (2 ^ b) = 2 ^ (b + 1) - 1 := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]
  have h := geom_sum_mul_add (1 : ℕ) (b + 1)
  simp only [Nat.reduceAdd, mul_one] at h
  omega

private theorem strict_product {x y : ℕ} (hx : 1 < x) (hy : 1 < y) :
    2 * (x * y) - 1 < (2 * y - 1) * (2 * x - 1) := by
  have hx' : 1 ≤ 2 * x := by omega
  have hy' : 1 ≤ 2 * y := by omega
  have hxy' : 1 ≤ 2 * (x * y) := Nat.succ_le_iff.mpr (by positivity)
  zify [hx', hy', hxy']
  have hp : (0 : ℤ) < ((x : ℤ) - 1) * ((y : ℤ) - 1) :=
    mul_pos (by omega) (by omega)
  nlinarith

theorem odd_of_perfect_identity {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (h : σ 1 ((2 * n) ^ k) = (2 ^ (k + 1) - 1) * σ 1 (n ^ k)) : Odd n := by
  obtain ⟨a, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  by_cases ha : a = 0
  · simpa [ha] using hm
  have hcop : (2 : ℕ).Coprime m := by
    rw [Nat.prime_two.coprime_iff_not_dvd, ← even_iff_two_dvd, Nat.not_even_iff_odd]
    exact hm
  have hmpos : 0 < m := by
    by_contra! h
    have : m = 0 := by omega
    simp [this] at hm
  have hs : 0 < σ 1 (m ^ k) := ArithmeticFunction.sigma_pos _ _ (pow_ne_zero _ hmpos.ne')
  have htwon : 2 * (2 ^ a * m) = 2 ^ (a + 1) * m := by rw [pow_succ]; ring
  have hleft : σ 1 ((2 * (2 ^ a * m)) ^ k) =
      (2 ^ ((a + 1) * k + 1) - 1) * σ 1 (m ^ k) := by
    rw [htwon, mul_pow, ← pow_mul,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        ((hcop.pow_left ((a + 1) * k)).pow_right k), sigma_two_pow]
  have hright : σ 1 ((2 ^ a * m) ^ k) =
      (2 ^ (a * k + 1) - 1) * σ 1 (m ^ k) := by
    rw [mul_pow, ← pow_mul,
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        ((hcop.pow_left (a * k)).pow_right k), sigma_two_pow]
  rw [hleft, hright, ← mul_assoc] at h
  have hh := (Nat.mul_right_cancel hs h)
  have hX : 1 < (2 : ℕ) ^ (a * k) := one_lt_pow₀ (by decide) (Nat.mul_ne_zero ha hk.ne')
  have hY : 1 < (2 : ℕ) ^ k := one_lt_pow₀ (by decide) hk.ne'
  have hgap := strict_product hX hY
  rw [← pow_add, ← Nat.add_one_mul, ← pow_succ', ← pow_succ', ← pow_succ'] at hgap
  exact (hgap.ne hh).elim


private theorem sigma_mul_ge (n m : ℕ) (hn : n ≠ 0) (hm : m ≠ 0) :
    m * σ 1 n ≤ σ 1 (n * m) := by
  let e : ℕ ↪ ℕ := ⟨(m * ·), fun _ _ h => Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm) h⟩
  have hsubset : n.divisors.map e ⊆ (n * m).divisors := by
    intro a ha
    obtain ⟨d, hd, rfl⟩ := Finset.mem_map.mp ha
    refine Nat.mem_divisors.mpr ⟨?_, mul_ne_zero hn hm⟩
    rw [mul_comm n m]
    exact Nat.mul_dvd_mul_left m (Nat.dvd_of_mem_divisors hd)
  calc
    m * σ 1 n = ∑ d ∈ n.divisors.map e, d := by
      simp only [sigma_one_apply, Finset.mul_sum, Finset.sum_map] <;> rfl
    _ ≤ σ 1 (n * m) := by
      rw [sigma_one_apply]
      exact Finset.sum_le_sum_of_subset hsubset

private theorem mersenne_lt_pow_of_three_le (a k : ℕ) (ha : 2 < a) (hk : 2 ≤ k) :
    (2 ^ (k + 1) - 1 : ℕ) < a ^ k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h8 : (8 : ℕ) ≤ a ^ 2 := by nlinarith
  have hpow : 2 ^ j ≤ a ^ j := Nat.pow_le_pow_left (by omega) _
  have h : (2 : ℕ) ^ (2 + j + 1) ≤ a ^ (2 + j) := by
    calc
      (2 : ℕ) ^ (2 + j + 1) = 8 * 2 ^ j := by rw [show 2 + j + 1 = 3 + j by omega, pow_add]; rfl
      _ ≤ a ^ 2 * a ^ j := Nat.mul_le_mul h8 hpow
      _ = a ^ (2 + j) := (pow_add a 2 j).symm
  exact (Nat.sub_lt (by positivity) (by decide)).trans_le h

/-- Divisibility of the divisor sum collapses the identity to the perfect case. -/
private theorem perfect_of_dvd_sigma {n : ℕ} (hn : 0 < n)
    (heq : σ 1 ((σ 1 n) ^ σ 0 n) = (2 ^ (σ 0 n + 1) - 1) * σ 1 (n ^ σ 0 n))
    (hdvd : n ∣ σ 1 n) : Odd n ∧ n.Perfect := by
  have hn' : 1 < n := by
    by_contra! h
    have hn1 : n = 1 := by omega
    subst n
    norm_num at heq
  let k := σ 0 n
  have hkpos : 0 < k := sigma_pos _ _ hn.ne'
  have hk : 2 ≤ k := by
    have hk1 : k ≠ 1 := fun h => hn'.ne' ((sigma_eq_one_iff 0 n).mp h)
    omega
  have hproper : 0 < ∑ d ∈ n.properDivisors, d := by
    exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
      (Nat.one_mem_properDivisors_iff_one_lt.mpr hn')
  have hsum : n < σ 1 n := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  obtain ⟨m, hm⟩ := hdvd
  have hm2 : 2 ≤ m := by
    by_contra! hl
    interval_cases m <;> simp_all
  have hmpos : 0 < m := by omega
  have hbound := sigma_mul_ge (n ^ k) (m ^ k) (pow_ne_zero _ hn.ne') (pow_ne_zero _ hmpos.ne')
  rw [← mul_pow, ← hm] at hbound
  change (σ 1 ((σ 1 n) ^ k)) = (2 ^ (k + 1) - 1) * σ 1 (n ^ k) at heq
  rw [heq] at hbound
  have hpow : m ^ k ≤ 2 ^ (k + 1) - 1 :=
    Nat.le_of_mul_le_mul_right hbound (sigma_pos _ _ (pow_ne_zero _ hn.ne'))
  have hm_eq : m = 2 := by
    by_contra! h
    have hm3 : 2 < m := by omega
    exact (mersenne_lt_pow_of_three_le m k hm3 hk).not_ge hpow
  have hperfect : σ 1 n = 2 * n := by simpa [hm_eq, mul_comm] using hm
  rw [hperfect] at heq
  exact ⟨odd_of_perfect_identity hn hkpos heq,
    (Nat.perfect_iff_sum_divisors_eq_two_mul hn).2 (by simpa [sigma_one_apply] using hperfect)⟩

/-- Every prime dividing n also divides its divisor sum under the normalized identity. -/
def H1 : Prop :=
  ∀ n p : ℕ, 0 < n → p.Prime → p ∣ n →
    σ 1 ((σ 1 n) ^ σ 0 n) = (2 ^ (σ 0 n + 1) - 1) * σ 1 (n ^ σ 0 n) →
    p ∣ σ 1 n

/-- For a common prime divisor the multiplicity cannot drop under the divisor sum. -/
def H2 : Prop :=
  ∀ n p : ℕ, 0 < n → p.Prime → p ∣ n → p ∣ σ 1 n →
    σ 1 ((σ 1 n) ^ σ 0 n) = (2 ^ (σ 0 n + 1) - 1) * σ 1 (n ^ σ 0 n) →
    n.factorization p ≤ (σ 1 n).factorization p

theorem main : H1 → H2 → type_of% @OMA.S_mse_1402023.main := by
  intro support multiplicity n hn hid
  have hpos : 0 < n := by omega
  have hsig : 0 < σ 1 n := sigma_pos _ _ hpos.ne'
  rw [prod_divisors_sq] at hid
  apply perfect_of_dvd_sigma hpos hid
  refine (Nat.factorization_le_iff_dvd hpos.ne' hsig.ne').1 ?_
  intro p
  by_cases hp : p.Prime
  · by_cases hd : p ∣ n
    · exact multiplicity n p hpos hp hd (support n p hpos hp hd hid) hid
    · rw [Nat.factorization_eq_zero_of_not_dvd hd]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

end OMA.R_mse_1402023_R1
