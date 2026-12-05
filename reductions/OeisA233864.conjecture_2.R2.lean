import FormalConjectures.OEIS.«233864»

-- Credit: @perturbedmuffin

/-!
Use the input families 2^e and 2^e*p², with p an odd prime. The first
produces offsets 2^(e+1)-1. If these do not suffice, the second family
gives quadratic values in p that can be sifted. When 3 divides n, discard
odd e in the mixed family: the offset would be divisible by 3. A
cube-root sieve leaves only primes and semiprimes, so a semiprime bound
strictly below the rough count suffices.
-/

namespace OMA.R_OeisA233864_conjecture_2_R2

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

private def offset (e : ℕ) : ℕ := 2 ^ (e + 1) - 1

private def pureWitness (n : ℕ) : Prop :=
  ∃ e : ℕ, 2 ^ e < 2 * n ∧ (2 * n + offset e).Prime

private def input (ep : ℕ × ℕ) : ℕ := 2 ^ ep.1 * ep.2 ^ 2

private def value (n : ℕ) (ep : ℕ × ℕ) : ℕ :=
  2 * n + offset ep.1 * (ep.2 ^ 2 + ep.2 + 1)

private def roughPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range ((2 * n).log2 + 1)).product (Finset.Icc 3 (2 * n).sqrt)).filter
    fun ep => ep.2.Prime ∧ input ep < 2 * n ∧
      (3 ∣ n → ep.1 % 2 = 0) ∧ value n ep < (value n ep).minFac ^ 3

private def semiprimePairs (n : ℕ) : Finset (ℕ × ℕ) :=
  (roughPairs n).filter fun ep => (value n ep / (value n ep).minFac).Prime

private theorem sigma_two_pow (e : ℕ) : σ 1 (2 ^ e) = offset e := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  induction e with
  | zero => decide
  | succ e ih =>
    rw [Finset.sum_range_succ, ih]
    unfold offset
    rw [pow_succ (2 : ℕ) (e + 1)]
    have hpow : 0 < (2 : ℕ) ^ (e + 1) := by positivity
    omega

private theorem sigma_input (ep : ℕ × ℕ) (hp : ep.2.Prime)
    (hodd : 3 ≤ ep.2) : σ 1 (input ep) = offset ep.1 * (ep.2 ^ 2 + ep.2 + 1) := by
  have hc : Nat.Coprime (2 ^ ep.1) (ep.2 ^ 2) :=
    ((Nat.coprime_primes Nat.prime_two hp).mpr (by omega)).pow _ _
  rw [input, isMultiplicative_sigma.map_mul_of_coprime hc, sigma_two_pow,
    sigma_one_apply_prime_pow hp]
  congr 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceAdd, pow_zero, pow_one]
  omega

-- The least-factor argument is also used in OeisA238568.conjecture_1.R2.
private theorem cofactor_prime_of_rough_composite {m : ℕ} (hm : 1 < m)
    (hrough : m < m.minFac ^ 3) (hnp : ¬m.Prime) : (m / m.minFac).Prime := by
  let r := m.minFac
  let v := m / r
  have hr : r.Prime := Nat.minFac_prime (by omega)
  have hprod : r * v = m := Nat.mul_div_cancel' (Nat.minFac_dvd m)
  have hv : 1 < v := by
    by_contra hv
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (le_of_not_gt hv) with hzero | hone
    · rw [hzero, mul_zero] at hprod
      omega
    · rw [hone, mul_one] at hprod
      exact hnp (hprod ▸ hr)
  change v.Prime
  by_contra hnv
  have hvd : v.minFac ∣ m :=
    (Nat.minFac_dvd v).trans (hprod ▸ dvd_mul_left v r)
  have hsmall : r ≤ v.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime hv.ne').two_le hvd
  have hsq : r ^ 2 ≤ v := (Nat.pow_le_pow_left hsmall 2).trans
    (Nat.minFac_sq_le_self (by omega) hnv)
  have hcube : r ^ 3 ≤ m := by
    calc
      r ^ 3 = r * r ^ 2 := by ring
      _ ≤ r * v := Nat.mul_le_mul_left r hsq
      _ = m := hprod
  exact (not_le_of_gt hrough) hcube

/-- When the single power-of-two offsets fall short, the mixed quadratic
family retains a square-root scale supply with logarithmic slack after
sieving out factors up to the cube root. -/
def H1 : Prop := ∃ C : ℕ, ∀ n : ℕ, 0 < n → ¬pureWitness n →
  n.sqrt ≤ C * ((2 * n).log2 + 1) ^ 3 * (roughPairs n).card

/-- In this surviving family, semiprimes use at most a fixed fraction
strictly below one of the exponent and prime pairs. -/
def H2 : Prop := ∃ D : ℕ, ∀ n : ℕ, 0 < n → ¬pureWitness n →
  (D + 1) * (semiprimePairs n).card ≤ D * (roughPairs n).card

theorem main : H1 → H2 → type_of% @OeisA233864.conjecture_2 := by
  intro hrough hcontam n hn
  by_cases hpure : pureWitness n
  · obtain ⟨e, he, hp⟩ := hpure
    exact ⟨2 ^ e, by positivity, he, by simpa only [sigma_two_pow] using hp⟩
  obtain ⟨C, hC⟩ := hrough
  obtain ⟨D, hD⟩ := hcontam
  have hsqrt : 0 < n.sqrt := Nat.sqrt_pos.mpr hn
  have hpos : 0 < (roughPairs n).card := by
    by_contra! hzero
    have hz : (roughPairs n).card = 0 := by omega
    simpa only [hz, Nat.mul_zero, Nat.not_le_of_gt hsqrt] using hC n hn hpure
  have hbound := hD n hn hpure
  have hchoose : ∃ ep ∈ roughPairs n, ¬(value n ep / (value n ep).minFac).Prime := by
    by_contra! hall
    have heq : semiprimePairs n = roughPairs n := Finset.filter_true_of_mem hall
    rw [heq, Nat.add_mul, Nat.one_mul] at hbound
    omega
  obtain ⟨ep, hep, hcofactor⟩ := hchoose
  obtain ⟨hbox, hp, hlt, _, hcut⟩ := Finset.mem_filter.mp hep
  have hodd := (Finset.mem_Icc.mp (Finset.mem_product.mp hbox).2).1
  have hval : 1 < value n ep := by
    unfold value
    have ho : 0 < offset ep.1 := by
      unfold offset
      rw [pow_succ]
      have he : 0 < (2 : ℕ) ^ ep.1 := by positivity
      omega
    have hsum : 0 < ep.2 ^ 2 + ep.2 + 1 := by positivity
    have hterm := Nat.mul_pos ho hsum
    omega
  have hprime : (value n ep).Prime := by
    by_contra hnp
    exact hcofactor (cofactor_prime_of_rough_composite hval hcut hnp)
  refine ⟨input ep, ?_, hlt, ?_⟩
  · unfold input
    have hpp := hp.pos
    positivity
  · rw [sigma_input ep hp hodd]
    exact hprime

end OMA.R_OeisA233864_conjecture_2_R2
