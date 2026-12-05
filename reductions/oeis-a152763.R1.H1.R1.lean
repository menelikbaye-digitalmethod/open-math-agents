import OMAReductions.R_oeis_a152763_R1

/-!
For a prime factor of `2^(k+1)-3`, Kummer's theorem replaces valuation of the
normalized Catalan number by a carry when doubling `2^k-2`. If the multiplier
has exactly `k` divisors, `k` is even, since the multiplier is 5 mod 8 and
hence is not a square. If the multiplier is squarefree, `k` is a power of 2.

The two remaining cases ask for explicit modular carry witnesses without
requiring the Catalan number itself.
-/

open Finset

namespace OMA.R_oeis_a152763_R1_H1_R1

theorem catalan_factorization_eq_carries {p n : ℕ} (hp : p.Prime) (hpm : p ∣ 2 * n + 1) :
    (catalan n).factorization p =
      ((Ico 1 (Nat.log p (n + n) + 1)).filter (fun i => p ^ i ≤ 2 * (n % p ^ i))).card := by
  have : Fact p.Prime := ⟨hp⟩
  have hn : ¬ p ∣ n + 1 := by
    intro h
    have htwo := Nat.dvd_mul_left_of_dvd h 2
    have hone := Nat.dvd_sub htwo hpm
    rw [show 2 * (n + 1) - (2 * n + 1) = 1 by omega] at hone
    exact hp.not_dvd_one hone
  have hcat : catalan n ≠ 0 := by
    intro h
    have hz := succ_mul_catalan_eq_centralBinom n
    rw [h, Nat.mul_zero] at hz
    exact (Nat.centralBinom_pos n).ne' hz.symm
  have h := congrArg (padicValNat p) (succ_mul_catalan_eq_centralBinom n)
  rw [padicValNat.mul (by omega) hcat, padicValNat.eq_zero_of_not_dvd hn, zero_add] at h
  rw [Nat.factorization_def _ hp, h, Nat.centralBinom]
  simpa only [two_mul] using
    (padicValNat_choose' (p := p) (n := n) (k := n) (Nat.lt_succ_self (Nat.log p (n + n))))

theorem normalized_factorization_eq_carries {p n e : ℕ} (hp : p.Prime)
    (hpm : p ∣ 2 * n + 1) (hd : 2 ^ e ∣ catalan n) :
    (catalan n / 2 ^ e).factorization p =
      ((Ico 1 (Nat.log p (n + n) + 1)).filter (fun i => p ^ i ≤ 2 * (n % p ^ i))).card := by
  have : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by
    rintro rfl
    omega
  have hnot : ¬ p ∣ 2 := fun h => hp2 (Nat.le_antisymm (Nat.le_of_dvd (by decide) h) hp.two_le)
  have hc := ((hp.coprime_iff_not_dvd).2 hnot).pow_right e
  rw [← catalan_factorization_eq_carries hp hpm, Nat.factorization_def _ hp,
    Nat.factorization_def _ hp, padicValNat.div' hc hd]

theorem normalized_gcd_ne_one_of_carry {p n e i : ℕ} (hd : 2 ^ e ∣ catalan n)
    (hpm : p ∈ (2 * n + 1).primeFactors) (hi : 1 ≤ i) (hiLog : i ≤ Nat.log p (n + n))
    (hcarry : p ^ i ≤ 2 * (n % p ^ i)) : (2 * n + 1).gcd (catalan n / 2 ^ e) ≠ 1 := by
  have hp := Nat.prime_of_mem_primeFactors hpm
  have hdiv := Nat.dvd_of_mem_primeFactors hpm
  have hfactor : 0 < (catalan n / 2 ^ e).factorization p := by
    rw [normalized_factorization_eq_carries hp hdiv hd]
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hi, by omega⟩, hcarry⟩⟩
  intro h
  exact hp.not_dvd_one (h ▸ Nat.dvd_gcd hdiv (Nat.dvd_of_factorization_pos hfactor.ne'))


def H1 : Prop := ∀ k : ℕ, 3 ≤ k → (∃ j : ℕ, k = 2 ^ j) →
  let m := 2 ^ (k + 1) - 3
  let n := 2 ^ k - 2
  Squarefree m → m.divisors.card = k →
  ∃ p ∈ m.primeFactors, ∃ i : ℕ, 1 ≤ i ∧ i ≤ Nat.log p (n + n) ∧
    p ^ i ≤ 2 * (n % p ^ i)

def H2 : Prop := ∀ k : ℕ, 3 ≤ k → Even k →
  let m := 2 ^ (k + 1) - 3
  let n := 2 ^ k - 2
  ¬ Squarefree m → m.divisors.card = k →
  ∃ p ∈ m.primeFactors, ∃ i : ℕ, 1 ≤ i ∧ i ≤ Nat.log p (n + n) ∧
    p ^ i ≤ 2 * (n % p ^ i)

def H3 : Prop := ∀ k : ℕ, 3 ≤ k → Odd k → (2 ^ (k + 1) - 3).divisors.card ≠ k

theorem main : H1 → H2 → H3 → OMA.R_oeis_a152763_R1.H1 := by
  intro hSquarefree hRepeated hParity k hk
  let n : ℕ := 2 ^ k - 2
  let m : ℕ := 2 ^ (k + 1) - 3
  change m.divisors.card = k → m.gcd (catalan n / 2 ^ (k - 1)) ≠ 1
  intro heq
  have hEven : Even k := by
    by_contra h
    exact hParity k hk (Nat.not_even_iff_odd.mp h) heq
  have hpow : 2 ≤ (2 : ℕ) ^ k := le_trans (by decide : 2 ≤ 2 ^ 3)
    (Nat.pow_le_pow_right (by decide) hk)
  have hm : m = 2 * n + 1 := by
    dsimp [m, n]
    rw [pow_succ]
    omega
  have hdiv : 2 ^ (k - 1) ∣ catalan n := by
    obtain ⟨D, _, hD, _⟩ := OMA.R_oeis_a152763_R1.normalized k hk
    exact ⟨D, hD⟩
  have hWitness : ∃ p ∈ m.primeFactors, ∃ i : ℕ,
      1 ≤ i ∧ i ≤ Nat.log p (n + n) ∧ p ^ i ≤ 2 * (n % p ^ i) := by
    by_cases hsq : Squarefree m
    · have hcard : m.divisors.card = 2 ^ m.primeFactors.card := by
        rw [Nat.card_divisors (by omega : m ≠ 0), ← Finset.prod_const]
        apply Finset.prod_congr rfl
        intro p hp
        rw [Nat.factorization_eq_one_of_squarefree hsq (Nat.prime_of_mem_primeFactors hp)
          (Nat.dvd_of_mem_primeFactors hp)]
      exact hSquarefree k hk ⟨m.primeFactors.card, heq.symm.trans hcard⟩ hsq heq
    · exact hRepeated k hk hEven hsq heq
  rw [hm]
  obtain ⟨p, hp, i, hi, hiLog, hiCarry⟩ := hWitness
  exact normalized_gcd_ne_one_of_carry hdiv (hm ▸ hp) hi hiLog hiCarry

end OMA.R_oeis_a152763_R1_H1_R1


