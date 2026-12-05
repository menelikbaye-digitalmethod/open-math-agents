import OMAReductions.R_oeis_a076481_R1

namespace OMA.R_oeis_a076481_R1_H2_R1

/-- For a squarefree cofactor, every prime factor is 1 modulo 3 and
    the number of prime factors is even, so it is at least four. -/
def H1 : Prop := ∀ a m : ℕ, 0 < a → 4 ≤ m.primeFactors.card →
    m.primeFactors.card % 2 = 0 →
    let x := 3 ^ (a + 1)
    (x - 1) ∣ m - 1 →
    (∀ q ∈ m.primeFactors, x < q ∧ q % 3 = 1 ∧ m.factorization q = 1) →
    ((3 ^ a * m - 1) / 2).Prime →
    (x - 1) * (∏ q ∈ m.primeFactors, (q + 1)) + 1 ≠ x * m

/-- For a cofactor with a repeated prime factor, avoid exponents whose
    geometric sums are divisible by 3. -/
def H2 : Prop := ∀ a m : ℕ, 0 < a → 3 ≤ m.primeFactors.card →
    let x := 3 ^ (a + 1)
    m % 3 = 1 → (x - 1) ∣ m - 1 →
    (∀ q ∈ m.primeFactors, x < q) →
    (∃ q ∈ m.primeFactors, 1 < m.factorization q) →
    (∀ q ∈ m.primeFactors,
      (q % 3 = 1 → m.factorization q % 3 ≠ 2) ∧
      (q % 3 = 2 → Even (m.factorization q))) →
    ((3 ^ a * m - 1) / 2).Prime →
    (x - 1) * (∏ q ∈ m.primeFactors, ∑ i ∈ Finset.range (m.factorization q + 1), q ^ i)
      + 1 ≠ x * m

private theorem even_sum_dvd_three (q : ℕ) (hq : q % 3 = 2) (k : ℕ) :
    3 ∣ ∑ i ∈ Finset.range (2 * k), q ^ i := by
  have hd : 3 ∣ q + 1 := by omega
  induction k with
  | zero => simp
  | succ k ih =>
    have hp : 3 ∣ q ^ (2 * k) + q ^ (2 * k + 1) := by
      rw [show q ^ (2 * k) + q ^ (2 * k + 1) = q ^ (2 * k) * (q + 1) by
        rw [pow_succ q (2 * k)]
        ring]
      exact dvd_mul_of_dvd_right hd _
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
    exact dvd_add ih hp

private theorem sum_mod_three (q : ℕ) (hq : q % 3 = 1) (n : ℕ) :
    (∑ i ∈ Finset.range n, q ^ i) % 3 = n % 3 := by
  have hpow (i : ℕ) : q ^ i % 3 = 1 := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, Nat.mul_mod, ih, hq]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, hpow]
    omega

private theorem prod_mod_three (s : Finset ℕ) (h : ∀ q ∈ s, q % 3 = 1) :
    (∏ q ∈ s, (q + 1)) % 3 = if s.card % 2 = 0 then 1 else 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert q s hq ih =>
    have hqmod : (q + 1) % 3 = 2 := by
      have := h q (Finset.mem_insert_self q s)
      omega
    have hs := ih (fun r hr => h r (Finset.mem_insert_of_mem hr))
    rw [Finset.prod_insert hq, Finset.card_insert_of_notMem hq, Nat.mul_mod, hqmod, hs]
    split_ifs <;> omega

theorem main : H1 → H2 → OMA.R_oeis_a076481_R1.H2 := by
  intro hSquarefree hRepeated a m ha hcard
  let x : ℕ := 3 ^ (a + 1)
  let S : ℕ := ∏ q ∈ m.primeFactors, ∑ i ∈ Finset.range (m.factorization q + 1), q ^ i
  change m % 3 = 1 → (x - 1) ∣ m - 1 → (∀ q ∈ m.primeFactors, x < q) →
    ((3 ^ a * m - 1) / 2).Prime → (x - 1) * S + 1 ≠ x * m
  intro hm3 hdiv hgt hp heq
  have hxd : 3 ∣ x := ⟨3 ^ a, by simp [x, pow_succ, Nat.mul_comm]⟩
  have hxpos : 0 < x := pow_pos (by decide) _
  have hxge : 3 ≤ x := Nat.le_of_dvd hxpos hxd
  have hx0 : x % 3 = 0 := Nat.mod_eq_zero_of_dvd hxd
  have hx2 : (x - 1) % 3 = 2 := by omega
  have hS : S % 3 = 1 := by
    have he := congrArg (fun n : ℕ => n % 3) heq
    rw [Nat.add_mod ((x - 1) * S) 1 3, Nat.mul_mod (x - 1) S 3,
      Nat.mul_mod x m 3, hx0, hx2] at he
    omega
  have hlocal (q : ℕ) (hq : q ∈ m.primeFactors) :
      ¬ 3 ∣ ∑ i ∈ Finset.range (m.factorization q + 1), q ^ i := by
    intro hd
    have hz : 3 ∣ S := dvd_trans hd (Finset.dvd_prod_of_mem _ hq)
    have := Nat.mod_eq_zero_of_dvd hz
    omega
  have hres (q : ℕ) (hq : q ∈ m.primeFactors) :
      (q % 3 = 1 → m.factorization q % 3 ≠ 2) ∧
      (q % 3 = 2 → Even (m.factorization q)) := by
    constructor
    · intro hr he
      apply hlocal q hq
      apply Nat.dvd_of_mod_eq_zero
      rw [sum_mod_three q hr]
      omega
    · intro hr
      rcases Nat.even_or_odd (m.factorization q) with he | ho
      · exact he
      · obtain ⟨k, hk⟩ := ho
        exfalso
        apply hlocal q hq
        rw [hk, show 2 * k + 1 + 1 = 2 * (k + 1) by omega]
        exact even_sum_dvd_three q hr (k + 1)
  by_cases hr : ∃ q ∈ m.primeFactors, 1 < m.factorization q
  · exact hRepeated a m ha hcard hm3 hdiv hgt hr hres hp heq
  have hsq (q : ℕ) (hq : q ∈ m.primeFactors) : m.factorization q = 1 := by
    have hqPrime := Nat.prime_of_mem_primeFactors hq
    have hpos := hqPrime.factorization_pos_of_dvd (by omega : m ≠ 0)
      (Nat.dvd_of_mem_primeFactors hq)
    have hle : ¬ 1 < m.factorization q := fun hl => hr ⟨q, hq, hl⟩
    omega
  have hone (q : ℕ) (hq : q ∈ m.primeFactors) : q % 3 = 1 := by
    have hqPrime := Nat.prime_of_mem_primeFactors hq
    have hgtq := hgt q hq
    have hzero : q % 3 ≠ 0 := by
      intro hq0
      have hq3 := (Nat.dvd_prime_two_le hqPrime (by decide : 2 ≤ 3)).mp
        (Nat.dvd_of_mod_eq_zero hq0)
      omega
    have htwo : q % 3 ≠ 2 := by
      intro hq2
      have hev := (hres q hq).2 hq2
      rw [hsq q hq] at hev
      exact (by decide : ¬ Even (1 : ℕ)) hev
    omega
  have hrewrite : S = ∏ q ∈ m.primeFactors, (q + 1) := by
    apply Finset.prod_congr rfl
    intro q hq
    rw [hsq q hq]
    simp [Finset.sum_range_succ, add_comm]
  have hparity : m.primeFactors.card % 2 = 0 := by
    have hprod := prod_mod_three m.primeFactors hone
    rw [← hrewrite, hS] at hprod
    split_ifs at hprod with hp
    · exact hp
    · omega
  apply hSquarefree a m ha (by omega) hparity hdiv (fun q hq =>
    ⟨hgt q hq, hone q hq, hsq q hq⟩) hp
  rwa [← hrewrite]

end OMA.R_oeis_a076481_R1_H2_R1
