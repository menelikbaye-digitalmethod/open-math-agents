import OMAReductions.R_Erdos1052_erdos_1052_R4

-- Reduction Erdos1052.erdos_1052.R4.H1.R1 of step Erdos1052.erdos_1052.R4.H1
-- Credit: @Dolcruz

/-!
# Prime-propagation decomposition for simple odd prime factors of unitary perfect numbers

This reduction attacks `Erdos1052.erdos_1052.R4.H1` (uniformly bounding the number of odd primes
dividing a unitary perfect number `n` to the first power) by decomposing the simple odd prime
factors `P₁(n) = {p ∈ n.primeFactors | p ≠ 2 ∧ v_p(n) = 1}` along the prime-propagation graph of
the unitary balance equation `∏_{q ∣ n} (1 + q^{v_q(n)}) = 2 n`:

1. **Unconditional parity (`2 ∣ n`)**: Every unitary perfect number is even (`1 ≤ n.factorization 2`).
   An odd unitary perfect number would satisfy `2 ∣ 1 + p^{v_p(n)}` for every prime `p ∣ n`,
   forcing a single odd prime power `n = p^a` with `1 + p^a = 2 p^a`, impossible.

2. **Unconditional prime-propagation covering and strict descent**: For every simple odd prime
   `p ∈ P₁(n)`, Euclid's lemma applied to `balance_eq` produces a prime `q ∈ n.primeFactors` with
   `p ∣ 1 + q^{v_q(n)}`, and `p ∤ 1 + p` forces `q ≠ p`. Whenever `q` is odd, `1 + q^{v_q(n)}` is
   even and coprime to `2`, so `2 p ∣ 1 + q^{v_q(n)}` and hence `2 p ≤ 1 + q^{v_q(n)}`. In
   particular, every simple-to-simple propagation edge `q → p` strictly decreases the prime
   (`2 p ≤ 1 + q`, hence `p < q`).

This partitions `P₁(n)` cleanly into three structurally distinct classes:
- `H1`: simple odd primes dividing the binary seed `1 + 2^{v_2(n)}`,
- `H2`: simple odd primes fed by a strictly larger simple odd prime (`2 p ≤ 1 + q` and `p ∣ 1 + q`),
- `H3`: simple odd primes fed by a repeated odd prime power (`2 ≤ v_q(n)`, `2 p ≤ 1 + q^{v_q(n)}`,
  and `p ∣ 1 + q^{v_q(n)}`).
-/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1

open OMA.R_Erdos1052_erdos_1052_R4 (balance_eq prod_ppow_eq)

/-- Uniform bound on simple odd primes dividing the binary seed `1 + 2 ^ v_2(n)`. -/
def H1 : Prop :=
  ∃ B₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ n.factorization 2 →
    (n.primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p ∣ 1 + 2 ^ n.factorization 2)).card ≤ B₁

/-- Uniform bound on simple odd primes fed by a strictly larger simple odd prime `q` of `n`. -/
def H2 : Prop :=
  ∃ B₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ n.factorization 2 →
    (n.primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧
        ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ p ∧ n.factorization q = 1 ∧
          2 * p ≤ 1 + q ∧ p ∣ 1 + q)).card ≤ B₂

/-- Uniform bound on simple odd primes fed by a repeated odd prime power `q ^ e ∥ n` (`e ≥ 2`). -/
def H3 : Prop :=
  ∃ B₃ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 1 ≤ n.factorization 2 →
    (n.primeFactors.filter
      (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧
        ∃ q ∈ n.primeFactors, q ≠ 2 ∧ 2 ≤ n.factorization q ∧
          2 * p ≤ 1 + q ^ n.factorization q ∧ p ∣ 1 + q ^ n.factorization q)).card ≤ B₃

lemma two_dvd_one_add_odd_pow {p a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    2 ∣ 1 + p ^ a := by
  obtain ⟨k, hk⟩ := (hp.odd_of_ne_two hp2).pow (n := a)
  exact ⟨k + 1, by omega⟩

lemma even_of_unitary_perfect {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    1 ≤ n.factorization 2 := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hbal := balance_eq hn
  have hn1 : n ≠ 1 := by
    intro h
    subst h
    simp at hbal
  by_contra hlt
  have hv0 : n.factorization 2 = 0 := by omega
  have h2ndvd : ¬ 2 ∣ n := by
    intro h2
    have hpos : 0 < n.factorization 2 :=
      Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn0 h2
    omega
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  by_cases hcard : 2 ≤ n.primeFactors.card
  · obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < n.primeFactors.card)
    have hpair_sub : ({p, q} : Finset ℕ) ⊆ n.primeFactors := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl <;> assumption
    have hpair_dvd :
        (∏ r ∈ ({p, q} : Finset ℕ), (1 + r ^ n.factorization r)) ∣
          ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) :=
      Finset.prod_dvd_prod_of_subset _ _ _ hpair_sub
    rw [Finset.prod_pair hpq, hbal] at hpair_dvd
    have hpPrime := Nat.prime_of_mem_primeFactors hp
    have hqPrime := Nat.prime_of_mem_primeFactors hq
    have hp2 : p ≠ 2 := fun h => h2ndvd (h ▸ Nat.dvd_of_mem_primeFactors hp)
    have hq2 : q ≠ 2 := fun h => h2ndvd (h ▸ Nat.dvd_of_mem_primeFactors hq)
    have h4 : 2 * 2 ∣ (1 + p ^ n.factorization p) * (1 + q ^ n.factorization q) :=
      mul_dvd_mul (two_dvd_one_add_odd_pow hpPrime hp2) (two_dvd_one_add_odd_pow hqPrime hq2)
    have h4n : 2 * 2 ∣ 2 * n := h4.trans hpair_dvd
    have h2n : 2 ∣ n := (mul_dvd_mul_iff_left (by decide : 2 ≠ 0)).mp h4n
    exact h2ndvd h2n
  · have hc1 : n.primeFactors.card = 1 := by
      have := Finset.card_pos.mpr hne
      omega
    obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hc1
    have hprod := prod_ppow_eq hn0
    rw [hp_eq, Finset.prod_singleton] at hprod hbal
    omega

lemma two_mul_le_of_odd_prime_dvd_one_add_odd {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hm : Odd m) (hdvd : p ∣ 1 + m) : 2 * p ≤ 1 + m := by
  have h2 : 2 ∣ 1 + m := by
    obtain ⟨k, rfl⟩ := hm
    exact ⟨k + 1, by ring⟩
  have hcop : Nat.Coprime 2 p :=
    Nat.prime_two.coprime_iff_not_dvd.mpr fun h =>
      hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h).symm
  have h2p : 2 * p ∣ 1 + m := hcop.mul_dvd_of_dvd_of_dvd h2 hdvd
  exact Nat.le_of_dvd (by omega) h2p

lemma prime_propagation {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) (hp1 : n.factorization p = 1) :
    (p ∣ 1 + 2 ^ n.factorization 2) ∨
    (∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ p ∧ n.factorization q = 1 ∧
      2 * p ≤ 1 + q ∧ p ∣ 1 + q) ∨
    (∃ q ∈ n.primeFactors, q ≠ 2 ∧ 2 ≤ n.factorization q ∧
      2 * p ≤ 1 + q ^ n.factorization q ∧ p ∣ 1 + q ^ n.factorization q) := by
  have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) := by
    rw [balance_eq hn]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hp) 2
  obtain ⟨q, hq, hpdvd⟩ := (hpPrime.prime.dvd_finsetProd_iff _).mp hp_dvd
  have hqp : q ≠ p := by
    intro hqp
    rw [hqp, hp1, pow_one] at hpdvd
    have h1 : p ∣ 1 := (Nat.dvd_add_left (dvd_refl p)).mp hpdvd
    exact hpPrime.not_dvd_one h1
  by_cases hq2 : q = 2
  · subst hq2
    exact Or.inl hpdvd
  · have hqPrime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_odd : Odd q := hqPrime.odd_of_ne_two hq2
    have hqpow_odd : Odd (q ^ n.factorization q) := hq_odd.pow
    have hle : 2 * p ≤ 1 + q ^ n.factorization q :=
      two_mul_le_of_odd_prime_dvd_one_add_odd hpPrime hp2 hqpow_odd hpdvd
    have hqpos : 0 < n.factorization q :=
      Nat.Prime.factorization_pos_of_dvd hqPrime hn.2.ne' (Nat.dvd_of_mem_primeFactors hq)
    by_cases hq1 : n.factorization q = 1
    · right; left
      refine ⟨q, hq, hq2, hqp, hq1, ?_, ?_⟩
      · simpa [hq1] using hle
      · simpa [hq1] using hpdvd
    · right; right
      exact ⟨q, hq, hq2, by omega, hle, hpdvd⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4.H1 := by
  intro h1 h2 h3
  obtain ⟨B₁, hB₁⟩ := h1
  obtain ⟨B₂, hB₂⟩ := h2
  obtain ⟨B₃, hB₃⟩ := h3
  refine ⟨B₁ + B₂ + B₃, fun n hn => ?_⟩
  have hv2 : 1 ≤ n.factorization 2 := even_of_unitary_perfect hn
  let S₁ := n.primeFactors.filter
    (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p ∣ 1 + 2 ^ n.factorization 2)
  let S₂ := n.primeFactors.filter
    (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ p ∧ n.factorization q = 1 ∧
        2 * p ≤ 1 + q ∧ p ∣ 1 + q)
  let S₃ := n.primeFactors.filter
    (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ 2 ≤ n.factorization q ∧
        2 * p ≤ 1 + q ^ n.factorization q ∧ p ∣ 1 + q ^ n.factorization q)
  have hsub : n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) ⊆ S₁ ∪ S₂ ∪ S₃ := by
    intro p hp
    obtain ⟨hpm, hp2, hp1⟩ := Finset.mem_filter.mp hp
    rcases prime_propagation hn hpm hp2 hp1 with hc1 | hc2 | hc3
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpm, hp2, hp1, hc1⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpm, hp2, hp1, hc2⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpm, hp2, hp1, hc3⟩)
  have hle : (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card ≤
      S₁.card + S₂.card + S₃.card :=
    (Finset.card_le_card hsub).trans
      ((Finset.card_union_le (S₁ ∪ S₂) S₃).trans (Nat.add_le_add_right (Finset.card_union_le S₁ S₂) _))
  have hb1 : S₁.card ≤ B₁ := hB₁ n hn hv2
  have hb2 : S₂.card ≤ B₂ := hB₂ n hn hv2
  have hb3 : S₃.card ≤ B₃ := hB₃ n hn hv2
  omega

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1
