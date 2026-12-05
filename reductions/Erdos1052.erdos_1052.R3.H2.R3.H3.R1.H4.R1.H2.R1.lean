import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1_H4_R1

/-!
# Algebraic cofactor extraction and Fermat-divisor elimination for odd prime exponent multipliers

In `Erdos1052.erdos_1052.R3.H2.R3.H3.R1.H4.R1.H2`, we want to show that for every Fermat index `k`,
there is a finite set `S : Finset ℕ` containing every odd prime `q` for which `2^(2^k * q) + 1`
divides a unitary perfect number `n`.

We prove in `theorem main`:
1. Every odd prime `q` satisfies `3 ≤ q`.
2. Setting `x := 2^(2^k)`, since `q` is odd (`q ≥ 3`) and `2 ≤ x`, `x + 1 ∣ x^q + 1 = 2^(2^k * q) + 1`,
   and the quotient `Q := (2^(2^k * q) + 1) / (2^(2^k) + 1)` satisfies:
   - `(2^(2^k) + 1) * Q = 2^(2^k * q) + 1`,
   - `2^(2^k) + 1 ≤ Q`,
   - `Odd Q`,
   - `2^(2^k) + 1 ∣ n` and `Q ∣ n`.
3. Any odd prime `q` that divides the fixed base Fermat number `2^(2^k) + 1` already lies in the
   fixed finite set `(2^(2^k) + 1).primeFactors`, so we eliminate `q ∣ 2^(2^k) + 1` in `theorem main`
   by adjoining `(2^(2^k) + 1).primeFactors` to `S`.
4. For the remaining odd primes `q` with `¬ (q ∣ 2^(2^k) + 1)` (which forces `q.Coprime (2^(2^k) + 1)`),
   we split the finiteness problem into `H1` (`k = 0`, where `3 ∣ n` and `3 * Q = 2^q + 1 ∣ n` with
   `q > 3`) and `H2` (`1 ≤ k`, where `2^(2^k) + 1 ∣ n` with `5 ≤ 2^(2^k) + 1` and `Q ∣ n`).
-/

-- Credit: @dotneet

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1_H4_R1_H2_R1

open Finset

/-- Finiteness of odd primes `q > 3` with `2^q + 1 = 3 * Q ∣ n` for a unitary perfect number `n`. -/
def H1 : Prop :=
  ∃ S : Finset ℕ, ∀ n q Q : ℕ, 0 < n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    q.Prime → Odd q → 3 < q → 3 ∣ n →
    3 * Q = 2 ^ q + 1 → 3 ≤ Q → Odd Q → Q ∣ n → q ∈ S

/-- For `1 ≤ k`, finiteness of odd primes `q` coprime to `2^(2^k) + 1` with `(2^(2^k) + 1) * Q = 2^(2^k * q) + 1 ∣ n`. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ S : Finset ℕ, ∀ n q Q : ℕ, 0 < n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    q.Prime → Odd q → 3 ≤ q → q.Coprime (2 ^ (2 ^ k) + 1) →
    2 ^ (2 ^ k) + 1 ∣ n →
    (2 ^ (2 ^ k) + 1) * Q = 2 ^ (2 ^ k * q) + 1 →
    2 ^ (2 ^ k) + 1 ≤ Q → Odd Q → Q ∣ n → q ∈ S

theorem odd_prime_ge_three {q : ℕ} (hq : q.Prime) (hodd : Odd q) : 3 ≤ q := by
  have h2 := hq.two_le
  have hne2 : q ≠ 2 := by
    rintro rfl
    exact Nat.not_even_iff_odd.mpr hodd even_two
  omega

theorem extract_odd_cofactor {k q n : ℕ} (hq3 : 3 ≤ q) (hodd : Odd q)
    (hdvd : 2 ^ (2 ^ k * q) + 1 ∣ n) :
    ∃ Q : ℕ, (2 ^ (2 ^ k) + 1) * Q = 2 ^ (2 ^ k * q) + 1 ∧
      2 ^ (2 ^ k) + 1 ≤ Q ∧ Odd Q ∧ 2 ^ (2 ^ k) + 1 ∣ n ∧ Q ∣ n := by
  let x := 2 ^ (2 ^ k)
  have hx2 : 2 ≤ x := by
    dsimp [x]
    have hk_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hk_pos)
  have hdiv_x : x + 1 ∣ x ^ q + 1 := by
    simpa using hodd.nat_add_dvd_pow_add_pow x 1
  rw [show x ^ q = 2 ^ (2 ^ k * q) by dsimp [x]; rw [← pow_mul]] at hdiv_x
  obtain ⟨Q, hQ_eq⟩ := hdiv_x
  have hQ_ge : x + 1 ≤ Q := by
    have hmono : x ^ 3 ≤ x ^ q := Nat.pow_le_pow_right (by omega) hq3
    have hsq : (x + 1) * (x + 1) ≤ x ^ 3 + 1 := by
      nlinarith [Nat.mul_le_mul_right (x * x) hx2, Nat.mul_le_mul_right x hx2]
    have hmul : (x + 1) * (x + 1) ≤ (x + 1) * Q := by
      have : x ^ 3 + 1 ≤ 2 ^ (2 ^ k * q) + 1 := by
        rw [show 2 ^ (2 ^ k * q) = x ^ q by dsimp [x]; rw [← pow_mul]]
        omega
      omega
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hodd_prod : Odd ((x + 1) * Q) := by
    rw [← hQ_eq]
    have h2 : 2 ∣ 2 ^ (2 ^ k * q) := dvd_pow_self 2 (by positivity)
    obtain ⟨m, hm⟩ := h2
    exact ⟨m, by omega⟩
  have hodd_Q : Odd Q := (Nat.odd_mul.mp hodd_prod).2
  have hdvd_base : x + 1 ∣ n := (dvd_mul_right (x + 1) Q).trans (hQ_eq.symm ▸ hdvd)
  have hdvd_Q : Q ∣ n := (dvd_mul_left Q (x + 1)).trans (hQ_eq.symm ▸ hdvd)
  exact ⟨Q, hQ_eq.symm, hQ_ge, hodd_Q, hdvd_base, hdvd_Q⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1_H4_R1.H2 := by
  intro h1 h2 k
  by_cases hk0 : k = 0
  · subst hk0
    obtain ⟨S0, hS0⟩ := h1
    refine ⟨insert 3 S0, fun n q hn hprod hq hodd hdvd => ?_⟩
    have hq3 : 3 ≤ q := odd_prime_ge_three hq hodd
    by_cases hq_eq3 : q = 3
    · subst hq_eq3
      exact Finset.mem_insert_self 3 S0
    · have hq_gt3 : 3 < q := by omega
      obtain ⟨Q, hQ_eq, hQ_ge, hodd_Q, hdvd_base, hdvd_Q⟩ := extract_odd_cofactor hq3 hodd hdvd
      simp only [pow_zero, pow_one, one_mul] at hQ_eq hQ_ge hdvd_base
      exact Finset.mem_insert_of_mem
        (hS0 n q Q hn hprod hq hodd hq_gt3 hdvd_base hQ_eq hQ_ge hodd_Q hdvd_Q)
  · have hk1 : 1 ≤ k := by omega
    obtain ⟨Sk, hSk⟩ := h2 k hk1
    refine ⟨(2 ^ (2 ^ k) + 1).primeFactors ∪ Sk, fun n q hn hprod hq hodd hdvd => ?_⟩
    by_cases hqd : q ∣ 2 ^ (2 ^ k) + 1
    · apply Finset.mem_union_left
      exact Nat.mem_primeFactors.mpr ⟨hq, hqd, by positivity⟩
    · apply Finset.mem_union_right
      have hq3 : 3 ≤ q := odd_prime_ge_three hq hodd
      have hcop : q.Coprime (2 ^ (2 ^ k) + 1) := hq.coprime_iff_not_dvd.mpr hqd
      obtain ⟨Q, hQ_eq, hQ_ge, hodd_Q, hdvd_base, hdvd_Q⟩ := extract_odd_cofactor hq3 hodd hdvd
      exact hSk n q Q hn hprod hq hodd hq3 hcop hdvd_base hQ_eq hQ_ge hodd_Q hdvd_Q

end OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1_H4_R1_H2_R1
