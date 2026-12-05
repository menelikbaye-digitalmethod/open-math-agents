import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1_H4_R1

/-!
# Tower of intermediate divisibilities and layer cofactors for prime-power Fermat multipliers

In `Erdos1052.erdos_1052.R3.H2.R3.H3.R1.H4.R1.H3`, we want to show that for every Fermat index `k`
and every odd prime `q`, there is a height `j` such that `2^(2^k * q^(j + 1)) + 1` never divides a
unitary perfect number `n`.

We prove in `theorem main`:
1. Every odd prime `q` satisfies `q = 3` or `5 ≤ q`.
2. Whenever `2^(2^k * q^(j + 1)) + 1 ∣ n`, every intermediate level `i ≤ j + 1` satisfies
   `2^(2^k * q^i) + 1 ∣ n` (via `divisor_at_odd_index` from the parent module, since `q^(j + 1)`
   is odd and `q^i ∣ q^(j + 1)`).
3. Furthermore, at every step `i < j + 1`, the cyclotomic layer quotient
   `Q_i = (2^(2^k * q^(i + 1)) + 1) / (2^(2^k * q^i) + 1)`
   satisfies `(2^(2^k * q^i) + 1) * Q_i = 2^(2^k * q^(i + 1)) + 1`,
   `2^(2^k * q^i) + 1 ≤ Q_i`, `Odd Q_i`, and `Q_i ∣ n`.
4. We split into the ternary tower `q = 3` (`H1`) and the higher odd primes `5 ≤ q` (`H2`), both
   equipped with the full tower of intermediate level and quotient divisibilities.
-/

-- Credit: @dotneet

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1_H4_R1_H3_R1

open OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1_H4_R1 (divisor_at_odd_index)
open Finset

/-- Exclusion of some height in the ternary tower `q = 3`, equipped with all intermediate level and layer-quotient divisibilities. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ j : ℕ, ∀ n : ℕ, 0 < n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    (∀ i ≤ j + 1, 2 ^ (2 ^ k * 3 ^ i) + 1 ∣ n) →
    (∀ i < j + 1, ∃ Q : ℕ,
      (2 ^ (2 ^ k * 3 ^ i) + 1) * Q = 2 ^ (2 ^ k * 3 ^ (i + 1)) + 1 ∧
      2 ^ (2 ^ k * 3 ^ i) + 1 ≤ Q ∧ Odd Q ∧ Q ∣ n) →
    ¬ (2 ^ (2 ^ k * 3 ^ (j + 1)) + 1 ∣ n)

/-- Exclusion of some height in the tower for odd primes `5 ≤ q`, equipped with all intermediate level and layer-quotient divisibilities. -/
def H2 : Prop :=
  ∀ k q : ℕ, q.Prime → Odd q → 5 ≤ q → ∃ j : ℕ, ∀ n : ℕ, 0 < n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    (∀ i ≤ j + 1, 2 ^ (2 ^ k * q ^ i) + 1 ∣ n) →
    (∀ i < j + 1, ∃ Q : ℕ,
      (2 ^ (2 ^ k * q ^ i) + 1) * Q = 2 ^ (2 ^ k * q ^ (i + 1)) + 1 ∧
      2 ^ (2 ^ k * q ^ i) + 1 ≤ Q ∧ Odd Q ∧ Q ∣ n) →
    ¬ (2 ^ (2 ^ k * q ^ (j + 1)) + 1 ∣ n)

theorem odd_prime_three_or_ge_five {q : ℕ} (hq : q.Prime) (hodd : Odd q) :
    q = 3 ∨ 5 ≤ q := by
  have h2 := hq.two_le
  have hne2 : q ≠ 2 := by
    rintro rfl
    exact Nat.not_even_iff_odd.mpr hodd even_two
  have hne4 : q ≠ 4 := by
    rintro rfl
    exact absurd hq (by decide)
  omega

theorem tower_level_dvd {k q j i n : ℕ} (hodd : Odd q) (hi : i ≤ j + 1)
    (hdvd : 2 ^ (2 ^ k * q ^ (j + 1)) + 1 ∣ n) :
    2 ^ (2 ^ k * q ^ i) + 1 ∣ n := by
  have hodd_pow : Odd (q ^ (j + 1)) := hodd.pow
  have hdvd_pow : q ^ i ∣ q ^ (j + 1) := pow_dvd_pow q hi
  exact divisor_at_odd_index hodd_pow hdvd_pow hdvd

theorem tower_layer_quotient {k q j i n : ℕ} (hq3 : 3 ≤ q) (hodd : Odd q) (hi : i < j + 1)
    (hdvd : 2 ^ (2 ^ k * q ^ (j + 1)) + 1 ∣ n) :
    ∃ Q : ℕ, (2 ^ (2 ^ k * q ^ i) + 1) * Q = 2 ^ (2 ^ k * q ^ (i + 1)) + 1 ∧
      2 ^ (2 ^ k * q ^ i) + 1 ≤ Q ∧ Odd Q ∧ Q ∣ n := by
  have hdvd_succ : 2 ^ (2 ^ k * q ^ (i + 1)) + 1 ∣ n :=
    tower_level_dvd hodd (by omega) hdvd
  let x := 2 ^ (2 ^ k * q ^ i)
  have hx_pos : 0 < 2 ^ k * q ^ i := Nat.mul_pos (by positivity) (pow_pos (by omega) i)
  have hx2 : 2 ≤ x := by
    dsimp [x]
    exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hx_pos)
  have hdiv_x : x + 1 ∣ x ^ q + 1 := by
    simpa using hodd.nat_add_dvd_pow_add_pow x 1
  have hx_pow : x ^ q = 2 ^ (2 ^ k * q ^ (i + 1)) := by
    dsimp [x]
    rw [← pow_mul, mul_assoc, ← pow_succ]
  rw [hx_pow] at hdiv_x
  obtain ⟨Q, hQ_eq⟩ := hdiv_x
  have hQ_ge : x + 1 ≤ Q := by
    have hmono : x ^ 3 ≤ x ^ q := Nat.pow_le_pow_right (by omega) hq3
    have hsq : (x + 1) * (x + 1) ≤ x ^ 3 + 1 := by
      nlinarith [Nat.mul_le_mul_right (x * x) hx2, Nat.mul_le_mul_right x hx2]
    have hmul : (x + 1) * (x + 1) ≤ (x + 1) * Q := by
      have : x ^ 3 + 1 ≤ 2 ^ (2 ^ k * q ^ (i + 1)) + 1 := by
        rw [← hx_pow]
        omega
      omega
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  have hodd_prod : Odd ((x + 1) * Q) := by
    rw [← hQ_eq]
    have h2 : 2 ∣ 2 ^ (2 ^ k * q ^ (i + 1)) :=
      dvd_pow_self 2 (Nat.mul_pos (by positivity) (pow_pos (by omega) (i + 1))).ne'
    obtain ⟨m, hm⟩ := h2
    exact ⟨m, by omega⟩
  have hodd_Q : Odd Q := (Nat.odd_mul.mp hodd_prod).2
  have hdvd_Q : Q ∣ n := (dvd_mul_left Q (x + 1)).trans (hQ_eq.symm ▸ hdvd_succ)
  exact ⟨Q, hQ_eq.symm, hQ_ge, hodd_Q, hdvd_Q⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1_H4_R1.H3 := by
  intro h1 h2 k q hq hodd
  rcases odd_prime_three_or_ge_five hq hodd with rfl | hq5
  · obtain ⟨j, hj⟩ := h1 k
    refine ⟨j, fun n hn hprod hdvd => ?_⟩
    exact hj n hn hprod
      (fun i hi => tower_level_dvd hodd hi hdvd)
      (fun i hi => tower_layer_quotient (by decide) hodd hi hdvd)
      hdvd
  · obtain ⟨j, hj⟩ := h2 k q hq hodd hq5
    refine ⟨j, fun n hn hprod hdvd => ?_⟩
    exact hj n hn hprod
      (fun i hi => tower_level_dvd hodd hi hdvd)
      (fun i hi => tower_layer_quotient (by omega) hodd hi hdvd)
      hdvd

end OMA.R_Erdos1052_erdos_1052_R3_H2_R3_H3_R1_H4_R1_H3_R1
