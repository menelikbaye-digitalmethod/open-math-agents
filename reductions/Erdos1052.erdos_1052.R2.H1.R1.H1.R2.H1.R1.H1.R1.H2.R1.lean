import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H1_R1

/-!
# Where the repeated Fermat prime comes from (`Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H1.R1.H1.R1.H2.R1`)

Setting of the step: `n` is unitary perfect, `a = v₂(n) > 0`, `2 ^ a + 1 ∣ n / 2 ^ a`, `s = v₂(a)`
and `F = 2 ^ (2 ^ s) + 1` is not squarefree. Pick a prime `p` with `p ^ 2 ∣ F`.

* The order of `2` modulo `p` is `2 ^ (s + 1)`, so `p = k * 2 ^ (s + 1) + 1` with `k ≥ 1` and
  `s < p`: a uniform bound on `p` bounds `s` (proved in `main`).
* The balance identity `(2 ^ a + 1) * ∏_{q odd, q ∣ n} (1 + q ^ v_q(n)) = 2 * n`, read at `p`, gives
  `v_p(n) = v_p(2 ^ a + 1) + Σ_q v_p(1 + q ^ v_q(n))`, where the `q = p` term vanishes. So either
  `v_p(n) = v_p(2 ^ a + 1)` (the seed `2 ^ a + 1` supplies every copy of `p`), or some odd prime
  `q ≠ p` of `n` has `p ∣ 1 + q ^ v_q(n)` (proved in `main`).

`H1` bounds `p` in the first case, `H2` in the second. Each is implied by the step itself
(`s ≤ K` gives `p ≤ F ≤ 2 ^ (2 ^ K) + 1`) and carries an extra premise on how `p` enters `n`.
-/

-- Credit: @muhuuh

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H1_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R2
open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2

/-- The square prime of `F` is bounded when the seed `2 ^ a + 1` supplies all its copies in `n`. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    let a := n.factorization 2
    let s := a.factorization 2
    let F := 2 ^ (2 ^ s) + 1
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p ^ 2 ∣ F →
      n.factorization p = (2 ^ a + 1).factorization p → p ≤ B

/-- The square prime of `F` is bounded when another odd prime power `q ^ v_q(n)` of `n`
feeds it through `p ∣ 1 + q ^ v_q(n)`. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    let a := n.factorization 2
    let s := a.factorization 2
    let F := 2 ^ (2 ^ s) + 1
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    ∀ p : ℕ, p.Prime → p ^ 2 ∣ F →
      (∃ q ∈ n.primeFactors.erase 2, q ≠ p ∧ p ∣ 1 + q ^ n.factorization q) → p ≤ B

/-- A prime divisor of `2 ^ (2 ^ s) + 1` exceeds `s` (it is `1` modulo `2 ^ (s + 1)`). -/
theorem lt_of_dvd_fermat {s p : ℕ} (hp : p.Prime) (hpF : p ∣ 2 ^ (2 ^ s) + 1) : s < p := by
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hodd : Odd (2 ^ (2 ^ s) + 1) :=
      (even_two.pow_of_ne_zero (Nat.two_pow_pos s).ne').add_one
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hpF)
  obtain ⟨k, hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hp hp2 hpF
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [zero_mul, zero_add] at hk
    exact hp.one_lt.ne' hk
  have h1 : s < 2 ^ (s + 1) := (Nat.lt_two_pow_self).trans (Nat.pow_lt_pow_right (by decide) (by omega))
  have h2 : 2 ^ (s + 1) ≤ k * 2 ^ (s + 1) := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hk0)
  omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H1_R1.H2 := by
  rintro ⟨B1, hB1⟩ ⟨B2, hB2⟩
  refine ⟨max B1 B2, ?_⟩
  intro n hn hv hdvd a s F hS hF
  have hsq := hF
  rw [Nat.squarefree_iff_prime_squarefree] at hsq
  push Not at hsq
  obtain ⟨p, hpP, hpp⟩ := hsq
  have hp : p.Prime := hpP
  have hpF2 : p ^ 2 ∣ F := by rw [sq]; exact hpp
  have hpF : p ∣ F := dvd_of_mul_left_dvd hpp
  have hsp : s < p := lt_of_dvd_fermat hp hpF
  have hpodd : p ≠ 2 := by
    rintro rfl
    have hodd : Odd F := (even_two.pow_of_ne_zero (Nat.two_pow_pos s).ne').add_one
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hpF)
  suffices hpB : p ≤ max B1 B2 by omega
  by_cases hq : ∃ q ∈ n.primeFactors.erase 2, q ≠ p ∧ p ∣ 1 + q ^ n.factorization q
  · exact (hB2 n hn hv hdvd hS p hp hpF2 hq).trans (le_max_right _ _)
  refine (hB1 n hn hv hdvd hS p hp hpF2 ?_).trans (le_max_left _ _)
  push Not at hq
  obtain ⟨hnpos, hprod⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hnpos.ne'] at hprod
  have ha0 : 0 < a := by
    change 0 < n.factorization 2
    rw [Nat.factorization_def n Nat.prime_two]
    exact hv
  have htwo : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    exact ha0.ne'
  let P := ∏ q ∈ n.primeFactors.erase 2, (1 + q ^ n.factorization q)
  have hbudget : (2 ^ a + 1) * P = 2 * n := by
    rw [← hprod]
    simpa only [a, P, Nat.add_comm (2 ^ n.factorization 2) 1] using
      (Finset.mul_prod_erase n.primeFactors (fun q => 1 + q ^ n.factorization q) htwo)
  have hpP' : ¬ p ∣ P := by
    intro hd
    obtain ⟨q, hqmem, hdq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
    by_cases hqp : q = p
    · subst hqp
      have hqn : q ∈ n.primeFactors := Finset.mem_of_mem_erase hqmem
      have he : n.factorization q ≠ 0 := by
        rw [← Finsupp.mem_support_iff, Nat.support_factorization]
        exact hqn
      have hpow : q ∣ q ^ n.factorization q := dvd_pow_self q he
      have h1 : q ∣ 1 := (Nat.dvd_add_right hpow).mp (by rwa [Nat.add_comm] at hdq)
      exact hp.one_lt.ne' (Nat.dvd_one.mp h1)
    · exact hq q hqmem hqp hdq
  have hP0 : P ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hbudget
    omega
  have hval := congrArg (fun m : ℕ => m.factorization p) hbudget
  change ((2 ^ a + 1) * P).factorization p = (2 * n).factorization p at hval
  rw [Nat.factorization_mul (by positivity) hP0, Nat.factorization_mul (by decide) hnpos.ne',
    Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hpP',
    Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply, if_neg (Ne.symm hpodd), Nat.add_zero, Nat.zero_add] at hval
  exact hval.symm

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H1_R1_H2_R1
