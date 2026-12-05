import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R41_H3_R4
import Mathlib

-- Credit: @Squee451

/-!
# Kummer Higher-Scale Jump Criterion (`Erdos396.erdos_396.R2.H2.R3.H2.R4.H2.R41.H3.R4.H1`)

If `p` is prime, `2 * i < p`, `i ≤ n`, `p ∣ n - i`, and `p ∣ n.centralBinom`, then by Kummer's
theorem (`Nat.factorization_choose'`) some scale `j ≥ 1` has a base-`p` carry `p ^ j ≤ 2 * (n % p ^ j)`.
Since `n % p = i` and `2 * i < p`, no carry occurs at `j = 1`; hence `j ≥ 2`, and the carry
is equivalent to `2 * (n / p ^ j) < (2 * n) / p ^ j`.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R41_H3_R4.H1 := by
  intro p n i hp hip hin hp_sub hp_cb
  have hcb_ne : n.centralBinom ≠ 0 := (Nat.centralBinom_pos n).ne'
  have hfac_pos : 0 < n.centralBinom.factorization p := by
    have h1 : 1 ≤ n.centralBinom.factorization p :=
      (hp.pow_dvd_iff_le_factorization hcb_ne).mp (by simpa only [pow_one] using hp_cb)
    omega
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' hp (Nat.lt_add_one (Nat.log p (n + n)))] at hfac_pos
  obtain ⟨j, hj_mem⟩ := Finset.card_pos.mp hfac_pos
  obtain ⟨hj_ico, hcarry⟩ := Finset.mem_filter.mp hj_mem
  have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj_ico).1
  have hj_ne1 : j ≠ 1 := by
    rintro rfl
    rw [pow_one] at hcarry
    obtain ⟨q, hq⟩ := hp_sub
    have hn_eq : n = i + p * q := by omega
    have hmod : n % p = i := by
      rw [hn_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : i < p)]
    rw [hmod] at hcarry
    omega
  refine ⟨j, by omega, ?_⟩
  let P := p ^ j
  have hP_pos : 0 < P := pow_pos hp.pos j
  change 2 * (n / P) < (2 * n) / P
  have hmul : (2 * (n / P) + 1) * P ≤ 2 * n := by
    have hdiv_mod := Nat.div_add_mod n P
    calc
      (2 * (n / P) + 1) * P = 2 * (P * (n / P)) + P := by ring
      _ ≤ 2 * (P * (n / P)) + (n % P + n % P) := by dsimp [P]; omega
      _ = 2 * (P * (n / P) + n % P) := by ring
      _ = 2 * n := by rw [hdiv_mod]
  have hdiv := Nat.div_le_div_right hmul (c := P)
  rw [Nat.mul_div_cancel _ hP_pos] at hdiv
  omega
