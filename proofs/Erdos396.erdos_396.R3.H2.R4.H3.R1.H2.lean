import OMAReductions.R_Erdos396_erdos_396_R3_H2_R4_H3_R1
import Mathlib

-- Step Erdos396.erdos_396.R3.H2.R4.H3.R1.H2: hypothesis H2 of reduction Erdos396.erdos_396.R3.H2.R4.H3.R1
-- Credit: @Hankyone

open Finset

namespace OMA.E396R4H3R1H2

/-- A carry position `j` of `p ^ v * m` lies above `v`, and `j - v` is a carry position of `m`:
the lowest `v` base-`p` digits of `p ^ v * m` are zero and the others are the digits of `m`. -/
lemma carry_unshift {p v m j : ℕ} (hp : p.Prime)
    (hc : p ^ j ≤ 2 * ((p ^ v * m) % p ^ j)) :
    v < j ∧ (1 ≤ j - v ∧ j - v < 2 * m + 1) ∧ p ^ (j - v) ≤ 2 * (m % p ^ (j - v)) := by
  have hppos : 0 < p ^ v := pow_pos hp.pos v
  have hjv : v < j := by
    by_contra hcon
    rw [not_lt] at hcon
    have hd : p ^ j ∣ p ^ v * m := (pow_dvd_pow p hcon).trans (dvd_mul_right _ _)
    rw [Nat.mod_eq_zero_of_dvd hd] at hc
    have : 0 < p ^ j := pow_pos hp.pos j
    omega
  have hpj : p ^ j = p ^ v * p ^ (j - v) := by
    rw [← pow_add]
    congr 1
    omega
  have hc' : p ^ (j - v) ≤ 2 * (m % p ^ (j - v)) := by
    rw [hpj, Nat.mul_mod_mul_left] at hc
    have h3 : p ^ v * p ^ (j - v) ≤ p ^ v * (2 * (m % p ^ (j - v))) := by
      calc p ^ v * p ^ (j - v) ≤ 2 * (p ^ v * (m % p ^ (j - v))) := hc
        _ = p ^ v * (2 * (m % p ^ (j - v))) := by ring
    exact Nat.le_of_mul_le_mul_left h3 hppos
  have h1 : j - v < p ^ (j - v) := Nat.lt_pow_self hp.one_lt
  have h2 : m % p ^ (j - v) ≤ m := Nat.mod_le _ _
  exact ⟨hjv, ⟨by omega, by omega⟩, hc'⟩

end OMA.E396R4H3R1H2

open OMA.E396R4H3R1H2 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R4_H3_R1.H2 := by
  intro N p hp _ v m
  have hpv : p ^ v ∣ N := pow_padicValNat_dvd
  have hm : p ^ v * m = N := Nat.mul_div_cancel' hpv
  apply Finset.card_le_card_of_injOn (fun j => j - v)
  · intro j hj
    rw [Finset.mem_coe, mem_filter, mem_Ico] at hj
    rw [Finset.mem_coe, mem_filter, mem_Ico]
    have hc := hj.2
    rw [← hm] at hc
    exact (carry_unshift hp hc).2
  · intro a ha b hb hab
    rw [Finset.mem_coe, mem_filter, mem_Ico] at ha hb
    have hca := ha.2
    have hcb := hb.2
    rw [← hm] at hca hcb
    have hva := (carry_unshift hp hca).1
    have hvb := (carry_unshift hp hcb).1
    have hab' : a - v = b - v := hab
    omega

