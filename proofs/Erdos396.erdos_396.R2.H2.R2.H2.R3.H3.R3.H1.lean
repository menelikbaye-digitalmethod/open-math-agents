import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R3
import Mathlib

open Finset

private lemma carry_dvd_centralBinom (n p j : ℕ) (hp : p.Prime) (hj : 1 ≤ j)
    (hcarry : p ^ j ≤ 2 * (n % p ^ j)) : p ∣ n.centralBinom := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, ← pow_one p,
    padicValNat_dvd_iff_le (Nat.choose_pos (by omega)).ne',
    padicValNat_choose' (lt_add_one (Nat.log p (n + n)))]
  refine Finset.one_le_card.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj, ?_⟩, by omega⟩⟩
  have hle : j ≤ Nat.log p (n + n) :=
    Nat.le_log_of_pow_le hp.one_lt (by have := Nat.mod_le n (p ^ j); omega)
  omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R3_H3_R3.H1 := by
  intro n p j hp hj hlt
  apply carry_dvd_centralBinom n p j hp hj
  by_contra! hno
  have hpj : 0 < p ^ j := pow_pos hp.pos j
  have hdecomp : 2 * n = 2 * (n % p ^ j) + p ^ j * (2 * (n / p ^ j)) := by
    have hn1 := (Nat.div_add_mod n (p ^ j)).symm
    calc
      2 * n = 2 * (p ^ j * (n / p ^ j) + n % p ^ j) := by rw [← hn1]
      _ = 2 * (n % p ^ j) + p ^ j * (2 * (n / p ^ j)) := by ring
  have hdiv : (2 * n) / p ^ j = 2 * (n / p ^ j) := by
    rw [hdecomp, Nat.add_mul_div_left _ _ hpj, Nat.div_eq_of_lt hno, zero_add]
  omega
