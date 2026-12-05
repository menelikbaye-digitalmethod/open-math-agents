import OMAReductions.R_Erdos396_erdos_396_R10_H2_R3
import Mathlib

open Finset

namespace OMAR10H2R3Aux

theorem kumB (p X b : ℕ) (hp : p.Prime) (hb : Nat.log p (2 * X) < b) :
    (Nat.centralBinom X).factorization p = ((Ico 1 b).filter fun j => p ^ j ≤ 2 * (X % p ^ j)).card := by
  haveI := Fact.mk hp
  rw [Nat.factorization_def _ hp, Nat.centralBinom_eq_two_mul_choose,
    padicValNat_choose (by omega : X ≤ 2 * X) hb]
  congr 1
  refine Finset.filter_congr (fun j _ => ?_)
  rw [show 2 * X - X = X by omega]
  omega

end OMAR10H2R3Aux

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R10_H2_R3.H2 := by
  intro n p hp hj
  obtain ⟨j, hj1, hjump⟩ := hj
  have hpj : 0 < p ^ j := Nat.pos_of_ne_zero (pow_ne_zero j hp.ne_zero)
  have e := Nat.div_add_mod n (p ^ j)
  have h2 : 2 * n / p ^ j = 2 * (n % p ^ j) / p ^ j + 2 * (n / p ^ j) := by
    have hm : p ^ j * (2 * (n / p ^ j)) = 2 * (p ^ j * (n / p ^ j)) := by ring
    rw [show 2 * n = 2 * (n % p ^ j) + p ^ j * (2 * (n / p ^ j)) by omega]
    exact Nat.add_mul_div_left _ _ hpj
  have h3 : 1 ≤ 2 * (n % p ^ j) / p ^ j := by omega
  have h4 : p ^ j ≤ 2 * (n % p ^ j) := by
    rwa [Nat.le_div_iff_mul_le hpj, one_mul] at h3
  have hmod : n % p ^ j ≤ n := Nat.mod_le _ _
  apply (hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero n)).mpr
  rw [OMAR10H2R3Aux.kumB p n (Nat.log p (2 * n) + 1) hp (by omega)]
  apply Finset.card_pos.mpr
  refine ⟨j, mem_filter.mpr ⟨mem_Ico.mpr ⟨hj1, ?_⟩, h4⟩⟩
  have : j ≤ Nat.log p (2 * n) := Nat.le_log_of_pow_le hp.one_lt (by omega)
  omega
