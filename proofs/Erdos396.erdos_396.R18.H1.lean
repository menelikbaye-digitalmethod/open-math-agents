import OMAReductions.R_Erdos396_erdos_396_R18
import Mathlib

open Finset

namespace OMAR18H1Aux

theorem kumB (p X b : ℕ) (hp : p.Prime) (hb : Nat.log p (2 * X) < b) :
    (Nat.centralBinom X).factorization p = ((Ico 1 b).filter fun j => p ^ j ≤ 2 * (X % p ^ j)).card := by
  haveI := Fact.mk hp
  rw [Nat.factorization_def _ hp, Nat.centralBinom_eq_two_mul_choose,
    padicValNat_choose (by omega : X ≤ 2 * X) hb]
  congr 1
  refine Finset.filter_congr (fun j _ => ?_)
  rw [show 2 * X - X = X by omega]
  omega

theorem mod_eq (n q : ℕ) (hq : 1 ≤ q) (h : q ∣ n + 1) : n % q = q - 1 := by
  obtain ⟨c, hc⟩ := h
  rcases c with _ | c
  · omega
  · have hn : n = (q - 1) + q * c := by rw [mul_add, mul_one] at hc; omega
    rw [hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem gauss (n : ℕ) : n.factorial * n.centralBinom = 2 ^ n * ∏ j ∈ Finset.range n, (2 * j + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, prod_range_succ, pow_succ]
    have h := Nat.succ_mul_centralBinom_succ n
    calc (n + 1) * n.factorial * (n + 1).centralBinom
        = n.factorial * ((n + 1) * (n + 1).centralBinom) := by ring
      _ = n.factorial * (2 * (2 * n + 1) * n.centralBinom) := by rw [h]
      _ = 2 * (2 * n + 1) * (n.factorial * n.centralBinom) := by ring
      _ = 2 * (2 * n + 1) * (2 ^ n * ∏ j ∈ Finset.range n, (2 * j + 1)) := by rw [ih]
      _ = _ := by ring

theorem carry (B n : ℕ) (h : 2 ^ B ∣ n + 1) : 2 ^ B ∣ n.centralBinom := by
  have hv : B ≤ (n.centralBinom).factorization 2 := by
    rw [kumB 2 n (max B (Nat.log 2 (2 * n)) + 1) Nat.prime_two (by omega)]
    calc B = (Icc 1 B).card := by simp
      _ ≤ _ := by
        apply card_le_card
        intro j hj
        rw [mem_Icc] at hj
        rw [mem_filter, mem_Ico]
        have hq : 2 ≤ 2 ^ j := by
          calc 2 = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj.1
        rw [mod_eq n (2 ^ j) (by omega) ((pow_dvd_pow 2 hj.2).trans h)]
        refine ⟨⟨hj.1, Nat.lt_succ_of_le (le_trans hj.2 (le_max_left _ _))⟩, by omega⟩
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).mpr hv

end OMAR18H1Aux

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R18.H1 :=
  ⟨OMAR18H1Aux.gauss, OMAR18H1Aux.carry⟩
