import OMAReductions.R_Erdos396_erdos_396_R6_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R2.H1 := fun p n hp => by
  have := Fact.mk hp
  have hv : padicValNat p n.centralBinom =
      ((Finset.Ico 1 (Nat.log p (2 * n) + 1)).filter (fun i => p ^ i ≤ n % p ^ i + n % p ^ i)).card := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    simpa [show 2 * n - n = n by omega] using padicValNat_choose (p := p) (n := 2 * n) (k := n) (by omega) (by omega)
  rw [dvd_iff_padicValNat_ne_zero (Nat.centralBinom_ne_zero n), hv, ne_eq,
    Finset.card_eq_zero, ← ne_eq, ← Finset.nonempty_iff_ne_empty]
  constructor
  · rintro ⟨j, hj⟩
    simp only [Finset.mem_filter, Finset.mem_Ico] at hj
    by_contra h; push Not at h
    have aux : ∀ k, 2 * (n % p ^ k) < p ^ k := fun k => by
      induction k with
      | zero => simp [Nat.mod_one]
      | succ k ih =>
        rw [Nat.mod_pow_succ, pow_succ]
        have := Nat.mul_le_mul_left (p ^ k) (h k)
        nlinarith
    have := aux j; omega
  · rintro ⟨r, hr⟩
    have hc : p ^ (r + 1) ≤ 2 * (n % p ^ (r + 1)) := by
      rw [Nat.mod_pow_succ, pow_succ]
      calc p ^ r * p = p * p ^ r := mul_comm _ _
        _ ≤ 2 * (n / p ^ r % p) * p ^ r := Nat.mul_le_mul_right _ hr
        _ = 2 * (p ^ r * (n / p ^ r % p)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)
    refine ⟨r + 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,
      Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp.one_lt (hc.trans (Nat.mul_le_mul_left 2 (Nat.mod_le _ _))))⟩,
      by omega⟩⟩
