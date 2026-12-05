import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R2_H3_R3
import Mathlib

theorem sum_fact (p : ℕ) [Fact p.Prime] : ∀ m : ℕ,
    ∑ i ∈ Finset.range m, padicValNat p (i + 1) = padicValNat p (Nat.factorial m) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ, padicValNat.mul (by omega) (Nat.factorial_ne_zero m)]
    ring

theorem val_sub (p : ℕ) [hp : Fact p.Prime] (a j : ℕ) (hj : j ≠ 0) (hja : j < a)
    (h : padicValNat p j < padicValNat p a) : padicValNat p (a - j) = padicValNat p j := by
  have ha : a ≠ 0 := by omega
  have hs : a - j ≠ 0 := by omega
  apply le_antisymm
  · by_contra hc
    rw [not_le] at hc
    have h1 : p ^ (padicValNat p j + 1) ∣ a - j := (padicValNat_dvd_iff_le hs).2 hc
    have h2 : p ^ (padicValNat p j + 1) ∣ a := (padicValNat_dvd_iff_le ha).2 (by omega)
    have h3 : p ^ (padicValNat p j + 1) ∣ a - (a - j) := Nat.dvd_sub h2 h1
    have h4 : a - (a - j) = j := by omega
    rw [h4] at h3
    have := (padicValNat_dvd_iff_le hj).1 h3
    omega
  · have h1 : p ^ (padicValNat p j) ∣ a - j := by
      apply Nat.dvd_sub
      · exact (padicValNat_dvd_iff_le ha).2 h.le
      · exact pow_padicValNat_dvd
    exact (padicValNat_dvd_iff_le hs).1 h1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R2_H3_R3.H1 := by
  intro k n p hp hkn _ hd
  haveI : Fact p.Prime := ⟨hp⟩
  have hlt : k + 1 < p ^ (k + 1) := Nat.lt_pow_self hp.one_lt
  have hle : p ^ (k + 1) ≤ n + 1 := Nat.le_of_dvd (by omega) hd
  have hv : k + 1 ≤ padicValNat p (n + 1) := (padicValNat_dvd_iff_le (by omega)).1 hd
  have key : ∀ i ∈ Finset.range (k + 1), padicValNat p (n - i) = padicValNat p (i + 1) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have : n - i = n + 1 - (i + 1) := by omega
    rw [this]
    apply val_sub p (n + 1) (i + 1) (by omega) (by omega)
    have h1 : p ^ padicValNat p (i + 1) ≤ i + 1 := Nat.le_of_dvd (by omega) pow_padicValNat_dvd
    have h2 : padicValNat p (i + 1) < k + 1 := by
      by_contra hc
      rw [not_lt] at hc
      have : p ^ (k + 1) ≤ p ^ padicValNat p (i + 1) := Nat.pow_le_pow_right hp.pos hc
      omega
    omega
  rw [Finset.sum_congr rfl key, sum_fact]
  have := sub_one_mul_padicValNat_factorial (p := p) (k + 1)
  have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
  have : padicValNat p (Nat.factorial (k + 1)) ≤ (p - 1) * padicValNat p (Nat.factorial (k + 1)) := Nat.le_mul_of_pos_left _ hp1
  omega
