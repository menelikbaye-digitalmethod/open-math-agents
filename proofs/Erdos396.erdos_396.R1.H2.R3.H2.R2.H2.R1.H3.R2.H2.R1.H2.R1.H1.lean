import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R2_H2_R1_H2_R1

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R1.H3.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R1.H3.R2.H2.R1.H2.R1
-- Credit: @dogaozden

namespace ODStep_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R2_H2_R1_H2_R1_H1

open EuclideanGeometry 
open scoped BigOperators Classical


theorem leaf : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R2_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R2_H2_R1_H2_R1.H1
  intro n p L i hp hin hiL hdvd
  have hp1 : 1 < p := hp.one_lt
  have hmod : ∀ x m : ℕ, 0 < m → m ∣ x + 1 → x % m = m - 1 := by
    intro x m hm hd
    rcases (show m = 1 ∨ 2 ≤ m by omega) with rfl | h2
    · rw [Nat.mod_one]
    have h0 : (x + 1) % m = 0 := Nat.mod_eq_zero_of_dvd hd
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < m by omega)] at h0
    have hl := Nat.mod_lt x hm
    generalize x % m = r at h0 hl ⊢
    rcases (show r + 1 < m ∨ r + 1 = m by omega) with h | h
    · rw [Nat.mod_eq_of_lt h] at h0; omega
    · omega
  have hdig : ∀ k, k < L → p ≤ 2 * ((n / p ^ k) % p) := by
    intro k hk
    have hq : 0 < p ^ k := pow_pos hp.pos k
    have hk0 := hmod n (p ^ k) hq ((pow_dvd_pow p (by omega : k ≤ L)).trans hdvd)
    have hda := Nat.div_add_mod n (p ^ k)
    rw [hk0] at hda
    have hn1 : n + 1 = p ^ k * (n / p ^ k + 1) := by
      rw [mul_add, mul_one]
      generalize p ^ k * (n / p ^ k) = A at hda ⊢
      generalize p ^ k = q at hda hq ⊢
      omega
    have hd1 : p ^ k * p ∣ p ^ k * (n / p ^ k + 1) := by
      rw [← hn1, ← pow_succ]; exact (pow_dvd_pow p (by omega : k + 1 ≤ L)).trans hdvd
    have hd2 : p ∣ n / p ^ k + 1 := Nat.dvd_of_mul_dvd_mul_left hq hd1
    rw [hmod (n / p ^ k) p hp.pos hd2]
    omega
  have hni : 0 < n - i := by omega
  have hpv : p ^ padicValNat p (n - i) ∣ n - i := pow_padicValNat_dvd
  have hvL : padicValNat p (n - i) < L := by
    by_contra h
    have h1 : p ^ L ∣ n - i := (pow_dvd_pow p (by omega)).trans hpv
    have h2 : p ^ L ∣ (n + 1) - (n - i) := by
      first
      | exact Nat.dvd_sub hdvd h1
      | exact Nat.dvd_sub' hdvd h1
      | exact Nat.dvd_sub (by omega) hdvd h1
    have h3 : (n + 1) - (n - i) = i + 1 := by omega
    rw [h3] at h2
    have := Nat.le_of_dvd (by omega) h2
    omega
  have hvlog : padicValNat p (n - i) ≤ Nat.log p n := by
    apply Nat.le_log_of_pow_le hp1
    exact (Nat.le_of_dvd hni hpv).trans (by omega)
  calc padicValNat p (n - i) = (Finset.Icc 1 (padicValNat p (n - i))).card := by simp
    _ ≤ _ := by
      apply Finset.card_le_card
      intro j hj
      have hj' := Finset.mem_Icc.mp hj
      rw [Finset.mem_filter, Finset.mem_Ico]
      exact ⟨⟨hj'.1, by omega⟩, hdig (j - 1) (by omega)⟩

end ODStep_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R2_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R2_H2_R1_H2_R1.H1 := ODStep_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R1_H3_R2_H2_R1_H2_R1_H1.leaf
