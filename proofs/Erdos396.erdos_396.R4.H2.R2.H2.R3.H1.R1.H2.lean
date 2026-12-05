import OMAReductions.R_Erdos396_erdos_396_R4_H2_R2_H2_R3_H1_R1
import Mathlib

lemma E396W_digit (p h t x : ℕ) (hp : 2 ≤ p) (ht : t ≤ h) (hx : x % p ^ h = p ^ h - 1) :
    x % p ^ t = p ^ t - 1 := by
  have hdvd : p ^ t ∣ p ^ h := pow_dvd_pow p ht
  rw [← Nat.mod_mod_of_dvd x hdvd, hx]
  have hA : 1 ≤ p ^ t := Nat.one_le_pow _ _ (by omega)
  have hB : 1 ≤ p ^ (h - t) := Nat.one_le_pow _ _ (by omega)
  have hAB : p ^ t * p ^ (h - t) = p ^ h := by rw [← pow_add, Nat.add_sub_cancel' ht]
  have hAB1 : 1 ≤ p ^ t * p ^ (h - t) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have e : p ^ h - 1 = (p ^ t - 1) + p ^ t * (p ^ (h - t) - 1) := by
    rw [← hAB]
    zify [hA, hB, hAB1]
    ring
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R3_H1_R1.H2 := by
  intro p h m j hp hh hm hnd hdig
  haveI := Fact.mk hp
  have hp2 := hp.two_le
  set v := padicValNat p m with hvdef
  have hv : v < h := by
    by_contra hc
    push_neg at hc
    exact hnd ((pow_dvd_pow p hc).trans pow_padicValNat_dvd)
  have hC0 : m.centralBinom ≠ 0 := Nat.centralBinom_ne_zero m
  have hC : h ≤ padicValNat p m.centralBinom := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
      padicValNat_choose' (b := h * j + h + 1 + Nat.log p (m + m)) (by omega)]
    have hsub : Finset.Ico (h * j + 1) (h * j + h + 1) ⊆
        (Finset.Ico 1 (h * j + h + 1 + Nat.log p (m + m))).filter
          (fun i => p ^ i ≤ m % p ^ i + m % p ^ i) := by
      intro i hi
      rw [Finset.mem_Ico] at hi
      rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      obtain ⟨t, rfl⟩ : ∃ t, i = h * j + t := ⟨i - h * j, by omega⟩
      have ht1 : 1 ≤ t := by omega
      have hth : t ≤ h := by omega
      have hx : m / p ^ (h * j) % p ^ h = p ^ h - 1 := by rw [pow_mul]; exact hdig
      have hd := E396W_digit p h t _ hp2 hth hx
      have hmod : m % p ^ (h * j + t) = m % p ^ (h * j) + p ^ (h * j) * (m / p ^ (h * j) % p ^ t) := by
        rw [pow_add, Nat.mod_mul]
      rw [hd] at hmod
      have hQ : 2 ≤ p ^ t := le_trans hp2 (by
        calc p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ t := Nat.pow_le_pow_right (by omega) ht1)
      have hP : 0 < p ^ (h * j) := by positivity
      obtain ⟨Q1, hQ1⟩ : ∃ Q1, p ^ t = Q1 + 1 := ⟨p ^ t - 1, by omega⟩
      rw [hQ1, Nat.add_sub_cancel] at hmod
      rw [hmod, pow_add, hQ1]
      have h3 : p ^ (h * j) ≤ p ^ (h * j) * Q1 := Nat.le_mul_of_pos_right _ (by omega)
      rw [mul_add, mul_one]
      generalize p ^ (h * j) * Q1 = X at *
      generalize m % p ^ (h * j) = a at *
      omega
    calc h = (Finset.Ico (h * j + 1) (h * j + h + 1)).card := by simp
      _ ≤ _ := Finset.card_le_card hsub
  intro hdvd
  have hg : p ^ v ∣ Nat.gcd m m.centralBinom :=
    Nat.dvd_gcd pow_padicValNat_dvd ((padicValNat_dvd_iff_le hC0).mpr (by omega))
  have hmg : m = Nat.gcd m m.centralBinom * (m / Nat.gcd m m.centralBinom) :=
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left m m.centralBinom)).symm
  have : p ^ (v + 1) ∣ m := by
    rw [pow_succ, hmg]
    exact mul_dvd_mul hg hdvd
  exact pow_succ_padicValNat_not_dvd hm.ne' this
