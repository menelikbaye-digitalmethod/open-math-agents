import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1

-- Step Erdos396.erdos_396.R3.H2.R1.H2.R2.H3.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R1.H2.R2.H3.R1.H2.R1
-- n ≡ -1 mod p^(k+1) gives v_p(n-i) = v_p(i+1) for i <= k; the sum is v_p((k+1)!) <= k+1 by Legendre.

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1.H1 := by
  intro p k n hp hkn hdvd
  have := Fact.mk hp
  have hp1 : 1 < p := hp.one_lt
  -- each `n - i` has the same `p`-adic valuation as `i + 1`
  have hval : ∀ i ∈ range (k + 1), padicValNat p (n - i) = padicValNat p (i + 1) := by
    intro i hi
    rw [Finset.mem_range] at hi
    set v := padicValNat p (i + 1) with hv
    have hm0 : n - i ≠ 0 := by omega
    have hj : p ^ v ∣ i + 1 := pow_padicValNat_dvd
    have hjn : ¬ p ^ (v + 1) ∣ i + 1 := pow_succ_padicValNat_not_dvd (by omega)
    have hvk : v + 1 ≤ k + 1 := by
      by_contra hc
      have h1 : p ^ (k + 1) ∣ p ^ v := pow_dvd_pow p (by omega)
      have h2 : p ^ (k + 1) ≤ i + 1 := Nat.le_of_dvd (by omega) (h1.trans hj)
      have h3 : k + 1 < p ^ (k + 1) := Nat.lt_pow_self hp1
      omega
    have hsum : n - i + (i + 1) = n + 1 := by omega
    have hA : p ^ v ∣ n - i := by
      have : p ^ v ∣ n - i + (i + 1) := by
        rw [hsum]; exact (pow_dvd_pow p (by omega)).trans hdvd
      exact (Nat.dvd_add_left hj).mp this
    have hB : ¬ p ^ (v + 1) ∣ n - i := by
      intro h
      have : p ^ (v + 1) ∣ n - i + (i + 1) := by
        rw [hsum]; exact (pow_dvd_pow p hvk).trans hdvd
      exact hjn ((Nat.dvd_add_right h).mp this)
    have h1 : v ≤ padicValNat p (n - i) := (padicValNat_dvd_iff_le hm0).mp hA
    have h2 : ¬ v + 1 ≤ padicValNat p (n - i) := fun h => hB ((padicValNat_dvd_iff_le hm0).mpr h)
    omega
  rw [Finset.sum_congr rfl hval]
  have hfact : ∀ m : ℕ, ∑ i ∈ range m, padicValNat p (i + 1) = padicValNat p m.factorial := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, Nat.factorial_succ,
        padicValNat.mul (by omega) (Nat.factorial_ne_zero m), add_comm]
  rw [hfact]
  have hleg := sub_one_mul_padicValNat_factorial (p := p) (k + 1)
  have : padicValNat p (k + 1).factorial ≤ (p - 1) * padicValNat p (k + 1).factorial :=
    Nat.le_mul_of_pos_left _ (by omega)
  omega
