import OMAReductions.R_Erdos396_erdos_396_R1_H2_R4_H3_R1
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R4.H3.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R4.H3.R1
-- Credit: @futurum-dev

/-! Write w = v_p((2L)!) >= 1. Since p^(2w) | n + 1, each factor n - i (i < L) has v_p(n - i) <= v_p(i + 1)
(a common power p^min(v_p(n - i), 2w) divides i + 1, whose valuation is at most w < 2w). Summing,
v_p(n (n-1) ... (n-L+1)) <= v_p(L!) <= w <= 2w <= v_p(n + 1) <= v_p(C(2n, n)) since n + 1 | C(2n, n). -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R1.H1 := by
  intro L n hL hLn hdvd p hp hpL
  obtain ⟨w, hw⟩ : ∃ w, w = (2 * L).factorial.factorization p := ⟨_, rfl⟩
  have hfac0 : (2 * L).factorial ≠ 0 := Nat.factorial_ne_zero _
  have hw1 : 1 ≤ w := by
    rw [hw]
    exact (hp.pow_dvd_iff_le_factorization hfac0).mp (by rw [pow_one]; exact hp.dvd_factorial.mpr hpL)
  have hM : p ^ (2 * w) ∣ n + 1 := by
    refine dvd_trans ?_ hdvd
    rw [pow_mul', hw]
    exact pow_dvd_pow_of_dvd (Nat.ordProj_dvd _ p) 2
  have hcb : 2 * w ≤ n.centralBinom.factorization p :=
    (hp.pow_dvd_iff_le_factorization (Nat.centralBinom_ne_zero n)).mp
      (dvd_trans hM (Nat.succ_dvd_centralBinom n))
  have hterm : ∀ i ∈ Finset.range L, (n - i).factorization p ≤ (i + 1).factorization p := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hi1 : (i + 1).factorization p ≤ w := by
      have hd : i + 1 ∣ (2 * L).factorial := Nat.dvd_factorial (by omega) (by omega)
      rw [hw]
      exact (Nat.factorization_le_iff_dvd (by omega) hfac0).mpr hd p
    obtain ⟨t, ht⟩ : ∃ t, t = (n - i).factorization p := ⟨_, rfl⟩
    have hs : p ^ (min t (2 * w)) ∣ i + 1 := by
      have h1 : p ^ (min t (2 * w)) ∣ n - i := by
        refine dvd_trans (pow_dvd_pow p (min_le_left _ _)) ?_
        rw [ht]
        exact Nat.ordProj_dvd _ p
      have h2 : p ^ (min t (2 * w)) ∣ n - i + (i + 1) := by
        rw [show n - i + (i + 1) = n + 1 by omega]
        exact dvd_trans (pow_dvd_pow p (min_le_right _ _)) hM
      exact (Nat.dvd_add_right h1).mp h2
    have h3 := (hp.pow_dvd_iff_le_factorization (by omega : i + 1 ≠ 0)).mp hs
    rw [← ht]
    omega
  have hprod : (n.descFactorial L).factorization p = ∑ i ∈ Finset.range L, (n - i).factorization p := by
    rw [Nat.descFactorial_eq_prod_range,
      Nat.factorization_prod (fun i hi => by have := Finset.mem_range.mp hi; omega),
      Finsupp.finset_sum_apply]
  have hfact : ∑ i ∈ Finset.range L, (i + 1).factorization p = L.factorial.factorization p := by
    rw [← Finset.prod_range_add_one_eq_factorial, Nat.factorization_prod (fun i _ => by omega),
      Finsupp.finset_sum_apply]
  have hLw : L.factorial.factorization p ≤ w := by
    rw [hw]
    exact (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _) hfac0).mpr
      (Nat.factorial_dvd_factorial (by omega)) p
  calc (n.descFactorial L).factorization p
      = ∑ i ∈ Finset.range L, (n - i).factorization p := hprod
    _ ≤ ∑ i ∈ Finset.range L, (i + 1).factorization p := Finset.sum_le_sum hterm
    _ = L.factorial.factorization p := hfact
    _ ≤ w := hLw
    _ ≤ n.centralBinom.factorization p := by omega
