import OMAReductions.R_Erdos396_erdos_396_R19

open Finset

private lemma descFactorial_eq_prod (n m : ℕ) :
    n.descFactorial m = ∏ i ∈ Finset.range m, (n - i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, ← ih, mul_comm]

private lemma centralBinom_step (r : ℕ) :
    (r + 1) * (r + 1).centralBinom = 2 * (2 * r + 1) * r.centralBinom := by
  have h := Nat.succ_mul_centralBinom_succ r
  linarith

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R19.H1 := by
  refine ⟨?_, ?_⟩
  · intro m n hmn
    induction m with
    | zero => simp
    | succ m ih =>
      have hmn' : m ≤ n := by omega
      have hih := ih hmn'
      rw [Nat.descFactorial_succ, mul_assoc, hih, Finset.prod_range_succ, pow_succ]
      set r := n - (m + 1)
      have hnm : n - m = r + 1 := by omega
      have h2nm : 2 * (n - m) - 1 = 2 * r + 1 := by omega
      rw [h2nm, hnm]
      have hstep := centralBinom_step r
      calc (r + 1) * (2 ^ m * (∏ i ∈ Finset.range m, (2 * (n - i) - 1)) * (r + 1).centralBinom)
          = 2 ^ m * (∏ i ∈ Finset.range m, (2 * (n - i) - 1)) * ((r + 1) * (r + 1).centralBinom) := by ring
        _ = 2 ^ m * (∏ i ∈ Finset.range m, (2 * (n - i) - 1)) * (2 * (2 * r + 1) * r.centralBinom) := by
            rw [hstep]
        _ = 2 ^ m * 2 * ((∏ i ∈ Finset.range m, (2 * (n - i) - 1)) * (2 * r + 1)) * r.centralBinom := by ring
  · intro k n p hkn hp hpgt hpdvd
    rw [hp.coprime_iff_not_dvd]
    intro hdiv
    rcases hp.dvd_mul.mp hdiv with h2 | hprod
    · have hp2 : p ∣ 2 := hp.dvd_of_dvd_pow h2
      have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hp2
      omega
    · rw [hp.prime.dvd_finset_prod_iff] at hprod
      obtain ⟨i, hi, hpi⟩ := hprod
      rw [Finset.mem_range] at hi
      rw [descFactorial_eq_prod, hp.prime.dvd_finset_prod_iff] at hpdvd
      obtain ⟨j, hj, hpj⟩ := hpdvd
      rw [Finset.mem_range] at hj
      have hpiZ : (p : ℤ) ∣ (2 * (n - i : ℤ) - 1) := by
        have hcast : ((2 * (n - i) - 1 : ℕ) : ℤ) = 2 * ((n : ℤ) - (i : ℤ)) - 1 := by omega
        rw [← hcast]
        exact Int.natCast_dvd_natCast.mpr hpi
      have hpjZ : (p : ℤ) ∣ ((n : ℤ) - (j : ℤ)) := by
        have hcast : ((n - j : ℕ) : ℤ) = (n : ℤ) - (j : ℤ) := by omega
        rw [← hcast]
        exact Int.natCast_dvd_natCast.mpr hpj
      have hdiff : (p : ℤ) ∣ (2 * (i : ℤ) - 2 * (j : ℤ) + 1) := by
        have hcomb : (p : ℤ) ∣ 2 * ((n : ℤ) - (j : ℤ)) - (2 * ((n : ℤ) - (i : ℤ)) - 1) :=
          dvd_sub (dvd_mul_of_dvd_right hpjZ 2) hpiZ
        have heq : 2 * ((n : ℤ) - (j : ℤ)) - (2 * ((n : ℤ) - (i : ℤ)) - 1) =
            2 * (i : ℤ) - 2 * (j : ℤ) + 1 := by ring
        rwa [heq] at hcomb
      set d : ℤ := 2 * (i : ℤ) - 2 * (j : ℤ) + 1
      have hd_dvd : p ∣ d.natAbs := Int.natCast_dvd.mp hdiff
      have hd_pos : 0 < d.natAbs := by
        have : d ≠ 0 := by omega
        exact Int.natAbs_pos.mpr this
      have hle : p ≤ d.natAbs := Nat.le_of_dvd hd_pos hd_dvd
      have hlt : d.natAbs ≤ 2 * k + 1 := by omega
      omega
