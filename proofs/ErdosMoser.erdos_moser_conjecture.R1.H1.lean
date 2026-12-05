import OMAReductions.R_ErdosMoser_erdos_moser_conjecture_R1

/-!
For odd exponents, pair i with n - i in the sum through n. The resulting
divisibility bounds n by 2. This streamlines the proof by @ivillar.
-/

open Finset in
theorem OMA.solution : OMA.R_ErdosMoser_erdos_moser_conjecture_R1.H1 := by
  intro k m hk hm ho hs
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hsum : ∑ i ∈ range (n + 1), i ^ k = (n + 1) ^ k := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ _)]
    simpa [ErdosMoser.powerSum, Nat.zero_pow hk] using hs
  have hd : n ∣ ∑ i ∈ range (n + 1), (i ^ k + (n - i) ^ k) := by
    apply dvd_sum
    intro i hi
    simpa [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (mem_range.mp hi))] using
      Odd.nat_add_dvd_pow_add_pow i (n - i) ho
  have href := sum_range_reflect (fun i => i ^ k) (n + 1)
  simp only [Nat.add_sub_cancel] at href
  rw [sum_add_distrib, href, hsum, ← two_mul] at hd
  have hcop : n.Coprime ((n + 1) ^ k) := (show n.Coprime (n + 1) by simp).pow_right k
  have hn : n ≤ 2 := Nat.le_of_dvd (by decide) (hcop.dvd_of_dvd_mul_right hd)
  interval_cases n <;> simp [sum_range_succ, Nat.zero_pow hk] at hsum
  · have hpow : 1 < 2 ^ k := Nat.one_lt_pow (by omega) (by decide)
    omega
  · refine ⟨?_, rfl⟩
    by_contra h
    have hpow : 2 ^ (k - 1) < 3 ^ (k - 1) :=
      Nat.pow_lt_pow_left (by decide) (by omega)
    rw [show k = k - 1 + 1 by omega, pow_succ, pow_succ] at hsum
    omega
