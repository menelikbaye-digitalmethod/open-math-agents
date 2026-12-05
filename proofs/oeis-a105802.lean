import OMAStatements.S_oeis_a105802

-- Credit: @agchua
-- Count the distinct Fibonacci values at the divisors of 60 using the Fibonacci gcd identity.
open OMA.S_oeis_a105802 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a105802.main) := by
  intro H
  have hS : {d : ℕ | d ∣ Nat.fib 60 ∧ ∃ j, Nat.fib j = d} =
      ↑((Nat.divisors 60).image Nat.fib) := by
    ext d
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, Nat.mem_divisors]
    constructor
    · rintro ⟨hd, j, rfl⟩
      refine ⟨j, ⟨?_, by decide⟩, rfl⟩
      by_cases hj : j ≤ 2
      · interval_cases j <;> first | decide | (exfalso; norm_num at hd)
      have he : Nat.fib (j.gcd 60) = Nat.fib j := by rw [Nat.fib_gcd, Nat.gcd_eq_left hd]
      have hg : 2 ≤ j.gcd 60 := by
        by_contra! hs
        exact ((Nat.fib_lt_fib (by decide)).2 (show 2 < j by omega)).not_ge
          (he ▸ Nat.fib_mono hs.le)
      rw [← Nat.fib_strictMonoOn.injOn hg (show 2 ≤ j by omega) he]
      exact Nat.gcd_dvd_right j 60
    · rintro ⟨j, ⟨hj, _⟩, rfl⟩
      exact ⟨Nat.fib_dvd j 60 hj, j, rfl⟩
  have hc : c 60 = 11 := by
    rw [c, hS, Set.ncard_coe_finset, Nat.fib_eq_fastFib]
    decide
  have hle : a 11 ≤ 60 := Nat.sInf_le ⟨by norm_num, hc⟩
  have h5 := H.1 5 (by norm_num)
  rw [show (5 : ℕ) - 2 = 3 from rfl, Nat.nth_prime_three_eq_seven] at h5
  norm_num at h5
  omega
