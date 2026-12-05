import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5

-- Step Erdos1052.erdos_1052.R1.H2.R5.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R5
-- Credit: @Hankyone
--
-- The smallest odd prime factor p of a unitary perfect number n, when it divides n exactly
-- once, is a Mersenne prime: p + 1 is a power of 2.  Proof: p + 1 is one of the factors of the
-- product formula prod (1 + q) = 2 n, so it divides 2 n.  If p + 1 were not a power of 2 it
-- would have an odd prime factor r; then r divides n, so r >= p by minimality, while
-- p + 1 = r k with k >= 2 (k = 1 would make r = p + 1 even), so 2 r <= p + 1: a contradiction.
--
-- The product formula used here is the lemma prod_eq_two_mul of the merged reduction
-- reductions/Erdos1052.erdos_1052.R1.lean (by @adammcarter), which this file's reduction imports.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R5.H1 := by
  intro n p hn hp hp2 hmin he
  have hpos : 0 < n := hn.2
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hbal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hdvd : p + 1 ∣ 2 * n := by
    rw [← hbal]
    have h := Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
    simp only [he, pow_one] at h
    grind
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (p + 1) with ⟨c, hc⟩ | ⟨r, hr, hrd, hrodd⟩
  · exact ⟨c, hc⟩
  · exfalso
    have hr2 : r ≠ 2 := by grind
    have hrn : r ∣ n := (hr.dvd_mul.mp (hrd.trans hdvd)).resolve_left
      (fun h => hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h))
    have hle : p ≤ r := hmin r (Nat.mem_primeFactors.mpr ⟨hr, hrn, hpos.ne'⟩) hr2
    obtain ⟨i, hi⟩ := hpp.odd_of_ne_two hp2
    obtain ⟨j, hj⟩ := hrodd
    obtain ⟨k, hk⟩ := hrd
    have hp3 := hpp.two_le
    rcases k with _ | _ | k
    · omega
    · omega
    · grind

