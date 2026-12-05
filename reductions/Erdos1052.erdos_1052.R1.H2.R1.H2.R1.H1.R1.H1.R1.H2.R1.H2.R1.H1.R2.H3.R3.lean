import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2

/-! Restrict the exponent of 2 in the thin 19423 branch with at least two repeated odd primes.
Nine binary seed factors fall below the range for repeated primes and outside the allowed
simple support. In another 37 residue classes, two binary seed factors must both repeat
and their product already exceeds the allowance. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R2.H3.R3
-- Credit: @Max-Henning-Junghans
-- The component divisor and two-source arguments come from #50854.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2_H3_R3

open OMA.R_Erdos1052_erdos_1052_R1 (sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod)

private theorem odd_multiple_factor {b d m : ℕ} (hd : m % (2 * d) = d) :
    b ^ d + 1 ∣ b ^ m + 1 := by
  have he : m = d * (2 * (m / (2 * d)) + 1) := by
    have hr := Nat.div_add_mod m (2 * d)
    rw [hd] at hr
    linarith
  have hf := Odd.nat_add_dvd_pow_add_pow (b ^ d) 1 (show Odd (2 * (m / (2*d)) + 1) from ⟨_, rfl⟩)
  rwa [one_pow, ← pow_mul, ← he] at hf

/-- Every odd divisor of the unitary sum of one prime power divides the perfect number. -/
private theorem component_divisor {n p d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hd : d.Coprime 2)
    (h : d ∣ p ^ n.factorization p + 1) : d ∣ n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hs
  apply hd.dvd_of_dvd_mul_left
  rw [← hs]
  exact (show d ∣ 1 + p ^ n.factorization p by simpa [add_comm] using h).trans
    (Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hpn, hpos.ne'⟩))

private theorem no_second_source {n p d r s : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hpr : p ≠ r) (hr : r.Prime) (hrn : r ∣ n)
    (hrsq : ¬ r^2 ∣ n) (hc : (s^2).Coprime 2) (hsr : s ∣ 1+r)
    (hssq : ¬ s^2 ∣ n) (hdiv : s ∣ p^d + 1) :
    n.factorization p % (2*d) ≠ d := by
  intro he
  obtain ⟨hpos,hprod⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hprod
  have her : n.factorization r = 1 := by
    have hle := mt (hr.pow_dvd_iff_le_factorization hpos.ne').mpr hrsq
    have hge := hr.factorization_pos_of_dvd hpos.ne' hrn
    omega
  have hds : s ∣ 1 + p ^ n.factorization p := by
    rw [add_comm]
    exact hdiv.trans (odd_multiple_factor he)
  have hs : ({p,r} : Finset ℕ) ⊆ n.primeFactors := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨Nat.mem_primeFactors.mpr ⟨hp,hpn,hpos.ne'⟩, Nat.mem_primeFactors.mpr ⟨hr,hrn,hpos.ne'⟩⟩
  have hsub := Finset.prod_dvd_prod_of_subset _ _ (fun x : ℕ => 1+x^n.factorization x) hs
  rw [Finset.prod_insert (by simpa using hpr), Finset.prod_singleton, her, pow_one, hprod] at hsub
  apply hssq
  apply hc.dvd_of_dvd_mul_left
  simpa only [pow_two] using (Nat.mul_dvd_mul hds hsr).trans hsub

private def KnownSimple (q : ℕ) : Prop :=
  q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨
    q = 607 ∨ q = 3967 ∨ q = 7933 ∨ q = 19423

/-- A residue is indexed by the initial odd multiple of its exact dyadic phase. -/
private def ExcludesSeedPhases (a : ℕ) : Prop :=
  (∀ d ∈ [656, 688, 1168, 1328, 1520, 1744, 3072, 3520, 3664], a % (2 * d) ≠ d) ∧
  (∀ d ∈ [2960, 7024, 7408, 9040, 9232, 84864, 150144, 209024, 463488,
      580992, 659328, 808832, 917888, 972672, 1150592, 1354112, 1818688, 2226352,
      2240704, 2361280, 3703184, 3936368, 4136240, 4202864, 4279472, 4548944, 4635920,
      4779920, 4856912, 7566448, 7950640, 8078704, 8451280, 8587408, 8911120, 9023440,
      9472240], a % (2 * d) ≠ d)

private theorem checkedMod {q d : ℕ} (h : 1 + npowBinRecAuto d (2 : ZMod q) = 0) :
    q ∣ 2 ^ d + 1 := by
  apply (ZMod.natCast_eq_zero_iff ..).mp
  push_cast
  have hPow (k : ℕ) : (2 : ZMod q) ^ k = npowBinRecAuto k (2 : ZMod q) := by
    induction k with
    | zero => exact (pow_zero _).trans (npowBinRec_zero _).symm
    | succ k ih => simp only [pow_succ, npowBinRecAuto, npowBinRec_succ, ih]
  rw [hPow, add_comm]
  exact h

set_option maxHeartbeats 3500000 in
theorem phaseExclusions {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (thin : ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000)
    (large : ∀ z ∈ S, 25000 ≤ z)
    (gap : ∀ q, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 49468 → KnownSimple q)
    (h48 : 48 ≤ padicValNat 2 n) (h5 : 5 ∣ n) (h223 : 223 ∣ n) :
    ExcludesSeedPhases (padicValNat 2 n) := by
  let a := padicValNat 2 n
  have n0 : n ≠ 0 := (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn).1.ne'
  have exp2 : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have n2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by rw [exp2]; exact
    (lt_of_lt_of_le (by decide : 0 < 48) h48).ne')
  have seedDivisor {q d m : ℕ} (cop : q.Coprime 2) (dvd : 2 * d ∣ 2 * m)
      (phase : m % (2 * d) = d) (cert : q ∣ 2 ^ d + 1) (hm : a % (2 * m) = m) :
      q ∣ n := by
    have hd : a % (2 * d) = d := by
      rw [← Nat.mod_mod_of_dvd a dvd, hm, phase]
    exact component_divisor hn Nat.prime_two n2 cop
      (cert.trans (odd_multiple_factor (b := 2) (by rwa [exp2])))
  have smallSimple {q : ℕ} (prime : q.Prime) (odd : q ≠ 2) (small : q < 25000) :
      ¬ q ^ 2 ∣ n := fun sq => (not_lt_of_ge (large q ((hS q).mpr ⟨prime, odd, sq⟩))) small
  have rejectSmall {q : ℕ} (prime : q.Prime) (odd : q ≠ 2)
      (unknown : ¬ KnownSimple q) (small : q < 25000) (hd : q ∣ n) : False :=
    unknown (gap q prime hd (smallSimple prime odd small) (small.trans (by norm_num : 25000 < 49468)))
  have repeatGap {q : ℕ} (prime : q.Prime) (odd : q ≠ 2) (unknown : ¬ KnownSimple q)
      (small : q < 49468) (hd : q ∣ n) : q ∈ S := by
    refine (hS q).mpr ⟨prime, odd, ?_⟩
    by_contra sq
    exact unknown (gap q prime hd sq small)
  have repeatSaturated {q r s : ℕ} (pq : q.Prime) (q2 : q ≠ 2) (qr : q ≠ r)
      (pr : r.Prime) (rn : r ∣ n) (r2 : r ≠ 2) (rl : r < 25000)
      (ps : s.Prime) (s2 : s ≠ 2) (sl : s < 25000)
      (sSquareOdd : (s^2).Coprime 2)
      (source : s ∣ 1 + r) (other : s ∣ q + 1) (qn : q ∣ n) : q ∈ S := by
    refine (hS q).mpr ⟨pq, q2, ?_⟩
    by_contra qs
    have e : n.factorization q = 1 := by
      have hle := mt (pq.pow_dvd_iff_le_factorization n0).mpr qs
      have hpos := pq.factorization_pos_of_dvd n0 qn
      exact Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge hle)) hpos
    have excluded := no_second_source (d := 1) hn pq qn qr pr rn
      (smallSimple pr r2 rl) sSquareOdd source (smallSimple ps s2 sl)
      (by simpa only [pow_one] using other)
    exact excluded (by simp [e])
  have rejectPair {q r : ℕ} (ne : q ≠ r)
      (excess : (5001 : ℚ) / 5000 < (1 + 5 / (q : ℚ)) * (1 + 5 / (r : ℚ)))
      (hq : q ∈ S) (hr : r ∈ S) : False := by
    have subset : ({q, r} : Finset ℕ) ⊆ S := by
      simp [Finset.insert_subset_iff, hq, hr]
    have subtotal : (∏ p ∈ ({q, r} : Finset ℕ), (1 + 5 / (p : ℚ))) ≤
        ∏ p ∈ S, (1 + 5 / (p : ℚ)) := by
      apply Finset.prod_le_prod_of_subset_of_one_le subset
      · intro p _; positivity
      · intro p _ _; exact le_add_of_nonneg_right (by positivity)
    rw [Finset.prod_insert (by simpa using ne), Finset.prod_singleton] at subtotal
    exact (not_lt_of_ge (subtotal.trans thin)) excess
  constructor
  · intro d member hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact rejectSmall (q := 7873) (by norm_num) (by decide) (by norm_num [KnownSimple])
        (by decide) (seedDivisor (d := 656) (m := 656) (by decide) (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 656 (2 : ZMod 7873) = 0)) hm)
    · exact rejectSmall (q := 2753) (by norm_num) (by decide) (by norm_num [KnownSimple])
        (by decide) (seedDivisor (d := 688) (m := 688) (by decide) (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 688 (2 : ZMod 2753) = 0)) hm)
    · exact rejectSmall (q := 4673) (by norm_num) (by decide) (by norm_num [KnownSimple])
        (by decide) (seedDivisor (d := 1168) (m := 1168) (by decide) (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 1168 (2 : ZMod 4673) = 0)) hm)
    · exact rejectSmall (q := 15937) (by norm_num) (by decide) (by norm_num [KnownSimple])
        (by decide) (seedDivisor (d := 1328) (m := 1328) (by decide) (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 1328 (2 : ZMod 15937) = 0)) hm)
    · exact rejectSmall (q := 12161) (by norm_num) (by decide) (by norm_num [KnownSimple])
        (by decide) (seedDivisor (d := 1520) (m := 1520) (by decide) (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 1520 (2 : ZMod 12161) = 0)) hm)
    · exact rejectSmall (q := 6977) (by norm_num) (by decide) (by norm_num [KnownSimple])
        (by decide) (seedDivisor (d := 1744) (m := 1744) (by decide) (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 1744 (2 : ZMod 6977) = 0)) hm)
    · exact rejectSmall (q := 12289) (by norm_num) (by decide) (by norm_num [KnownSimple])
        (by decide) (seedDivisor (d := 3072) (m := 3072) (by decide) (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 3072 (2 : ZMod 12289) = 0)) hm)
    · exact rejectSmall (q := 14081) (by norm_num) (by decide) (by norm_num [KnownSimple])
        (by decide) (seedDivisor (d := 3520) (m := 3520) (by decide) (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 3520 (2 : ZMod 14081) = 0)) hm)
    · exact rejectSmall (q := 14657) (by norm_num) (by decide) (by norm_num [KnownSimple])
        (by decide) (seedDivisor (d := 3664) (m := 3664) (by decide) (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 3664 (2 : ZMod 14657) = 0)) hm)
  · intro d member hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl
    · apply rejectPair (q := 35521) (r := 65537) (by decide) (by norm_num)
      ·
        exact repeatGap (q := 35521) (by norm_num) (by decide) (by norm_num [KnownSimple])
          (by decide) (seedDivisor (d := 2960) (m := 2960) (by decide : Nat.Coprime 35521 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 2960 (2 : ZMod 35521) = 0)) hm)
      ·
        exact repeatSaturated (q := 65537) (r := 5) (s := 3) (by norm_num) (by decide)
          (by decide) (by norm_num) h5 (by decide) (by decide) (by norm_num) (by decide) (by decide)
          (by decide) (by decide) (by decide) (seedDivisor (d := 16) (m := 2960) (by decide : Nat.Coprime 65537 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 16 (2 : ZMod 65537) = 0)) hm)
    · apply rejectPair (q := 28097) (r := 65537) (by decide) (by norm_num)
      ·
        exact repeatGap (q := 28097) (by norm_num) (by decide) (by norm_num [KnownSimple])
          (by decide) (seedDivisor (d := 7024) (m := 7024) (by decide : Nat.Coprime 28097 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 7024 (2 : ZMod 28097) = 0)) hm)
      ·
        exact repeatSaturated (q := 65537) (r := 5) (s := 3) (by norm_num) (by decide)
          (by decide) (by norm_num) h5 (by decide) (by decide) (by norm_num) (by decide) (by decide)
          (by decide) (by decide) (by decide) (seedDivisor (d := 16) (m := 7024) (by decide : Nat.Coprime 65537 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 16 (2 : ZMod 65537) = 0)) hm)
    · apply rejectPair (q := 29633) (r := 65537) (by decide) (by norm_num)
      ·
        exact repeatGap (q := 29633) (by norm_num) (by decide) (by norm_num [KnownSimple])
          (by decide) (seedDivisor (d := 7408) (m := 7408) (by decide : Nat.Coprime 29633 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 7408 (2 : ZMod 29633) = 0)) hm)
      ·
        exact repeatSaturated (q := 65537) (r := 5) (s := 3) (by norm_num) (by decide)
          (by decide) (by norm_num) h5 (by decide) (by decide) (by norm_num) (by decide) (by decide)
          (by decide) (by decide) (by decide) (seedDivisor (d := 16) (m := 7408) (by decide : Nat.Coprime 65537 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 16 (2 : ZMod 65537) = 0)) hm)
    · apply rejectPair (q := 36161) (r := 65537) (by decide) (by norm_num)
      ·
        exact repeatGap (q := 36161) (by norm_num) (by decide) (by norm_num [KnownSimple])
          (by decide) (seedDivisor (d := 9040) (m := 9040) (by decide : Nat.Coprime 36161 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 9040 (2 : ZMod 36161) = 0)) hm)
      ·
        exact repeatSaturated (q := 65537) (r := 5) (s := 3) (by norm_num) (by decide)
          (by decide) (by norm_num) h5 (by decide) (by decide) (by norm_num) (by decide) (by decide)
          (by decide) (by decide) (by decide) (seedDivisor (d := 16) (m := 9040) (by decide : Nat.Coprime 65537 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 16 (2 : ZMod 65537) = 0)) hm)
    · apply rejectPair (q := 36929) (r := 65537) (by decide) (by norm_num)
      ·
        exact repeatGap (q := 36929) (by norm_num) (by decide) (by norm_num [KnownSimple])
          (by decide) (seedDivisor (d := 9232) (m := 9232) (by decide : Nat.Coprime 36929 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 9232 (2 : ZMod 36929) = 0)) hm)
      ·
        exact repeatSaturated (q := 65537) (r := 5) (s := 3) (by norm_num) (by decide)
          (by decide) (by norm_num) h5 (by decide) (by decide) (by norm_num) (by decide) (by decide)
          (by decide) (by decide) (by decide) (seedDivisor (d := 16) (m := 9232) (by decide : Nat.Coprime 65537 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 16 (2 : ZMod 65537) = 0)) hm)
    · apply rejectPair (q := 26113) (r := 113153) (by decide) (by norm_num)
      ·
        exact repeatGap (q := 26113) (by norm_num) (by decide) (by norm_num [KnownSimple])
          (by decide) (seedDivisor (d := 6528) (m := 84864) (by decide : Nat.Coprime 26113 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 6528 (2 : ZMod 26113) = 0)) hm)
      ·
        exact repeatSaturated (q := 113153) (r := 5) (s := 3) (by norm_num) (by decide)
          (by decide) (by norm_num) h5 (by decide) (by decide) (by norm_num) (by decide) (by decide)
          (by decide) (by decide) (by decide) (seedDivisor (d := 28288) (m := 84864) (by decide : Nat.Coprime 113153 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 28288 (2 : ZMod 113153) = 0)) hm)
    · apply rejectPair (q := 26113) (r := 70657) (by decide) (by norm_num)
      ·
        exact repeatGap (q := 26113) (by norm_num) (by decide) (by norm_num [KnownSimple])
          (by decide) (seedDivisor (d := 6528) (m := 150144) (by decide : Nat.Coprime 26113 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 6528 (2 : ZMod 26113) = 0)) hm)
      ·
        exact repeatSaturated (q := 70657) (r := 223) (s := 7) (by norm_num) (by decide)
          (by decide) (by norm_num) h223 (by decide) (by decide) (by norm_num) (by decide) (by decide)
          (by decide) (by decide) (by decide) (seedDivisor (d := 2944) (m := 150144) (by decide : Nat.Coprime 70657 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 2944 (2 : ZMod 70657) = 0)) hm)
    · apply rejectPair (q := 36353) (r := 70657) (by decide) (by norm_num)
      ·
        exact repeatGap (q := 36353) (by norm_num) (by decide) (by norm_num [KnownSimple])
          (by decide) (seedDivisor (d := 9088) (m := 209024) (by decide : Nat.Coprime 36353 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 9088 (2 : ZMod 36353) = 0)) hm)
      ·
        exact repeatSaturated (q := 70657) (r := 223) (s := 7) (by norm_num) (by decide)
          (by decide) (by norm_num) h223 (by decide) (by decide) (by norm_num) (by decide) (by decide)
          (by decide) (by decide) (by decide) (seedDivisor (d := 2944) (m := 209024) (by decide : Nat.Coprime 70657 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 2944 (2 : ZMod 70657) = 0)) hm)
    · apply rejectPair (q := 26113) (r := 36353) (by decide) (by norm_num)
      ·
        exact repeatGap (q := 26113) (by norm_num) (by decide) (by norm_num [KnownSimple])
          (by decide) (seedDivisor (d := 6528) (m := 463488) (by decide : Nat.Coprime 26113 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 6528 (2 : ZMod 26113) = 0)) hm)
      ·
        exact repeatGap (q := 36353) (by norm_num) (by decide) (by norm_num [KnownSimple])
          (by decide) (seedDivisor (d := 9088) (m := 463488) (by decide : Nat.Coprime 36353 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 9088 (2 : ZMod 36353) = 0)) hm)
    · apply rejectPair (q := 26113) (r := 45569) (by decide) (by norm_num)
      ·
        exact repeatGap (q := 26113) (by norm_num) (by decide) (by norm_num [KnownSimple])
          (by decide) (seedDivisor (d := 6528) (m := 580992) (by decide : Nat.Coprime 26113 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 6528 (2 : ZMod 26113) = 0)) hm)
      ·
        exact repeatGap (q := 45569) (by norm_num) (by decide) (by norm_num [KnownSimple])
          (by decide) (seedDivisor (d := 11392) (m := 580992) (by decide : Nat.Coprime 45569 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 11392 (2 : ZMod 45569) = 0)) hm)
    · apply rejectPair (q := 26113) (r := 51713) (by decide) (by norm_num)
      ·
        exact repeatGap (q := 26113) (by norm_num) (by decide) (by norm_num [KnownSimple])
          (by decide) (seedDivisor (d := 6528) (m := 659328) (by decide : Nat.Coprime 26113 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 6528 (2 : ZMod 26113) = 0)) hm)
      ·
        exact repeatSaturated (q := 51713) (r := 5) (s := 3) (by norm_num) (by decide)
          (by decide) (by norm_num) h5 (by decide) (by decide) (by norm_num) (by decide) (by decide)
          (by decide) (by decide) (by decide) (seedDivisor (d := 12928) (m := 659328) (by decide : Nat.Coprime 51713 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 12928 (2 : ZMod 51713) = 0)) hm)
    · apply rejectPair (q := 36353) (r := 45569) (by decide) (by norm_num)
      ·
        exact repeatGap (q := 36353) (by norm_num) (by decide) (by norm_num [KnownSimple])
          (by decide) (seedDivisor (d := 9088) (m := 808832) (by decide : Nat.Coprime 36353 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 9088 (2 : ZMod 36353) = 0)) hm)
      ·
        exact repeatGap (q := 45569) (by norm_num) (by decide) (by norm_num [KnownSimple])
          (by decide) (seedDivisor (d := 11392) (m := 808832) (by decide : Nat.Coprime 45569 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 11392 (2 : ZMod 45569) = 0)) hm)
    · apply rejectPair (q := 36353) (r := 51713) (by decide) (by norm_num)
      ·
        exact repeatGap (q := 36353) (by norm_num) (by decide) (by norm_num [KnownSimple])
          (by decide) (seedDivisor (d := 9088) (m := 917888) (by decide : Nat.Coprime 36353 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 9088 (2 : ZMod 36353) = 0)) hm)
      ·
        exact repeatSaturated (q := 51713) (r := 5) (s := 3) (by norm_num) (by decide)
          (by decide) (by norm_num) h5 (by decide) (by decide) (by norm_num) (by decide) (by decide)
          (by decide) (by decide) (by decide) (seedDivisor (d := 12928) (m := 917888) (by decide : Nat.Coprime 51713 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 12928 (2 : ZMod 51713) = 0)) hm)
    · apply rejectPair (q := 26113) (r := 76289) (by decide) (by norm_num)
      ·
        exact repeatGap (q := 26113) (by norm_num) (by decide) (by norm_num [KnownSimple])
          (by decide) (seedDivisor (d := 6528) (m := 972672) (by decide : Nat.Coprime 26113 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 6528 (2 : ZMod 26113) = 0)) hm)
      ·
        exact repeatSaturated (q := 76289) (r := 5) (s := 3) (by norm_num) (by decide)
          (by decide) (by norm_num) h5 (by decide) (by decide) (by norm_num) (by decide) (by decide)
          (by decide) (by decide) (by decide) (seedDivisor (d := 19072) (m := 972672) (by decide : Nat.Coprime 76289 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 19072 (2 : ZMod 76289) = 0)) hm)
    · apply rejectPair (q := 45569) (r := 51713) (by decide) (by norm_num)
      ·
        exact repeatGap (q := 45569) (by norm_num) (by decide) (by norm_num [KnownSimple])
          (by decide) (seedDivisor (d := 11392) (m := 1150592) (by decide : Nat.Coprime 45569 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 11392 (2 : ZMod 45569) = 0)) hm)
      ·
        exact repeatSaturated (q := 51713) (r := 5) (s := 3) (by norm_num) (by decide)
          (by decide) (by norm_num) h5 (by decide) (by decide) (by norm_num) (by decide) (by decide)
          (by decide) (by decide) (by decide) (seedDivisor (d := 12928) (m := 1150592) (by decide : Nat.Coprime 51713 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 12928 (2 : ZMod 51713) = 0)) hm)
    · apply rejectPair (q := 36353) (r := 76289) (by decide) (by norm_num)
      ·
        exact repeatGap (q := 36353) (by norm_num) (by decide) (by norm_num [KnownSimple])
          (by decide) (seedDivisor (d := 9088) (m := 1354112) (by decide : Nat.Coprime 36353 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 9088 (2 : ZMod 36353) = 0)) hm)
      ·
        exact repeatSaturated (q := 76289) (r := 5) (s := 3) (by norm_num) (by decide)
          (by decide) (by norm_num) h5 (by decide) (by decide) (by norm_num) (by decide) (by decide)
          (by decide) (by decide) (by decide) (seedDivisor (d := 19072) (m := 1354112) (by decide : Nat.Coprime 76289 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 19072 (2 : ZMod 76289) = 0)) hm)
    · apply rejectPair (q := 40193) (r := 46337) (by decide) (by norm_num)
      ·
        exact repeatGap (q := 40193) (by norm_num) (by decide) (by norm_num [KnownSimple])
          (by decide) (seedDivisor (d := 10048) (m := 1818688) (by decide : Nat.Coprime 40193 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 10048 (2 : ZMod 40193) = 0)) hm)
      ·
        exact repeatGap (q := 46337) (by norm_num) (by decide) (by norm_num [KnownSimple])
          (by decide) (seedDivisor (d := 11584) (m := 1818688) (by decide : Nat.Coprime 46337 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 11584 (2 : ZMod 46337) = 0)) hm)
    · apply rejectPair (q := 44417) (r := 51329) (by decide) (by norm_num)
      ·
        exact repeatGap (q := 44417) (by norm_num) (by decide) (by norm_num [KnownSimple])
          (by decide) (seedDivisor (d := 5552) (m := 2226352) (by decide : Nat.Coprime 44417 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 5552 (2 : ZMod 44417) = 0)) hm)
      ·
        exact repeatSaturated (q := 51329) (r := 5) (s := 3) (by norm_num) (by decide)
          (by decide) (by norm_num) h5 (by decide) (by decide) (by norm_num) (by decide) (by decide)
          (by decide) (by decide) (by decide) (seedDivisor (d := 6416) (m := 2226352) (by decide : Nat.Coprime 51329 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 6416 (2 : ZMod 51329) = 0)) hm)
    · apply rejectPair (q := 40193) (r := 57089) (by decide) (by norm_num)
      ·
        exact repeatGap (q := 40193) (by norm_num) (by decide) (by norm_num [KnownSimple])
          (by decide) (seedDivisor (d := 10048) (m := 2240704) (by decide : Nat.Coprime 40193 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 10048 (2 : ZMod 40193) = 0)) hm)
      ·
        exact repeatSaturated (q := 57089) (r := 5) (s := 3) (by norm_num) (by decide)
          (by decide) (by norm_num) h5 (by decide) (by decide) (by norm_num) (by decide) (by decide)
          (by decide) (by decide) (by decide) (seedDivisor (d := 14272) (m := 2240704) (by decide : Nat.Coprime 57089 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 14272 (2 : ZMod 57089) = 0)) hm)
    · apply rejectPair (q := 40193) (r := 60161) (by decide) (by norm_num)
      ·
        exact repeatGap (q := 40193) (by norm_num) (by decide) (by norm_num [KnownSimple])
          (by decide) (seedDivisor (d := 10048) (m := 2361280) (by decide : Nat.Coprime 40193 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 10048 (2 : ZMod 40193) = 0)) hm)
      ·
        exact repeatSaturated (q := 60161) (r := 5) (s := 3) (by norm_num) (by decide)
          (by decide) (by norm_num) h5 (by decide) (by decide) (by norm_num) (by decide) (by decide)
          (by decide) (by decide) (by decide) (seedDivisor (d := 15040) (m := 2361280) (by decide : Nat.Coprime 60161 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 15040 (2 : ZMod 60161) = 0)) hm)
    · apply rejectPair (q := 42689) (r := 44417) (by decide) (by norm_num)
      ·
        exact repeatGap (q := 42689) (by norm_num) (by decide) (by norm_num [KnownSimple])
          (by decide) (seedDivisor (d := 10672) (m := 3703184) (by decide : Nat.Coprime 42689 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 10672 (2 : ZMod 42689) = 0)) hm)
      ·
        exact repeatGap (q := 44417) (by norm_num) (by decide) (by norm_num [KnownSimple])
          (by decide) (seedDivisor (d := 5552) (m := 3703184) (by decide : Nat.Coprime 44417 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 5552 (2 : ZMod 44417) = 0)) hm)
    · apply rejectPair (q := 44417) (r := 45377) (by decide) (by norm_num)
      ·
        exact repeatGap (q := 44417) (by norm_num) (by decide) (by norm_num [KnownSimple])
          (by decide) (seedDivisor (d := 5552) (m := 3936368) (by decide : Nat.Coprime 44417 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 5552 (2 : ZMod 44417) = 0)) hm)
      ·
        exact repeatGap (q := 45377) (by norm_num) (by decide) (by norm_num [KnownSimple])
          (by decide) (seedDivisor (d := 11344) (m := 3936368) (by decide : Nat.Coprime 45377 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 11344 (2 : ZMod 45377) = 0)) hm)
    · apply rejectPair (q := 44417) (r := 47681) (by decide) (by norm_num)
      ·
        exact repeatGap (q := 44417) (by norm_num) (by decide) (by norm_num [KnownSimple])
          (by decide) (seedDivisor (d := 5552) (m := 4136240) (by decide : Nat.Coprime 44417 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 5552 (2 : ZMod 44417) = 0)) hm)
      ·
        exact repeatGap (q := 47681) (by norm_num) (by decide) (by norm_num [KnownSimple])
          (by decide) (seedDivisor (d := 11920) (m := 4136240) (by decide : Nat.Coprime 47681 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 11920 (2 : ZMod 47681) = 0)) hm)
    · apply rejectPair (q := 44417) (r := 48449) (by decide) (by norm_num)
      ·
        exact repeatGap (q := 44417) (by norm_num) (by decide) (by norm_num [KnownSimple])
          (by decide) (seedDivisor (d := 5552) (m := 4202864) (by decide : Nat.Coprime 44417 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 5552 (2 : ZMod 44417) = 0)) hm)
      ·
        exact repeatGap (q := 48449) (by norm_num) (by decide) (by norm_num [KnownSimple])
          (by decide) (seedDivisor (d := 12112) (m := 4202864) (by decide : Nat.Coprime 48449 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 12112 (2 : ZMod 48449) = 0)) hm)
    · apply rejectPair (q := 42689) (r := 51329) (by decide) (by norm_num)
      ·
        exact repeatGap (q := 42689) (by norm_num) (by decide) (by norm_num [KnownSimple])
          (by decide) (seedDivisor (d := 10672) (m := 4279472) (by decide : Nat.Coprime 42689 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 10672 (2 : ZMod 42689) = 0)) hm)
      ·
        exact repeatSaturated (q := 51329) (r := 5) (s := 3) (by norm_num) (by decide)
          (by decide) (by norm_num) h5 (by decide) (by decide) (by norm_num) (by decide) (by decide)
          (by decide) (by decide) (by decide) (seedDivisor (d := 6416) (m := 4279472) (by decide : Nat.Coprime 51329 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 6416 (2 : ZMod 51329) = 0)) hm)
    · apply rejectPair (q := 45377) (r := 51329) (by decide) (by norm_num)
      ·
        exact repeatGap (q := 45377) (by norm_num) (by decide) (by norm_num [KnownSimple])
          (by decide) (seedDivisor (d := 11344) (m := 4548944) (by decide : Nat.Coprime 45377 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 11344 (2 : ZMod 45377) = 0)) hm)
      ·
        exact repeatSaturated (q := 51329) (r := 5) (s := 3) (by norm_num) (by decide)
          (by decide) (by norm_num) h5 (by decide) (by decide) (by norm_num) (by decide) (by decide)
          (by decide) (by decide) (by decide) (seedDivisor (d := 6416) (m := 4548944) (by decide : Nat.Coprime 51329 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 6416 (2 : ZMod 51329) = 0)) hm)
    · apply rejectPair (q := 44417) (r := 53441) (by decide) (by norm_num)
      ·
        exact repeatGap (q := 44417) (by norm_num) (by decide) (by norm_num [KnownSimple])
          (by decide) (seedDivisor (d := 5552) (m := 4635920) (by decide : Nat.Coprime 44417 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 5552 (2 : ZMod 44417) = 0)) hm)
      ·
        exact repeatSaturated (q := 53441) (r := 5) (s := 3) (by norm_num) (by decide)
          (by decide) (by norm_num) h5 (by decide) (by decide) (by norm_num) (by decide) (by decide)
          (by decide) (by decide) (by decide) (seedDivisor (d := 13360) (m := 4635920) (by decide : Nat.Coprime 53441 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 13360 (2 : ZMod 53441) = 0)) hm)
    · apply rejectPair (q := 47681) (r := 51329) (by decide) (by norm_num)
      ·
        exact repeatGap (q := 47681) (by norm_num) (by decide) (by norm_num [KnownSimple])
          (by decide) (seedDivisor (d := 11920) (m := 4779920) (by decide : Nat.Coprime 47681 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 11920 (2 : ZMod 47681) = 0)) hm)
      ·
        exact repeatSaturated (q := 51329) (r := 5) (s := 3) (by norm_num) (by decide)
          (by decide) (by norm_num) h5 (by decide) (by decide) (by norm_num) (by decide) (by decide)
          (by decide) (by decide) (by decide) (seedDivisor (d := 6416) (m := 4779920) (by decide : Nat.Coprime 51329 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 6416 (2 : ZMod 51329) = 0)) hm)
    · apply rejectPair (q := 48449) (r := 51329) (by decide) (by norm_num)
      ·
        exact repeatGap (q := 48449) (by norm_num) (by decide) (by norm_num [KnownSimple])
          (by decide) (seedDivisor (d := 12112) (m := 4856912) (by decide : Nat.Coprime 48449 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 12112 (2 : ZMod 48449) = 0)) hm)
      ·
        exact repeatSaturated (q := 51329) (r := 5) (s := 3) (by norm_num) (by decide)
          (by decide) (by norm_num) h5 (by decide) (by decide) (by norm_num) (by decide) (by decide)
          (by decide) (by decide) (by decide) (seedDivisor (d := 6416) (m := 4856912) (by decide : Nat.Coprime 51329 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 6416 (2 : ZMod 51329) = 0)) hm)
    · apply rejectPair (q := 42689) (r := 45377) (by decide) (by norm_num)
      ·
        exact repeatGap (q := 42689) (by norm_num) (by decide) (by norm_num [KnownSimple])
          (by decide) (seedDivisor (d := 10672) (m := 7566448) (by decide : Nat.Coprime 42689 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 10672 (2 : ZMod 42689) = 0)) hm)
      ·
        exact repeatGap (q := 45377) (by norm_num) (by decide) (by norm_num [KnownSimple])
          (by decide) (seedDivisor (d := 11344) (m := 7566448) (by decide : Nat.Coprime 45377 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 11344 (2 : ZMod 45377) = 0)) hm)
    · apply rejectPair (q := 42689) (r := 47681) (by decide) (by norm_num)
      ·
        exact repeatGap (q := 42689) (by norm_num) (by decide) (by norm_num [KnownSimple])
          (by decide) (seedDivisor (d := 10672) (m := 7950640) (by decide : Nat.Coprime 42689 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 10672 (2 : ZMod 42689) = 0)) hm)
      ·
        exact repeatGap (q := 47681) (by norm_num) (by decide) (by norm_num [KnownSimple])
          (by decide) (seedDivisor (d := 11920) (m := 7950640) (by decide : Nat.Coprime 47681 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 11920 (2 : ZMod 47681) = 0)) hm)
    · apply rejectPair (q := 42689) (r := 48449) (by decide) (by norm_num)
      ·
        exact repeatGap (q := 42689) (by norm_num) (by decide) (by norm_num [KnownSimple])
          (by decide) (seedDivisor (d := 10672) (m := 8078704) (by decide : Nat.Coprime 42689 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 10672 (2 : ZMod 42689) = 0)) hm)
      ·
        exact repeatGap (q := 48449) (by norm_num) (by decide) (by norm_num [KnownSimple])
          (by decide) (seedDivisor (d := 12112) (m := 8078704) (by decide : Nat.Coprime 48449 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 12112 (2 : ZMod 48449) = 0)) hm)
    · apply rejectPair (q := 45377) (r := 47681) (by decide) (by norm_num)
      ·
        exact repeatGap (q := 45377) (by norm_num) (by decide) (by norm_num [KnownSimple])
          (by decide) (seedDivisor (d := 11344) (m := 8451280) (by decide : Nat.Coprime 45377 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 11344 (2 : ZMod 45377) = 0)) hm)
      ·
        exact repeatGap (q := 47681) (by norm_num) (by decide) (by norm_num [KnownSimple])
          (by decide) (seedDivisor (d := 11920) (m := 8451280) (by decide : Nat.Coprime 47681 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 11920 (2 : ZMod 47681) = 0)) hm)
    · apply rejectPair (q := 45377) (r := 48449) (by decide) (by norm_num)
      ·
        exact repeatGap (q := 45377) (by norm_num) (by decide) (by norm_num [KnownSimple])
          (by decide) (seedDivisor (d := 11344) (m := 8587408) (by decide : Nat.Coprime 45377 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 11344 (2 : ZMod 45377) = 0)) hm)
      ·
        exact repeatGap (q := 48449) (by norm_num) (by decide) (by norm_num [KnownSimple])
          (by decide) (seedDivisor (d := 12112) (m := 8587408) (by decide : Nat.Coprime 48449 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 12112 (2 : ZMod 48449) = 0)) hm)
    · apply rejectPair (q := 42689) (r := 53441) (by decide) (by norm_num)
      ·
        exact repeatGap (q := 42689) (by norm_num) (by decide) (by norm_num [KnownSimple])
          (by decide) (seedDivisor (d := 10672) (m := 8911120) (by decide : Nat.Coprime 42689 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 10672 (2 : ZMod 42689) = 0)) hm)
      ·
        exact repeatSaturated (q := 53441) (r := 5) (s := 3) (by norm_num) (by decide)
          (by decide) (by norm_num) h5 (by decide) (by decide) (by norm_num) (by decide) (by decide)
          (by decide) (by decide) (by decide) (seedDivisor (d := 13360) (m := 8911120) (by decide : Nat.Coprime 53441 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 13360 (2 : ZMod 53441) = 0)) hm)
    · apply rejectPair (q := 47681) (r := 48449) (by decide) (by norm_num)
      ·
        exact repeatGap (q := 47681) (by norm_num) (by decide) (by norm_num [KnownSimple])
          (by decide) (seedDivisor (d := 11920) (m := 9023440) (by decide : Nat.Coprime 47681 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 11920 (2 : ZMod 47681) = 0)) hm)
      ·
        exact repeatGap (q := 48449) (by norm_num) (by decide) (by norm_num [KnownSimple])
          (by decide) (seedDivisor (d := 12112) (m := 9023440) (by decide : Nat.Coprime 48449 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 12112 (2 : ZMod 48449) = 0)) hm)
    · apply rejectPair (q := 45377) (r := 53441) (by decide) (by norm_num)
      ·
        exact repeatGap (q := 45377) (by norm_num) (by decide) (by norm_num [KnownSimple])
          (by decide) (seedDivisor (d := 11344) (m := 9472240) (by decide : Nat.Coprime 45377 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 11344 (2 : ZMod 45377) = 0)) hm)
      ·
        exact repeatSaturated (q := 53441) (r := 5) (s := 3) (by norm_num) (by decide)
          (by decide) (by norm_num) h5 (by decide) (by decide) (by norm_num) (by decide) (by decide)
          (by decide) (by decide) (by decide) (seedDivisor (d := 13360) (m := 9472240) (by decide : Nat.Coprime 53441 2)
          (by decide) (by decide)
          (checkedMod (by decide : 1 + npowBinRecAuto 13360 (2 : ZMod 53441) = 0)) hm)

private theorem binary_cases {a : ℕ} (h16 : 16 ∣ a) (h32 : a % 64 ≠ 32) :
    a % 32 = 16 ∨ 64 ∣ a := by omega

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 49468 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 7933 ∨ q = 19423) →
    (∀ d ∈ ({48, 112, 192, 272, 496, 832, 896, 1152, 1472, 1920, 1984, 2432, 3328} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    2 ≤ S.card → ((∀ d ∈ [656, 688, 1168, 1328, 1520, 1744, 3072, 3520, 3664], padicValNat 2 n % (2 * d) ≠ d) ∧
  (∀ d ∈ [2960, 7024, 7408, 9040, 9232, 84864, 150144, 209024, 463488,
      580992, 659328, 808832, 917888, 972672, 1150592, 1354112, 1818688, 2226352,
      2240704, 2361280, 3703184, 3936368, 4136240, 4202864, 4279472, 4548944, 4635920,
      4779920, 4856912, 7566448, 7950640, 8078704, 8451280, 8587408, 8911120, 9023440,
      9472240], padicValNat 2 n % (2 * d) ≠ d)) →
    padicValNat 2 n % 32 = 16 →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 49468 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 7933 ∨ q = 19423) →
    (∀ d ∈ ({48, 112, 192, 272, 496, 832, 896, 1152, 1472, 1920, 1984, 2432, 3328} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    2 ≤ S.card → ((∀ d ∈ [656, 688, 1168, 1328, 1520, 1744, 3072, 3520, 3664], padicValNat 2 n % (2 * d) ≠ d) ∧
  (∀ d ∈ [2960, 7024, 7408, 9040, 9232, 84864, 150144, 209024, 463488,
      580992, 659328, 808832, 917888, 972672, 1150592, 1354112, 1818688, 2226352,
      2240704, 2361280, 3703184, 3936368, 4136240, 4202864, 4279472, 4548944, 4635920,
      4779920, 4856912, 7566448, 7950640, 8078704, 8451280, 8587408, 8911120, 9023440,
      9472240], padicValNat 2 n % (2 * d) ≠ d)) →
    64 ∣ padicValNat 2 n →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2.H3 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hnSq S hS admissible rate h4 h3 h5 h7 h19 hres h16 h64 h31 h223
    h607 h3967 h48 thin large h8191 h7933 h19423 gap old _hqr card
  have more := phaseExclusions hn hS thin large gap h48 h5 h223
  rcases binary_cases h16 h64 with phase | phase
  · exact (hA n hn hnSq S hS admissible rate h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607
      h3967 h48 thin large h8191 h7933 h19423 gap old card more phase).trans (le_max_left A B)
  · exact (hB n hn hnSq S hS admissible rate h4 h3 h5 h7 h19 hres h16 h64 h31 h223 h607
      h3967 h48 thin large h8191 h7933 h19423 gap old card more phase).trans (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2_H3_R3
