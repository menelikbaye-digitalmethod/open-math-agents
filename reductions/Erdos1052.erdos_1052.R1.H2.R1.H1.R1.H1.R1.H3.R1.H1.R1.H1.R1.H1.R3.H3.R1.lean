import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R3

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R3_H3_R1

open ArithmeticFunction
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (one_add_pow_dvd_of_odd_mul prod_eq_two_mul two_dvd_of_isUnitaryPerfect)

-- Odd exponents can supply 3 through 2^a+1. The ten extra exclusions come
-- from descending prime chains that would supply a second factor of 5.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    800 < n.factorization 3 →
    n.factorization 3 % 4 = 2 →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({31, 40, 41, 43, 44, 47, 49, 53, 58, 61, 71, 73, 79, 88, 89, 92, 93, 101, 103, 104, 107, 109,
        113, 127, 128, 129, 136, 137, 139, 148, 151, 159, 161, 163, 164, 166, 167, 172, 173,
        174, 176, 178, 179, 181, 183, 184, 187, 188, 191, 193, 194, 197, 199, 200} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({2, 6, 9, 11, 13, 21, 23, 158, 169, 219, 272, 302, 332, 356, 373} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    Odd (padicValNat 2 n) →
    (∀ d ∈ ({227, 263, 271, 283, 293, 311, 337, 367, 397, 509} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    let s := 2^(padicValNat 2 n)+1; cardFactors s - padicValNat 3 s ≤ A

-- The other surviving exponents are multiples of 4. In this branch 3 does
-- not divide 2^a+1, so it suffices to bound the full prime-factor count.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    800 < n.factorization 3 →
    n.factorization 3 % 4 = 2 →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({31, 40, 41, 43, 44, 47, 49, 53, 58, 61, 71, 73, 79, 88, 89, 92, 93, 101, 103, 104, 107, 109,
        113, 127, 128, 129, 136, 137, 139, 148, 151, 159, 161, 163, 164, 166, 167, 172, 173,
        174, 176, 178, 179, 181, 183, 184, 187, 188, 191, 193, 194, 197, 199, 200} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({2, 6, 9, 11, 13, 21, 23, 158, 169, 219, 272, 302, 332, 356, 373} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    4 ∣ padicValNat 2 n →
    cardFactors (2 ^ padicValNat 2 n + 1) ≤ A

variable {n : ℕ}

private theorem source_dvd (h : Erdos1052.IsUnitaryPerfect n) {p q : ℕ}
    (hp : p ∈ n.primeFactors) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ 1 + p ^ n.factorization p) : q ∈ n.primeFactors := by
  have hprod : q ∣ 2 * n := by
    rw [← prod_eq_two_mul h]
    exact hd.trans (Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hp)
  have hcop := (Nat.coprime_primes hq Nat.prime_two).mpr hq2
  exact Nat.mem_primeFactors.mpr ⟨hq, hcop.dvd_of_dvd_mul_left hprod, h.2.ne'⟩

private theorem simple_odd_factor (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) (hn : n ≠ 0)
    {p : ℕ} (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    n.factorization p = 1 := by
  have hpos := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn
    (Nat.dvd_of_mem_primeFactors hp)
  by_contra h
  have hv : 2 ≤ n.factorization p := by omega
  have hprime := Nat.prime_of_mem_primeFactors hp
  exact hp3 ((hs p).mp ⟨hprime, hp2, (hprime.pow_dvd_iff_le_factorization hn).mpr hv⟩)

private theorem no_second_five_source (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) (hn : n ≠ 0) (he : n.factorization 3 % 4 = 2)
    {p : ℕ} (hp : p ∈ n.primeFactors) (hp3 : p ≠ 3) :
    ¬ 5 ∣ 1 + p ^ n.factorization p := by
  intro hp5
  have h3pow := ((hs 3).mpr rfl).2.2
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, (show 3 ∣ 3 ^ 2 by decide).trans h3pow, hn⟩
  have hfive : 5 ∣ 1 + 3 ^ n.factorization 3 :=
    (show 5 ∣ 1 + 3 ^ 2 by decide).trans (one_add_pow_dvd_of_odd_mul he)
  have hsq : 5 ^ 2 ∣ 2 * n := by
    rw [← prod_eq_two_mul h, ← Finset.mul_prod_erase _ _ hp,
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hp3.symm, h3⟩), ← mul_assoc, sq]
    exact Dvd.dvd.mul_right (mul_dvd_mul hp5 hfive) _
  have h5pow := (show Nat.Coprime (5 ^ 2) 2 by decide).dvd_of_dvd_mul_left hsq
  have hbad : (5 : ℕ) = 3 := (hs 5).mp ⟨Nat.prime_five, by decide, h5pow⟩
  omega

/-- An odd prime other than 3 that supplies a second factor of 5 cannot divide n. -/
theorem absent_of_five_dvd_succ (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) (hn : n ≠ 0) (he : n.factorization 3 % 4 = 2)
    {p : ℕ} (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hd : 5 ∣ p + 1) :
    p ∉ n.primeFactors := by
  intro hp
  apply no_second_five_source h hs hn he hp hp3
  simpa [simple_odd_factor hs hn hp hp2 hp3, add_comm] using hd

/-- Absence propagates backwards along divisibility of an ordinary prime's successor. -/
theorem absent_of_dvd_succ_of_absent (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) (hn : n ≠ 0)
    {p q : ℕ} (hp2 : p ≠ 2) (hp3 : p ≠ 3) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ p + 1) (habsent : q ∉ n.primeFactors) : p ∉ n.primeFactors := by
  intro hp
  apply habsent
  have hsource : q ∣ 1 + p ^ n.factorization p := by
    simpa [simple_odd_factor hs hn hp hp2 hp3, add_comm] using hd
  exact source_dvd h hp hq hq2 hsource

private theorem avoid_seed_residue (h : Erdos1052.IsUnitaryPerfect n) (hn : n ≠ 0)
    {p d : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : p ∣ 2 ^ d + 1)
    (habsent : p ∉ n.primeFactors) : padicValNat 2 n % (2 * d) ≠ d := by
  intro hr
  apply habsent
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect h, hn⟩
  have hsource : p ∣ 1 + 2 ^ n.factorization 2 := by
    rw [Nat.factorization_def n Nat.prime_two]
    exact (show p ∣ 1 + 2 ^ d by simpa [add_comm] using hd).trans
      (one_add_pow_dvd_of_odd_mul hr)
  exact source_dvd h h2 hp hp2 hsource

private theorem avoid_direct (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) (hn : n ≠ 0) (he : n.factorization 3 % 4 = 2)
    {p d : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hd : p ∣ 2 ^ d + 1) (hfive : 5 ∣ p + 1) : padicValNat 2 n % (2 * d) ≠ d :=
  avoid_seed_residue h hn hp hp2 hd (absent_of_five_dvd_succ h hs hn he hp2 hp3 hfive)

/-- Additional residue classes excluded by the unique source of 5. -/
theorem extra_exclusions (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) (he : n.factorization 3 % 4 = 2) :
    ∀ d ∈ ({227, 263, 271, 283, 293, 311, 337, 367, 397, 509} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d := by
  have hn := h.2.ne'
  intro d hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply avoid_seed_residue h hn (p := 297371) (by norm_num) (by decide) (by decide)
    apply absent_of_dvd_succ_of_absent h hs hn (q := 24781) (by decide) (by decide)
      (by norm_num) (by decide) (by decide)
    apply absent_of_dvd_succ_of_absent h hs hn (q := 12391) (by decide) (by decide)
      (by norm_num) (by decide) (by decide)
    apply absent_of_dvd_succ_of_absent h hs hn (q := 1549) (by decide) (by decide)
      (by norm_num) (by decide) (by decide)
    exact absent_of_five_dvd_succ h hs hn he (by decide) (by decide) (by decide)
  · exact avoid_direct h hs hn he (p := 1579) (by norm_num) (by decide) (by decide)
      (by decide) (by decide)
  · apply avoid_seed_residue h hn (p := 1627) (by norm_num) (by decide) (by decide)
    apply absent_of_dvd_succ_of_absent h hs hn (q := 37) (by decide) (by decide)
      (by norm_num) (by decide) (by decide)
    apply absent_of_dvd_succ_of_absent h hs hn (q := 19) (by decide) (by decide)
      (by norm_num) (by decide) (by decide)
    exact absent_of_five_dvd_succ h hs hn he (by decide) (by decide) (by decide)
  · exact avoid_direct h hs hn he (p := 1699) (by norm_num) (by decide) (by decide)
      (by decide) (by decide)
  · apply avoid_seed_residue h hn (p := 26371) (by norm_num) (by decide) (by decide)
    apply absent_of_dvd_succ_of_absent h hs hn (q := 19) (by decide) (by decide)
      (by norm_num) (by decide) (by decide)
    exact absent_of_five_dvd_succ h hs hn he (by decide) (by decide) (by decide)
  · apply avoid_seed_residue h hn (p := 64067) (by norm_num) (by decide) (by decide)
    apply absent_of_dvd_succ_of_absent h hs hn (q := 19) (by decide) (by decide)
      (by norm_num) (by decide) (by decide)
    exact absent_of_five_dvd_succ h hs hn he (by decide) (by decide) (by decide)
  · exact avoid_direct h hs hn he (p := 21569) (by norm_num) (by decide) (by decide)
      (by decide) (by decide)
  · apply avoid_seed_residue h hn (p := 2203) (by norm_num) (by decide) (by decide)
    apply absent_of_dvd_succ_of_absent h hs hn (q := 19) (by decide) (by decide)
      (by norm_num) (by decide) (by decide)
    exact absent_of_five_dvd_succ h hs hn he (by decide) (by decide) (by decide)
  · exact avoid_direct h hs hn he (p := 13499) (by norm_num) (by decide) (by decide)
      (by decide) (by decide)
  · exact avoid_direct h hs hn he (p := 1019) (by norm_num) (by decide) (by decide)
      (by decide) (by decide)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R3.H3 := by
  rintro ⟨oddBound, odd_bound⟩ ⟨fourBound, four_bound⟩
  refine ⟨max oddBound fourBound, ?_⟩
  intro n hn hs he he4 hLarge hSmall hMedium hSpecial
  by_cases hOdd : Odd (padicValNat 2 n)
  · exact (odd_bound n hn hs he he4 hLarge hSmall hMedium hSpecial hOdd
      (extra_exclusions hn hs he4)).trans (le_max_left _ _)
  · have hNotTwo : padicValNat 2 n % 4 ≠ 2 := hSpecial 2 (by simp)
    have hFour : 4 ∣ padicValNat 2 n := by
      rw [Nat.odd_iff] at hOdd
      exact Nat.dvd_of_mod_eq_zero (by omega)
    have hCount := four_bound n hn hs he he4 hLarge hSmall hMedium hSpecial hFour
    exact (Nat.sub_le _ _).trans (hCount.trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R3_H3_R1
