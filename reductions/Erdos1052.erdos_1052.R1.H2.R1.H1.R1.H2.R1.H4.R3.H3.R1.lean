import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3

/-! Dyadic Fermat cases for the single repeated-prime family without 5. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one prime_dvd_prime_pow S_sq)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private theorem repeatedSquareResidue (p k : ℕ) :
    (fun r => r ^ 2 % p)^[k] (2 % p) = 2 ^ (2 ^ k) % p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ← Nat.pow_mod, ← pow_mul, ← pow_succ]

private theorem oddPowerSuccessorDvd (b k u : ℕ) (hu : Odd u) :
    b^k + 1 ∣ b^(k*u) + 1 := by
  simpa only [one_pow, ← pow_mul] using hu.nat_add_dvd_pow_add_pow (b^k) 1

-- The factor 319489 of F_11 is listed in Brent's complete factorization:
-- https://maths-people.anu.edu.au/brent/F11.html
private theorem noLevelEleven {n z u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (h7 : 7 ≤ z) (hlt : z < 2100)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (h5 : ¬5 ∣ n) (hu : Odd u) (ha : padicValNat 2 n = 2^11 * u) : False := by
  obtain ⟨hzn, hsimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  obtain ⟨hP, E⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩)
    (by omega) hsimple
  obtain ⟨step, seed, _, _, _, _, _, _⟩ := facts hP (prime_dvd_prime_pow hz) E
  have hfac : 319489 ∣ 2^(2^11) + 1 := by
    have hr : (fun r => r ^ 2 % 319489)^[11] (2 % 319489) + 1 = 319489 := by decide +kernel
    rw [repeatedSquareResidue] at hr
    have hsplit := Nat.div_add_mod (2^(2^11)) 319489
    refine ⟨2^(2^11) / 319489 + 1, ?_⟩
    rw [mul_add, mul_one]
    omega
  have hdiv : 2^(2^11) + 1 ∣ 2^padicValNat 2 n + 1 := by
    rw [ha]
    exact oddPowerSuccessorDvd 2 (2^11) u hu
  have hseed := hfac.trans hdiv
  rw [← Nat.factorization_def n Nat.prime_two] at hseed
  have h319489 := seed 319489 (by norm_num) (by decide)
    (by simp; omega) hseed
  have hfive := step 5 (by decide) (by decide) (by simp; omega) 319489 h319489 (by decide)
  exact h5 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hfive).1))

private theorem oddResiduePowerSuccessorDvd (b : ℕ) {d e : ℕ} (hr : e % (2*d) = d) :
    b^d + 1 ∣ b^e + 1 := by
  have hd := Nat.mod_add_div e (2*d)
  rw [hr] at hd
  have he : e = d * (2*(e/(2*d))+1) := by
    calc
      e = d + 2*d*(e/(2*d)) := hd.symm
      _ = d * (2*(e/(2*d))+1) := by ring
  have hodd : Odd (2*(e/(2*d))+1) := ⟨e/(2*d), rfl⟩
  exact he.symm ▸ oddPowerSuccessorDvd b d _ hodd

private theorem sixteenDvdExponentSeventeen {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17)
    (h5 : ¬5 ∣ n) : 16 ∣ n.factorization 17 := by
  obtain ⟨h17n, hsimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  have prime17 : Nat.Prime 17 := by decide
  obtain ⟨hP, E⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨prime17, h17n, hn.2.ne'⟩)
    (by decide) hsimple
  have hK := prime_dvd_prime_pow (e := n.factorization 17) prime17
  obtain ⟨step, _, _, _, _, noSq, kernel, _⟩ := facts hP hK E
  let e := n.factorization 17
  have noFive : 5 ∉ (n.primeFactors.erase 2).filter (fun r => ¬r ∈ ({17} : Finset ℕ)) := by
    intro hin
    exact h5 (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hin).1))
  have h2 : e % 2 = 0 := by
    by_contra! he
    have hr : e % (2*1) = 1 := by omega
    have hD := (show 3*3 ∣ 17^1+1 by decide).trans (oddResiduePowerSuccessorDvd 17 hr)
    rw [Nat.add_comm] at hD
    exact S_sq hP hK E (c := 3) (by decide) (by decide) (by decide)
      ((hD.mul_left _).mul_right _)
  have h4 : e % 4 = 0 := by
    by_contra! he
    have hr : e % (2*2) = 2 := by omega
    have hD := (show 5 ∣ 17^2+1 by decide).trans (oddResiduePowerSuccessorDvd 17 hr)
    rw [Nat.add_comm] at hD
    exact noFive (kernel 5 (by decide) (by decide) (by decide) hD)
  have h8 : e % 8 = 0 := by
    by_contra! he
    have hr : e % (2*4) = 4 := by omega
    have hD := (show 41761 ∣ 17^4+1 by decide).trans (oddResiduePowerSuccessorDvd 17 hr)
    rw [Nat.add_comm] at hD
    have h41761 := kernel 41761 (by norm_num) (by decide) (by decide) hD
    have h19 := step 19 (by decide) (by decide) (by decide) 41761 h41761 (by decide)
    exact noFive (step 5 (by decide) (by decide) (by decide) 19 h19 (by decide))
  have h16 : e % 16 = 0 := by
    by_contra! he
    have hr : e % (2*8) = 8 := by omega
    have hD := (show 18913 ∣ 17^8+1 by decide).trans (oddResiduePowerSuccessorDvd 17 hr)
    rw [Nat.add_comm] at hD
    have h18913 := kernel 18913 (by norm_num) (by decide) (by decide) hD
    exact noSq 7 (by decide) (by decide) (by decide) 18913 h18913 (by decide)
  exact Nat.dvd_of_mod_eq_zero h16

private theorem dyadicRemainder {a t u : ℕ} (ha : a = 2 ^ t * u) (hu : Odd u) :
    a % 2 ^ (t + 1) = 2 ^ t := by
  rw [ha, pow_succ, Nat.mul_mod_mul_left, Nat.odd_iff.mp hu, Nat.mul_one]

private theorem allowedLevel {t : ℕ} (hlo : 2 ≤ t) (hhi : t < 33)
    (hnot : t ∉ ({4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ)) :
    t = 2 ∨ t = 3 ∨ t = 11 ∨ t = 20 ∨ t = 24 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hnot
  omega

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 7 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    padicValNat 2 n % 6 ≠ 3 → (z ≠ 11 → padicValNat 2 n % 10 ≠ 5) →
    (z ≠ 11 → z ≠ 43 → padicValNat 2 n % 14 ≠ 7) → (z % 3 = 1 → padicValNat 2 n % 6 ≠ 5) →
    padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    (z ≠ 17 → padicValNat 2 n % 8 ≠ 4) → (z ≠ 11 → z ≠ 43 → z ≠ 257 → padicValNat 2 n % 16 ≠ 8) →
    (z ≠ 743 → padicValNat 2 n % 4096 ≠ 2048) →
    (∀ r ∈ ({4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (¬ 5 ∣ n) →
    ∀ t u p k : ℕ,
    (2 ≤ t ∧ Odd u ∧ padicValNat 2 n = 2 ^ t * u ∧
      p.Prime ∧ p ∣ n ∧ p % 3 = 2 ∧ p ∣ Nat.fermatNumber t ∧ p = k * 2 ^ (t + 2) + 1 ∧
      (p ≠ z → ¬ 3 ∣ 1 + z ^ n.factorization z ∧ ¬ 9 ∣ p + 1)) →
    (t = 2 ∨ t = 3) →
    (t = 2 → z = 17 ∧ p = 17 ∧ 16 ∣ n.factorization z) →
    (t = 3 → (z = 11 ∨ z = 43 ∨ z = 257) ∧ p = 257) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 7 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    padicValNat 2 n % 6 ≠ 3 → (z ≠ 11 → padicValNat 2 n % 10 ≠ 5) →
    (z ≠ 11 → z ≠ 43 → padicValNat 2 n % 14 ≠ 7) → (z % 3 = 1 → padicValNat 2 n % 6 ≠ 5) →
    padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    (z ≠ 17 → padicValNat 2 n % 8 ≠ 4) → (z ≠ 11 → z ≠ 43 → z ≠ 257 → padicValNat 2 n % 16 ≠ 8) →
    (z ≠ 743 → padicValNat 2 n % 4096 ≠ 2048) →
    (∀ r ∈ ({4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (¬ 5 ∣ n) →
    ∀ t u p k : ℕ,
    (2 ≤ t ∧ Odd u ∧ padicValNat 2 n = 2 ^ t * u ∧
      p.Prime ∧ p ∣ n ∧ p % 3 = 2 ∧ p ∣ Nat.fermatNumber t ∧ p = k * 2 ^ (t + 2) + 1 ∧
      (p ≠ z → ¬ 3 ∣ 1 + z ^ n.factorization z ∧ ¬ 9 ∣ p + 1)) →
    (t = 20 ∨ t = 24) →
    2 ^ (t + 2) + 1 ≤ p →
    ¬ 3 ∣ 1 + z ^ n.factorization z → ¬ 9 ∣ p + 1 →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 7 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    padicValNat 2 n % 6 ≠ 3 → (z ≠ 11 → padicValNat 2 n % 10 ≠ 5) →
    (z ≠ 11 → z ≠ 43 → padicValNat 2 n % 14 ≠ 7) → (z % 3 = 1 → padicValNat 2 n % 6 ≠ 5) →
    padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    (z ≠ 17 → padicValNat 2 n % 8 ≠ 4) → (z ≠ 11 → z ≠ 43 → z ≠ 257 → padicValNat 2 n % 16 ≠ 8) →
    (z ≠ 743 → padicValNat 2 n % 4096 ≠ 2048) →
    (∀ r ∈ ({4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (¬ 5 ∣ n) →
    ∀ t u p k : ℕ,
    (2 ≤ t ∧ Odd u ∧ padicValNat 2 n = 2 ^ t * u ∧
      p.Prime ∧ p ∣ n ∧ p % 3 = 2 ∧ p ∣ Nat.fermatNumber t ∧ p = k * 2 ^ (t + 2) + 1 ∧
      (p ≠ z → ¬ 3 ∣ 1 + z ^ n.factorization z ∧ ¬ 9 ∣ p + 1)) →
    33 ≤ t →
    2 ^ (t + 2) + 1 ≤ p →
    ¬ 3 ∣ 1 + z ^ n.factorization z → ¬ 9 ∣ p + 1 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3.H3 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max A (max B C), ?_⟩
  intro n hn z hz h7 hlt hs he hseven h6 h10 h14 h65 h20 h28 h8 h16 h4096 hex h5
  rintro ⟨t, u, p, k, hseed⟩
  have hseed' := hseed
  obtain ⟨ht, hu, ha, hp, _, _, hF, hForm, hExcl⟩ := hseed'
  have rem := dyadicRemainder ha hu
  have hpBig : 2 ^ (t + 2) + 1 ≤ p := by
    have hk : 0 < k := by
      by_contra! hk
      have hk0 : k = 0 := by omega
      simp [hk0] at hForm
      exact hp.ne_one hForm
    calc
      2 ^ (t + 2) + 1 = 1 * 2 ^ (t + 2) + 1 := by simp
      _ ≤ k * 2 ^ (t + 2) + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right _ hk) _
      _ = p := hForm.symm
  have hConstraints (h : 11 ≤ t) : ¬ 3 ∣ 1 + z ^ n.factorization z ∧ ¬ 9 ∣ p + 1 := by
    have hpow : 8192 ≤ 2 ^ (t + 2) := by
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 13 ≤ t + 2 by omega)
    exact hExcl (by omega)
  by_cases ht33 : 33 ≤ t
  · obtain ⟨hz3, hp9⟩ := hConstraints (by omega)
    exact (hC n hn z hz h7 hlt hs he hseven h6 h10 h14 h65 h20 h28 h8 h16 h4096 hex h5
      t u p k hseed ht33 hpBig hz3 hp9).trans
      ((le_max_right B C).trans (le_max_right A (max B C)))
  have hlevels := allowedLevel ht (by omega) (fun htIn => hex t htIn rem)
  by_cases hmid : t = 20 ∨ t = 24
  · obtain ⟨hz3, hp9⟩ := hConstraints (by omega)
    exact (hB n hn z hz h7 hlt hs he hseven h6 h10 h14 h65 h20 h28 h8 h16 h4096 hex h5
      t u p k hseed hmid hpBig hz3 hp9).trans
      ((le_max_left B C).trans (le_max_right A (max B C)))
  have ht11 : t ≠ 11 := by
    intro ht11
    exact noLevelEleven hn hz h7 hlt hs h5 hu (by simpa only [ht11] using ha)
  refine (hA n hn z hz h7 hlt hs he hseven h6 h10 h14 h65 h20 h28 h8 h16 h4096 hex h5
    t u p k hseed (by omega) ?_ ?_).trans (le_max_left A (max B C))
  · intro ht2
    have hrem : padicValNat 2 n % 8 = 4 := by simpa [ht2] using rem
    have hz17 : z = 17 := by
      by_contra hz17
      exact h8 hz17 hrem
    have hdiv : p ∣ 17 := by simpa [ht2, Nat.fermatNumber] using hF
    refine ⟨hz17, (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hdiv, ?_⟩
    simpa only [hz17] using sixteenDvdExponentSeventeen hn (by simpa only [hz17] using hs) h5
  · intro ht3
    have hrem : padicValNat 2 n % 16 = 8 := by simpa [ht3] using rem
    have hzCases : z = 11 ∨ z = 43 ∨ z = 257 := by
      by_contra! hzCases
      exact h16 hzCases.1 hzCases.2.1 hzCases.2.2 hrem
    have hdiv : p ∣ 257 := by simpa [ht3, Nat.fermatNumber] using hF
    exact ⟨hzCases, (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hdiv⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R1
