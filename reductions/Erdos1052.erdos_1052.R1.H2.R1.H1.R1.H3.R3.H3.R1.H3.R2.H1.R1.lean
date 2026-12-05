import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R1_H3_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H3.R1.H3.R2.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H3.R1.H3.R2.H1
-- Credit: @i-kacba

/-!
3 does not divide n, so every simple odd prime is 1 mod 3 (a simple p = 2 mod 3 would put the
factor 3 of p + 1 into 2n). Hence a simple parent of 13 is 25 mod 78 and not 25, so at least 103,
and a simple parent of 7 is 13, or is 13 mod 42 and not 13 or 55, so at least 97. With the leaf 3
absent this allows the weights 56/51 at 13 and 64/51 at 7 in pressure_bound of the parent, and
  1025/1024 * (64/51)(16/15)(64/63) * 2048/2047 * 22/15 < 2,
so the band 11/8 < product <= 22/15 is proved below (no_three_band). Moreover 4 | a forces 8 | a
here (eight_dvd): for a = 4 mod 8, 17 divides 2^a + 1 and hence n, and 17 is below 128, so it
would be a simple prime 2 mod 3. The two hypotheses split the remaining case by the 2-adic order
of a: a = 8 mod 16 (then 257 divides 2^a + 1), and 16 | a.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R1_H3_R2_H1_R1

/-- With 3 not dividing n, every simple odd prime is 1 mod 3: a simple p = 2 mod 3 would put the
factor 3 of p + 1 into 2n. -/
private theorem simple_mod_three {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (h3n : ¬ 3 ∣ n)
    {p : ℕ} (hp : p ∈ n.primeFactors) (hp2 : p ≠ 2) (hpS : p ∉ S) : p % 3 = 1 := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpe : n.factorization p = 1 := by
    have hpos : 0 < n.factorization p :=
      hpp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have hlt : ¬ 2 ≤ n.factorization p := fun h =>
      hpS ((hS p).mpr ⟨hpp, hp2, (hpp.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have hp3 : p ≠ 3 := fun h => h3n (h ▸ Nat.dvd_of_mem_primeFactors hp)
  have hdvd : 1 + p ^ n.factorization p ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem _ hp
  rw [hpe, pow_one] at hdvd
  have hn2 : p % 3 ≠ 2 := fun h => h3n (by
    have : 3 ∣ 2 * n := (show 3 ∣ 1 + p by omega).trans hdvd
    omega)
  have hn0' : p % 3 ≠ 0 := fun h => hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp
    (Nat.dvd_of_mod_eq_zero h)).symm
  omega

set_option maxHeartbeats 1000000 in
/-- Pressure bound without the leaf 3 and with weights 56/51 at 13 and 64/51 at 7: if 3 does not
divide n, an admissible core with product at most 22/15 forces a binary exponent at most 9. -/
private theorem no_three_band {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (h3n : ¬ 3 ∣ n)
    (hbig : ∀ z ∈ S, S.card + 3 ≤ z)
    (hΛ : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 22 / 15) :
    padicValNat 2 n ≤ 9 := by
  by_contra hcon
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hm : 10 ≤ n.factorization 2 := by omega
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ, β p = if p = 3 then 1 else
      if p = 7 then 64 / 51 else if p = 13 then 56 / 51 else
      ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 1 := by rw [hβ, if_pos rfl]
  have b7 : β 7 = 64 / 51 := by
    rw [hβ, if_neg (by decide : (7 : ℕ) ≠ 3), if_pos rfl]
  have b13 : β 13 = 56 / 51 := by
    rw [hβ, if_neg (by decide : (13 : ℕ) ≠ 3), if_neg (by decide : (13 : ℕ) ≠ 7), if_pos rfl]
  have bgen : ∀ p : ℕ, p ≠ 3 → p ≠ 7 → p ≠ 13 → β p = ((p : ℚ) + 1) / ((p : ℚ) - 1) :=
    fun p h3 h7 h13 => by rw [hβ, if_neg h3, if_neg h7, if_neg h13]
  have b31 : β 31 = 16 / 15 := by
    rw [bgen 31 (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have b127 : β 127 = 64 / 63 := by
    rw [bgen 127 (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hne3 : ∀ p ∈ n.primeFactors, p ≠ 3 := fun p hp h => by
    rw [h] at hp
    exact h3n (Nat.dvd_of_mem_primeFactors hp)
  have hB : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S →
      1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp _ _
    by_cases h7 : p = 7
    · rw [h7, b7]
      norm_num
    · by_cases h13 : p = 13
      · rw [h13, b13]
        norm_num
      · rw [bgen p (hne3 p hp) h7 h13]
        exact ⟨OMA.R_Erdos1052_erdos_1052_R1_H2_R1.one_add_le_B (Nat.prime_of_mem_primeFactors hp).two_le, le_rfl⟩
  have h4 : ∀ p ∈ n.primeFactors, p ≠ 2 → p ∉ S → ∀ c ∈ n.primeFactors, c ≠ 2 → c ∉ S →
      c ∣ p + 1 → β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp hp2 hpS c hc _ _ hcp hne
    have hpprime := Nat.prime_of_mem_primeFactors hp
    have hm3 := simple_mod_three hn hS h3n hp hp2 hpS
    have hpodd : p % 2 = 1 := by
      rcases hpprime.eq_two_or_odd with he | ho
      · exact (hp2 he).elim
      · omega
    by_cases h7 : c = 7
    · rw [h7] at hcp
      rw [h7, b7]
      by_cases hp13 : p = 13
      · rw [hp13, b13]
        norm_num
      · have hp55 : p ≠ 55 := fun h => by
          rw [h] at hpprime
          norm_num at hpprime
        -- p = 13 modulo 42, and the next prime of that class is 97.
        have hp97 : 97 ≤ p := by omega
        have hp97q : (97 : ℚ) ≤ p := by exact_mod_cast hp97
        have hβp : β p ≤ 49 / 48 := (hB p hp hp2 hpS).2.trans (by
          rw [div_le_iff₀ (by linarith : (0 : ℚ) < (p : ℚ) - 1)]
          linarith)
        norm_num
        linarith
    · by_cases h13 : c = 13
      · rw [h13] at hcp
        rw [h13, b13]
        have hp25 : p ≠ 25 := fun h => by
          rw [h] at hpprime
          norm_num at hpprime
        -- p = 25 modulo 78, and the next prime of that class is 103.
        have hp103 : 103 ≤ p := by omega
        have hp103q : (103 : ℚ) ≤ p := by exact_mod_cast hp103
        have hβp : β p ≤ 52 / 51 := (hB p hp hp2 hpS).2.trans (by
          rw [div_le_iff₀ (by linarith : (0 : ℚ) < (p : ℚ) - 1)]
          linarith)
        norm_num
        linarith
      · exact absurd (bgen c (hne3 c hc) h7 h13) hne
  have key := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R1_H3_R2.pressure_bound hn hS hbig hm β hB h4 (by
    rw [b3, b7, b31, b127]
    norm_num)
  rw [b3, b7, b31, b127] at key
  linarith

/-- With 3 not dividing n and 4 dividing a, in fact 8 divides a: otherwise 17 divides 2^a + 1,
hence n, and 17 (below 128, so simple) would be a simple prime 2 mod 3. -/
private theorem eight_dvd {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hz : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) (h3n : ¬ 3 ∣ n)
    (h4d : 4 ∣ padicValNat 2 n)
    (hq : ∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 16 = 1 ∧ q ∣ n) :
    8 ∣ padicValNat 2 n := by
  by_contra h8
  have hn0 : n ≠ 0 := hn.2.ne'
  obtain ⟨k, hk⟩ : ∃ k, padicValNat 2 n = 8 * k + 4 := ⟨padicValNat 2 n / 8, by omega⟩
  have h17 : 17 ∣ 2 ^ padicValNat 2 n + 1 := by
    have hm : (256 : ℕ) ^ k % 17 = 1 := by
      rw [Nat.pow_mod]
      norm_num
    have he : (2 : ℕ) ^ padicValNat 2 n = 256 ^ k * 16 := by
      rw [hk, pow_add, pow_mul]
      norm_num
    rw [he]
    omega
  have h17n := (hq 17 (by norm_num) h17).2
  have h17S : 17 ∉ S := fun h => by
    have := (hz 17 h).1
    omega
  have hp17 : (17 : ℕ) ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h17n, hn0⟩
  have hm3 := simple_mod_three hn hS h3n hp17 (by norm_num) h17S
  omega

-- The remaining case with a = 8 mod 16.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    22 / 15 < ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) →
    ¬ 3 ∣ n →
    4 ≤ padicValNat 2 n → padicValNat 2 n % 16 = 8 →
    padicValNat 2 n + 1 = ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 16 = 1 ∧ q ∣ n) →
    padicValNat 2 n ≤ A

-- The remaining case with 16 | a.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    22 / 15 < ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) →
    ¬ 3 ∣ n →
    4 ≤ padicValNat 2 n → 16 ∣ padicValNat 2 n →
    padicValNat 2 n + 1 = ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 16 = 1 ∧ q ∣ n) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R1_H3_R2.H1 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩
  refine ⟨max (max A1 A2) 9, ?_⟩
  intro n hn S hS hcard hz hdense h3n h4 h4d hcount hq
  have hbig : ∀ z ∈ S, S.card + 3 ≤ z := fun z hz' => (hz z hz').2
  by_cases hΛ : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 22 / 15
  · exact (no_three_band hn hS h3n hbig hΛ).trans (le_max_right _ _)
  · have h8 := eight_dvd hn hS hz h3n h4d hq
    by_cases h16 : padicValNat 2 n % 16 = 8
    · exact (hA1 n hn S hS hcard hz (not_le.mp hΛ) h3n h4 h16 hcount hq).trans
        ((le_max_left A1 A2).trans (le_max_left _ _))
    · exact (hA2 n hn S hS hcard hz (not_le.mp hΛ) h3n h4 (by omega) hcount hq).trans
        ((le_max_right A1 A2).trans (le_max_left _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H3_R1_H3_R2_H1_R1
