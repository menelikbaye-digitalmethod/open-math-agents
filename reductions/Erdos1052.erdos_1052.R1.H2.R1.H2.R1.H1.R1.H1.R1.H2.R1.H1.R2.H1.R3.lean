import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2

/-!
Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H1.R3 of step
Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R2.H1.
Credit: @nickolasnielsen23

The step is the thin 8191 branch with a % 32 = 16 (a = v_2(n)): the primes of n below 5057 are
2, 3, 5, 7, 19, 31, 223, 607, 3967, and 8191 divides n exactly once. This reduction feeds 8191 into the
abundancy inequality prod_(p in A) (p + 1) < 2 * prod_(p in A) p (S_abund; A a set of simple odd
primes of n) and raises the small-prime cut from 5057:

  * gap8191: 3*5*7*19*31*223*607*3967*8191 = 272017769021713365 and the product of the p + 1 is
    543994372958453760; a further simple prime q needs
    (q + 1) * 543994372958453760 < 2 * q * 272017769021713365, i.e. q ≥ 13215.
    Since every repeated odd prime is ≥ 25000, EVERY prime of n below 13215 is one of
    2, 3, 5, 7, 19, 31, 223, 607, 3967, 8191.
  * gap16381: if also the prime 16381 = 2 * 8191 - 1 divides n (it is then simple), the same
    computation with ten primes gives q ≥ 68378 for every further simple prime.

  * H1 (16381 ∣ n): every prime of n below 68378 is 2, one of the ten listed primes, or a repeated
    prime (those are ≥ 25000).
  * H2 (¬ 16381 ∣ n): every prime of n below 13215 is one of 2, 3, 5, 7, 19, 31, 223, 607, 3967, 8191.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R3

namespace E1052Gap8191

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (S_abund K_pos)

theorem gap8191 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (hKK1 : K ≤ K')
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hA : ({3, 5, 7, 19, 31, 223, 607, 3967, 8191} : Finset ℕ) ⊆ P) :
    ∀ q ∈ P, q < 13215 →
      q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨ q = 8191 := by
  intro q hq hlt
  by_contra hcon
  have hqA : q ∉ ({3, 5, 7, 19, 31, 223, 607, 3967, 8191} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact hcon
  have h := S_abund hP (K_pos hN hK) hKK1 E (Finset.insert_subset hq hA)
  rw [Finset.prod_insert hqA, Finset.prod_insert hqA] at h
  have e1 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 607, 3967, 8191} : Finset ℕ), (p + 1) = 543994372958453760 := by decide
  have e2 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 607, 3967, 8191} : Finset ℕ), p = 272017769021713365 := by decide
  rw [e1, e2] at h
  omega

theorem gap16381 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (hKK1 : K ≤ K')
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hA : ({3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381} : Finset ℕ) ⊆ P) :
    ∀ q ∈ P, q < 68378 →
      q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨ q = 8191 ∨ q = 16381 := by
  intro q hq hlt
  by_contra hcon
  have hqA : q ∉ ({3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact hcon
  have h := S_abund hP (K_pos hN hK) hKK1 E (Finset.insert_subset hq hA)
  rw [Finset.prod_insert hqA, Finset.prod_insert hqA] at h
  have e1 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381} : Finset ℕ), (p + 1) = 8911715817805389496320 := by decide
  have e2 : ∏ p ∈ ({3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381} : Finset ℕ), p = 4455923074344686632065 := by decide
  rw [e1, e2] at h
  omega

end E1052Gap8191

-- H1: 16381 ∣ n; the small-prime cut is 68378 (repeated primes, all ≥ 25000, are allowed).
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
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 80 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 8191 ^ 2 ∣ n →
    padicValNat 2 n % 32 = 16 → (∀ d ∈ ({3, 7, 43, 73} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    65537 ∈ S → 16 ∣ n.factorization 65537 →
    n.factorization 65537 % 64 ≠ 32 → n.factorization 65537 % 128 ≠ 64 →
    16381 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 68378 →
      q = 2 ∨ q ∈ S ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 16381) →
    padicValNat 2 n ≤ A

-- H2: ¬ 16381 ∣ n; the small-prime cut is 13215.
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
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 80 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 8191 ^ 2 ∣ n →
    padicValNat 2 n % 32 = 16 → (∀ d ∈ ({3, 7, 43, 73} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    65537 ∈ S → 16 ∣ n.factorization 65537 →
    n.factorization 65537 % 64 ≠ 32 → n.factorization 65537 % 128 ≠ 64 →
    ¬ 16381 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 13215 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨ q = 8191) →
    padicValNat 2 n ≤ A

open E1052Gap8191 OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n h hsq S hS hadm1 hadm2 h4d h3n h5n h7n h19n hres h16 h64 h31 hl
      h223 h607 h3967 h80 hthin hge25 h8191 hn8191sq hm32 hda h65S h16e hne64 hne128 => ?_⟩
  have h2n : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by decide) h80)
  have hNS : ∀ z ∈ S, z.Prime ∧ 128 ≤ z ∧ S.card + 3 ≤ z := fun z hz =>
    ⟨((hS z).mp hz).1, hadm1 z hz⟩
  obtain ⟨K, K', P, hP, hK, hKK1, -, E, hmem⟩ := setup7 h hS h2n
  have mem : ∀ q : ℕ, q.Prime → q ∣ n → q < 25000 → q ≠ 2 → q ∈ P := fun q hq hqn hlt hq2 =>
    (hmem q).mpr ⟨hq, hq2, hqn, fun hx => not_le.mpr hlt (hge25 q hx)⟩
  have m3 := mem 3 (by norm_num) h3n (by norm_num) (by norm_num)
  have m5 := mem 5 (by norm_num) h5n (by norm_num) (by norm_num)
  have m7 := mem 7 (by norm_num) h7n (by norm_num) (by norm_num)
  have m19 := mem 19 (by norm_num) h19n (by norm_num) (by norm_num)
  have m31 := mem 31 (by norm_num) h31 (by norm_num) (by norm_num)
  have m223 := mem 223 (by norm_num) h223 (by norm_num) (by norm_num)
  have m607 := mem 607 (by norm_num) h607 (by norm_num) (by norm_num)
  have m3967 := mem 3967 (by norm_num) h3967 (by norm_num) (by norm_num)
  have m8191 := mem 8191 (by norm_num) h8191 (by norm_num) (by norm_num)
  by_cases h16381 : 16381 ∣ n
  · have m16381 := mem 16381 (by norm_num) h16381 (by norm_num) (by norm_num)
    have hA : ({3, 5, 7, 19, 31, 223, 607, 3967, 8191, 16381} : Finset ℕ) ⊆ P := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact m3
      · exact m5
      · exact m7
      · exact m19
      · exact m31
      · exact m223
      · exact m607
      · exact m3967
      · exact m8191
      · exact m16381
    refine (h1 n h hsq S hS hadm1 hadm2 h4d h3n h5n h7n h19n hres h16 h64 h31 hl
      h223 h607 h3967 h80 hthin hge25 h8191 hn8191sq hm32 hda h65S h16e hne64 hne128 h16381
      (fun q hq hqn hlt => ?_)).trans (le_max_left _ _)
    by_cases hq2 : q = 2
    · exact Or.inl hq2
    · by_cases hqS : q ∈ S
      · exact Or.inr (Or.inl hqS)
      · exact Or.inr (Or.inr
          (gap16381 hP hNS hK hKK1 E hA q ((hmem q).mpr ⟨hq, hq2, hqn, hqS⟩) hlt))
  · have hA : ({3, 5, 7, 19, 31, 223, 607, 3967, 8191} : Finset ℕ) ⊆ P := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact m3
      · exact m5
      · exact m7
      · exact m19
      · exact m31
      · exact m223
      · exact m607
      · exact m3967
      · exact m8191
    refine (h2 n h hsq S hS hadm1 hadm2 h4d h3n h5n h7n h19n hres h16 h64 h31 hl
      h223 h607 h3967 h80 hthin hge25 h8191 hn8191sq hm32 hda h65S h16e hne64 hne128 h16381
      (fun q hq hqn hlt => ?_)).trans (le_max_right _ _)
    by_cases hq2 : q = 2
    · exact Or.inl hq2
    · exact Or.inr (gap8191 hP hNS hK hKK1 E hA q
        (mem q hq hqn (lt_trans hlt (by norm_num)) hq2) hlt)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R3
