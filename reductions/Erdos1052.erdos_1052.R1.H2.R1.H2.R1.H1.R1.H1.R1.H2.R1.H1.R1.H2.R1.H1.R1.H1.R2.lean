import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

-- Reduction of the thin 19423 branch at the second compulsory Fermat-factor prime.
-- The local obstruction uses two simultaneous repeated factors and a rational product.
-- The other two steps ask only for the number of large simple prime divisors.
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R2
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.Erdos1052H2H1

def H1 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 80 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, z = 65537 ∨ 40422 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 40422 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    ¬ (126943 ∣ n ∧ ¬ 126943 ^ 2 ∣ n ∧ 131071 ∣ n ∧ ¬ 131071 ^ 2 ∣ n ∧
       155383 ∣ n ∧ ¬ 155383 ^ 2 ∣ n ∧ 262111 ∣ n ∧ ¬ 262111 ^ 2 ∣ n) →
    padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    (∀ d ∈ ({3, 7, 17, 31, 41, 43, 73, 83, 109} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    n.factorization 65537 % 32 = 16 →
    (∀ d ∈ ({3, 11, 13, 29, 43, 53, 61, 83, 101} : Finset ℕ), ¬ d ∣ n.factorization 65537) →
    58689313 ∣ n → n.factorization 58689313 % 16 = 8 →
    (∀ d ∈ ({5, 11, 13, 19, 29, 37, 59, 61, 73} : Finset ℕ), ¬ d ∣ n.factorization 58689313) →
    (n.primeFactors.filter (fun q => 41348 ≤ q ∧ ¬ q ^ 2 ∣ n)).card ≤ K

def H2 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 80 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, z = 65537 ∨ 40422 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 40422 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    ¬ (126943 ∣ n ∧ ¬ 126943 ^ 2 ∣ n ∧ 131071 ∣ n ∧ ¬ 131071 ^ 2 ∣ n ∧
       155383 ∣ n ∧ ¬ 155383 ^ 2 ∣ n ∧ 262111 ∣ n ∧ ¬ 262111 ^ 2 ∣ n) →
    padicValNat 2 n % 32 = 16 → 65537 ∈ S →
    (∀ d ∈ ({3, 7, 17, 31, 41, 43, 73, 83, 109} : Finset ℕ), ¬ d ∣ padicValNat 2 n) →
    n.factorization 65537 % 32 = 16 →
    (∀ d ∈ ({3, 11, 13, 29, 43, 53, 61, 83, 101} : Finset ℕ), ¬ d ∣ n.factorization 65537) →
    58689313 ∣ n → 64 ∣ n.factorization 58689313 → n.factorization 58689313 % 512 ≠ 256 →
    (n.primeFactors.filter (fun q => 41348 ≤ q ∧ ¬ q ^ 2 ∣ n)).card ≤ K

theorem kernel_card {S : Finset ℕ} (hm : 65537 ∈ S)
    (hs : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hp : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    S.card ≤ 121 := by
  let f (z : ℕ) : ℚ := ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))
  have den (z : ℕ) (hz : z ∈ S) : 0 < (z : ℚ) - 2 - (S.card : ℚ) := by
    have h : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast (hs z hz).2
    linarith
  have one (z : ℕ) (hz : z ∈ S) : 1 ≤ f z := by
    apply (le_div_iff₀ (den z hz)).mpr
    have hz' := Nat.cast_nonneg (α := ℚ) S.card
    linarith
  have hsub : ({65537} : Finset ℕ) ⊆ S := Finset.singleton_subset_iff.mpr hm
  have h := Finset.prod_le_prod_of_subset_of_one_le (f := f) hsub
    (fun z hz => (by norm_num : (0:ℚ) ≤ 1).trans (one z (hsub hz))) (fun z hz _ => one z hz)
  simp only [Finset.prod_singleton] at h
  have hb := (div_le_iff₀ (den 65537 hm)).mp (h.trans hp)
  by_contra! bad
  have hq : (122 : ℚ) ≤ S.card := by exact_mod_cast bad
  norm_num at hb
  linarith

theorem support_bound {n K : ℕ} {S : Finset ℕ}
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hc : S.card ≤ 121)
    (hs : ∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨ q = 8191 ∨ q = 19423)
    (ht : (n.primeFactors.filter (fun q => 41348 ≤ q ∧ ¬ q ^ 2 ∣ n)).card ≤ K) :
    n.primeFactors.card ≤ K + 132 := by
  let T := n.primeFactors.filter (fun q => 41348 ≤ q ∧ ¬ q ^ 2 ∣ n)
  let F : Finset ℕ := {2, 3, 5, 7, 19, 31, 223, 607, 3967, 8191, 19423}
  have hF : F.card = 11 := by decide
  have cover : n.primeFactors ⊆ F ∪ S ∪ T := by
    intro q hq
    have hp := Nat.prime_of_mem_primeFactors hq
    have hd := Nat.dvd_of_mem_primeFactors hq
    by_cases h2 : q = 2
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [F,h2]))
    by_cases hsq : q ^ 2 ∣ n
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ ((hS q).mpr ⟨hp,h2,hsq⟩))
    by_cases hlt : q < 41348
    · have hqF := hs q hp hd hsq hlt
      apply Finset.mem_union_left _ (Finset.mem_union_left _ _)
      simpa [F, or_assoc] using hqF
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq,by omega,hsq⟩)
  have hu := Finset.card_union_le F S
  have hv := Finset.card_union_le (F ∪ S) T
  have hw := Finset.card_le_card cover
  change T.card ≤ K at ht
  omega

theorem second_factor {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hd : 65537 ∣ n) (he : n.factorization 65537 % 32 = 16)
    (hall : ∀ q : ℕ, q.Prime → q ∣ n → q < 40422 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨ q = 8191 ∨ q = 19423) :
    58689313 ∣ n ∧ (n.factorization 58689313 % 16 = 8 ∨ 64 ∣ n.factorization 58689313) := by
  have hp : Nat.Prime 58689313 := by norm_num
  have hdB : 58689313 ∣ n := component_dvd hn (by norm_num : Nat.Prime 65537) hd hp (by decide)
    (lift_odd_dvd (d := 16) he (dvd_pow_add_one_bits (p := 58689313) (b := 65537) (a := 16) (by decide) [true, false, false, false, false] (by decide) (by decide)))
  have exclude (k q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hlt : q < 40422)
      (hbad : ¬ (q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨ q = 8191 ∨ q = 19423))
      (hr : q ∣ 58689313 ^ k + 1) : n.factorization 58689313 % (2*k) ≠ k := by
    intro hm
    exact hbad (hall q hq (component_dvd hn hp hdB hq hq2 (lift_odd_dvd hm hr)) hlt)
  have h1 := exclude 1 4339 (by norm_num) (by decide) (by decide) (by decide) (dvd_pow_add_one_bits (p := 4339) (b := 58689313) (a := 1) (by decide) [true] (by decide) (by decide))
  have h2 := exclude 2 29 (by norm_num) (by decide) (by decide) (by decide) (dvd_pow_add_one_bits (p := 29) (b := 58689313) (a := 2) (by decide) [true, false] (by decide) (by decide))
  have h4 := exclude 4 17 (by norm_num) (by decide) (by decide) (by decide) (dvd_pow_add_one_bits (p := 17) (b := 58689313) (a := 4) (by decide) [true, false, false] (by decide) (by decide))
  have h16 := exclude 16 97 (by norm_num) (by decide) (by decide) (by decide) (dvd_pow_add_one_bits (p := 97) (b := 58689313) (a := 16) (by decide) [true, false, false, false, false] (by decide) (by decide))
  have h32 := exclude 32 257 (by norm_num) (by decide) (by decide) (by decide) (dvd_pow_add_one_bits (p := 257) (b := 58689313) (a := 32) (by decide) [true, false, false, false, false, false] (by decide) (by decide))
  exact ⟨hdB, by omega⟩

theorem low_exclusions {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hd : 58689313 ∣ n) (hm : n.factorization 58689313 % 16 = 8)
    (hall : ∀ q : ℕ, q.Prime → q ∣ n → q < 40422 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨ q = 8191 ∨ q = 19423) :
    ∀ d ∈ ({5, 11, 13, 19, 29, 37, 59, 61, 73} : Finset ℕ), ¬ d ∣ n.factorization 58689313 := by
  have hpB : Nat.Prime 58689313 := by norm_num
  intro d hdL
  simp only [Finset.mem_insert, Finset.mem_singleton] at hdL
  rcases hdL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_dvd_of_witness hn hpB hd (k := 8) (d := 5) ⟨3, by decide⟩ hm (by decide) (q := 1601) (by norm_num) (by decide) (by decide) (by decide) hall (dvd_pow_add_one_bits (p := 1601) (b := 58689313) (a := 8 * 5) (by decide) [true, false, true, false, false, false] (by decide) (by decide))
  · exact not_dvd_of_witness hn hpB hd (k := 8) (d := 11) ⟨3, by decide⟩ hm (by decide) (q := 13729) (by norm_num) (by decide) (by decide) (by decide) hall (dvd_pow_add_one_bits (p := 13729) (b := 58689313) (a := 8 * 11) (by decide) [true, false, true, true, false, false, false] (by decide) (by decide))
  · exact not_dvd_of_witness hn hpB hd (k := 8) (d := 13) ⟨3, by decide⟩ hm (by decide) (q := 1249) (by norm_num) (by decide) (by decide) (by decide) hall (dvd_pow_add_one_bits (p := 1249) (b := 58689313) (a := 8 * 13) (by decide) [true, true, false, true, false, false, false] (by decide) (by decide))
  · exact not_dvd_of_witness hn hpB hd (k := 8) (d := 19) ⟨3, by decide⟩ hm (by decide) (q := 27361) (by norm_num) (by decide) (by decide) (by decide) hall (dvd_pow_add_one_bits (p := 27361) (b := 58689313) (a := 8 * 19) (by decide) [true, false, false, true, true, false, false, false] (by decide) (by decide))
  · exact not_dvd_of_witness hn hpB hd (k := 8) (d := 29) ⟨3, by decide⟩ hm (by decide) (q := 929) (by norm_num) (by decide) (by decide) (by decide) hall (dvd_pow_add_one_bits (p := 929) (b := 58689313) (a := 8 * 29) (by decide) [true, true, true, false, true, false, false, false] (by decide) (by decide))
  · exact not_dvd_of_witness hn hpB hd (k := 8) (d := 37) ⟨3, by decide⟩ hm (by decide) (q := 593) (by norm_num) (by decide) (by decide) (by decide) hall (dvd_pow_add_one_bits (p := 593) (b := 58689313) (a := 8 * 37) (by decide) [true, false, false, true, false, true, false, false, false] (by decide) (by decide))
  · exact not_dvd_of_witness hn hpB hd (k := 8) (d := 59) ⟨3, by decide⟩ hm (by decide) (q := 16993) (by norm_num) (by decide) (by decide) (by decide) hall (dvd_pow_add_one_bits (p := 16993) (b := 58689313) (a := 8 * 59) (by decide) [true, true, true, false, true, true, false, false, false] (by decide) (by decide))
  · exact not_dvd_of_witness hn hpB hd (k := 8) (d := 61) ⟨3, by decide⟩ hm (by decide) (q := 977) (by norm_num) (by decide) (by decide) (by decide) hall (dvd_pow_add_one_bits (p := 977) (b := 58689313) (a := 8 * 61) (by decide) [true, true, true, true, false, true, false, false, false] (by decide) (by decide))
  · exact not_dvd_of_witness hn hpB hd (k := 8) (d := 73) ⟨3, by decide⟩ hm (by decide) (q := 11681) (by norm_num) (by decide) (by decide) (by decide) hall (dvd_pow_add_one_bits (p := 11681) (b := 58689313) (a := 8 * 73) (by decide) [true, false, false, true, false, false, true, false, false, false] (by decide) (by decide))

theorem pair_obstruction {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (h65 : 65537 ∈ S) (hthin : ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000)
    (hdB : 58689313 ∣ n) (h6827 : ¬ 6827 ∣ n) (h1163 : ¬ 1163 ∣ n) :
    n.factorization 58689313 % 512 ≠ 256 := by
  intro he
  have hpB : Nat.Prime 58689313 := by norm_num
  have force (q r : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (hr : r.Prime) (hr2 : r ≠ 2)
      (hrn : ¬r ∣ n) (hdiv : q ∣ 58689313^256 + 1) (hqr : r ∣ q + 1) : q ∈ S := by
    have hnq := component_dvd hn hpB hdB hq hq2 (lift_odd_dvd (d := 256) he hdiv)
    have hpos := hq.factorization_pos_of_dvd hn.2.ne' hnq
    have htwo : 2 ≤ n.factorization q := by
      by_contra! bad
      have h1 : n.factorization q = 1 := by omega
      apply hrn
      apply component_dvd hn hq hnq hr hr2
      simpa [h1] using hqr
    exact (hS q).mpr ⟨hq,hq2,(hq.pow_dvd_iff_le_factorization hn.2.ne').mpr htwo⟩
  have ha := force 40961 6827 (by norm_num) (by decide) (by norm_num) (by decide)
    h6827 (dvd_pow_add_one_bits (p := 40961) (b := 58689313) (a := 256) (by decide) [true, false, false, false, false, false, false, false, false] (by decide) (by decide)) (by decide)
  have hb := force 81409 1163 (by norm_num) (by decide) (by norm_num) (by decide)
    h1163 (dvd_pow_add_one_bits (p := 81409) (b := 58689313) (a := 256) (by decide) [true, false, false, false, false, false, false, false, false] (by decide) (by decide)) (by decide)
  let T : Finset ℕ := {40961, 65537, 81409}
  have hsub : T ⊆ S := by
    intro z hz
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> assumption
  have pos (z : ℕ) : 0 ≤ (5 : ℚ) / z := div_nonneg (by norm_num) (Nat.cast_nonneg _)
  have hle : ∏ z ∈ T, (1 + 5 / (z : ℚ)) ≤ ∏ z ∈ S, (1 + 5 / (z : ℚ)) :=
    Finset.prod_le_prod_of_subset_of_one_le hsub
      (fun z _ => add_nonneg zero_le_one (pos z)) (fun z _ _ => le_add_of_nonneg_right (pos z))
  have hbad := hle.trans hthin
  norm_num [T] at hbad

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro ⟨K,low⟩ ⟨L,high⟩
  let U : Set ℕ := ⋃ k ∈ Set.Iic (max K L + 132), {n | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card = k}
  have hu : U.Finite := (Set.finite_Iic _).biUnion fun k _ => OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k
  refine ⟨hu.toFinset.sup (padicValNat 2), ?_⟩
  intro n hn hsq S hS hsize hprod h4 h3 h5 h7 h19 hN h16 h64 h31 h223 h607 h3967 h80 hthin hge h8191 hx hy h19423 hall hsimple hnot ha hmem hda he hde
  have hd : 65537 ∣ n := (by decide : 65537 ∣ (65537:ℕ)^2).trans ((hS _).mp hmem).2.2
  obtain ⟨hdB,hcase⟩ := second_factor hn hd he hall
  have no (q : ℕ) (hp : q.Prime) (hlt : q < 40422) (hxq : ¬ (q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨ q = 8191 ∨ q = 19423)) : ¬q ∣ n :=
    fun hq => hxq (hall q hp hq hlt)
  have ht : (n.primeFactors.filter (fun q => 41348 ≤ q ∧ ¬q ^ 2 ∣ n)).card ≤ max K L := by
    rcases hcase with hl | hh
    · exact (low n hn hsq S hS hsize hprod h4 h3 h5 h7 h19 hN h16 h64 h31 h223 h607 h3967 h80 hthin hge h8191 hx hy h19423 hall hsimple hnot ha hmem hda he hde hdB hl (low_exclusions hn hdB hl hall)).trans (le_max_left _ _)
    · exact (high n hn hsq S hS hsize hprod h4 h3 h5 h7 h19 hN h16 h64 h31 h223 h607 h3967 h80 hthin hge h8191 hx hy h19423 hall hsimple hnot ha hmem hda he hde hdB hh (pair_obstruction hn hS hmem hthin hdB
        (no 6827 (by norm_num) (by decide) (by decide))
        (no 1163 (by norm_num) (by decide) (by decide)))).trans (le_max_right _ _)
  apply Finset.le_sup (f := padicValNat 2)
  apply hu.mem_toFinset.mpr
  exact Set.mem_biUnion (support_bound hS (kernel_card hmem hsize hprod) hsimple ht) ⟨hn,rfl⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R2
