import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1

-- Credit: @lettucrisp
-- Seed and odd-exponent divisibility lemmas adapted from reduction
-- Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R3.H1.R2.
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2
lemma two_pow_add_one_dvd {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (ha : 0 < padicValNat 2 n) : 2 ^ padicValNat 2 n + 1 ∣ n := by
  have hn0 : n ≠ 0 := h.2.ne'
  have h2dvd : 2 ∣ n := by
    by_contra hnd
    have hz : padicValNat 2 n = 0 := padicValNat.eq_zero_of_not_dvd hnd
    omega
  have h2m : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2dvd, hn0⟩
  have hd : 1 + 2 ^ n.factorization 2 ∣ 2 * n :=
    (Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2m).trans
      (Dvd.intro 1 (by rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h, mul_one]))
  rw [Nat.factorization_def n Nat.prime_two, add_comm 1] at hd
  have ho : Odd (2 ^ padicValNat 2 n + 1) :=
    ((by decide : Even (2 : ℕ)).pow_of_ne_zero (by omega)).add_one
  have hc : Nat.Coprime (2 ^ padicValNat 2 n + 1) 2 :=
    ((Nat.prime_two.coprime_iff_not_dvd).mpr
      (fun he => Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr he))).symm
  exact hc.dvd_of_dvd_mul_left hd

/-- If `a % 32 = 16` and an odd `d` divides `a`, then `2 ^ (16 * d) + 1` divides `2 ^ a + 1`. -/
lemma cyclotomic_dvd_of_odd_dvd {a d : ℕ} (hres : a % 32 = 16) (hd_odd : Odd d) (hd : d ∣ a) :
    2 ^ (16 * d) + 1 ∣ 2 ^ a + 1 := by
  have h16 : 16 ∣ a := ⟨a / 16, by omega⟩
  have hcop2 : Nat.Coprime 2 d :=
    Nat.prime_two.coprime_iff_not_dvd.mpr (fun he => Nat.not_even_iff_odd.mpr hd_odd (even_iff_two_dvd.mpr he))
  have hcop16 : Nat.Coprime 16 d := by
    simpa only [show (16 : ℕ) = 2 ^ 4 by decide] using hcop2.pow_left 4
  obtain ⟨m, hm⟩ := hcop16.mul_dvd_of_dvd_of_dvd h16 hd
  have hm_odd : Odd m := by
    rcases Nat.even_or_odd m with hE | hO
    · obtain ⟨l, hl⟩ := even_iff_two_dvd.mp hE
      have h32 : 32 ∣ a := ⟨d * l, by rw [hm, hl]; ring⟩
      have hmod := Nat.mod_eq_zero_of_dvd h32
      omega
    · exact hO
  have hEq : (2 ^ (16 * d)) ^ m = 2 ^ a := by
    rw [← pow_mul, ← hm]
  have hs := Odd.nat_add_dvd_pow_add_pow (2 ^ (16 * d)) 1 hm_odd
  rw [hEq, one_pow] at hs
  exact hs

/-- A prime factor of a seed must be repeated if its successor contains a forbidden odd divisor. -/
lemma seed_mem_pair {n d p r : ℕ} {q : Fin 40422} (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : padicValNat 2 n % 32 = 16)
    (hs : ∀ p : ℕ, p ∈ ({65537, q.val} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (ho : Odd d) (hd : d ∣ padicValNat 2 n) (hp : p.Prime) (hne : p ≠ 2)
    (hseed : p ∣ 2 ^ (16 * d) + 1) (hc : Nat.Coprime r 2)
    (hsucc : r ∣ 1 + p) (hout : ¬ r ∣ n) : p = 65537 ∨ p = q.val := by
  have hf := hseed.trans ((cyclotomic_dvd_of_odd_dvd hr ho hd).trans
    (two_pow_add_one_dvd hn (by omega)))
  by_contra h
  have hpos := hp.factorization_pos_of_dvd hn.2.ne' hf
  have he : n.factorization p = 1 := by
    by_contra hne1
    have hsq := (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr (show 2 ≤ n.factorization p by omega)
    exact h (by simpa only [Finset.mem_insert, Finset.mem_singleton] using (hs p).mpr ⟨hp, hne, hsq⟩)
  have hm := Nat.mem_primeFactors.mpr ⟨hp, hf, hn.2.ne'⟩
  have comp := Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hm
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, he, pow_one] at comp
  exact hout (hc.dvd_of_dvd_mul_left (hsucc.trans comp))

/-- Every divisor of the seed congruent to 2 modulo 3 contains a repeated odd prime of that class. -/
lemma seed_support {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hz : ∀ z ∈ S, 128 ≤ z) (hr : padicValNat 2 n % 32 = 16) (h5 : 5 ∣ n)
    {D : ℕ} (hd : D ∣ 2 ^ padicValNat 2 n + 1) (hm : D % 3 = 2) :
    ∃ p ∈ S, p ∣ D ∧ p % 3 = 2 := by
  obtain ⟨p, pr, pd, pm⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 D hm
  have seed := pd.trans hd
  have h2 : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
  obtain ⟨K, K', P, hP, hK, _, _, E, mem⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7.setup7 hn hs h2
  obtain ⟨_, fromSeed, uniqueParent, _⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.facts hP hK E
  have small (x : ℕ) (hx : x < 128) : x ∉ S := fun h => (not_le.mpr hx) (hz x h)
  have five := (mem 5).mpr ⟨by decide, by decide, h5, small 5 (by decide)⟩
  have ne2 : p ≠ 2 := by
    rintro rfl
    have he := dvd_pow_self 2 (show padicValNat 2 n ≠ 0 by omega)
    omega
  have ne5 : p ≠ 5 := by
    rintro rfl
    obtain ⟨k,hk⟩ : 4 ∣ padicValNat 2 n := ⟨padicValNat 2 n / 4, by omega⟩
    rw [hk, pow_mul] at seed
    have he : (2 ^ 4 : ℕ) ^ k % 5 = 1 := by
      rw [Nat.pow_mod]; simp
    omega
  refine ⟨p, ?_, pd, pm⟩
  by_contra outside
  exact ne5 (uniqueParent 3 (by decide) (by decide) (small 3 (by decide))
    p (fromSeed p pr ne2 outside seed) 5 five (by omega) (by decide))

def H1 : Prop :=
  ∀ q : Fin 40422, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    2735 ≤ q.val → S = {65537, q.val} → 128 ∣ n.factorization 65537 →
    ¬ 17 ∣ padicValNat 2 n → ¬ 31 ∣ padicValNat 2 n → ¬ 47 ∣ padicValNat 2 n → ¬ 67 ∣ padicValNat 2 n →
    (∀ D : ℕ, D ∣ 2 ^ padicValNat 2 n + 1 → D % 3 = 2 → 65537 ∣ D) → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∀ q : Fin 40422, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    2735 ≤ q.val → S = {65537, q.val} → 128 ∣ n.factorization 65537 →
    ¬ 17 ∣ padicValNat 2 n → ¬ 31 ∣ padicValNat 2 n → ¬ 47 ∣ padicValNat 2 n → ¬ 67 ∣ padicValNat 2 n →
    q.val % 3 = 2 →
    (∃ D : ℕ, D ∣ 2 ^ padicValNat 2 n + 1 ∧ D % 3 = 2 ∧ ¬ 65537 ∣ D ∧ q.val ∣ D) →
    (∀ D : ℕ, D ∣ 2 ^ padicValNat 2 n + 1 → D % 3 = 2 → 65537 ∣ D ∨ q.val ∣ D) → padicValNat 2 n ≤ A

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 q
  obtain ⟨A, bound⟩ := h1 q
  obtain ⟨B, rest⟩ := h2 q
  refine ⟨max A B, ?_⟩
  intro n hn hsq S hS hs ha h4 h3 h5 h7 h19 hAll h16 h64 h31 hgap h223 h607 h48 hY hcard h32 h65 hq hSeq h128
  have hp := hSeq ▸ hS
  have avoid37 : ¬ 37 ∣ n := by
    intro hd
    have := hgap 37 (by decide) hd (by decide)
    norm_num at this
  have no31 : ¬ 31 ∣ padicValNat 2 n := by
    intro hd
    have force := seed_mem_pair hn h32 hp (by decide : Odd 31) hd
      (by norm_num1 : Nat.Prime 251969) (by decide) (by decide +kernel)
      (by decide : Nat.Coprime 37 2) (by decide) avoid37
    rcases force with bad | eq
    · exact (by decide : 251969 ≠ 65537) bad
    · exact (by decide : ¬ 251969 < 40422) (eq.symm ▸ q.isLt)
  have avoid59 : ¬ 59 ∣ n := by
    intro hd
    have := hgap 59 (by decide) hd (by decide)
    norm_num at this
  have no47 : ¬ 47 ∣ padicValNat 2 n := by
    intro hd
    have force := seed_mem_pair hn h32 hp (by decide : Odd 47) hd
      (by norm_num1 : Nat.Prime 4087873) (by decide) (by decide +kernel)
      (by decide : Nat.Coprime 59 2) (by decide) avoid59
    rcases force with bad | eq
    · exact (by decide : 4087873 ≠ 65537) bad
    · exact (by decide : ¬ 4087873 < 40422) (eq.symm ▸ q.isLt)
  have avoid17 : ¬ 17 ∣ n := by
    intro hd
    have := hgap 17 (by decide) hd (by decide)
    norm_num at this
  have no67 : ¬ 67 ∣ padicValNat 2 n := by
    intro hd
    have force := seed_mem_pair hn h32 hp (by decide : Odd 67) hd
      (by norm_num1 : Nat.Prime 107201) (by decide) (by decide +kernel)
      (by decide : Nat.Coprime 17 2) (by decide) avoid17
    rcases force with bad | eq
    · exact (by decide : 107201 ≠ 65537) bad
    · exact (by decide : ¬ 107201 < 40422) (eq.symm ▸ q.isLt)
  have support {D : ℕ} (hd : D ∣ 2 ^ padicValNat 2 n + 1) (hm : D % 3 = 2) :
      65537 ∣ D ∨ (q.val ∣ D ∧ q.val % 3 = 2) := by
    obtain ⟨p, mem, divides, residue⟩ := seed_support hn hS (fun z hz => (hs z hz).1) h32 h5 hd hm
    rw [hSeq, Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with rfl | rfl
    · exact Or.inl divides
    · exact Or.inr ⟨divides, residue⟩
  have no17 : ¬ 17 ∣ padicValNat 2 n := by
    intro d
    have seed := cyclotomic_dvd_of_odd_dvd h32 (by decide : Odd 17) d
    let C : ℕ := (2 ^ 272 + 1) / (65537 * 5441)
    have one := support ((by decide +kernel : 5441 ∣ 2 ^ (16 * 17) + 1).trans seed) (by decide)
    have two := support ((show C ∣ 2 ^ (16 * 17) + 1 by decide +kernel).trans seed)
      (show C % 3 = 2 by decide +kernel)
    have q1 := (one.resolve_left (by decide)).1
    have q2 := (two.resolve_left (show ¬ 65537 ∣ C by decide +kernel)).1
    have both := Nat.dvd_gcd q1 q2
    rw [show Nat.gcd 5441 C = 1 by decide +kernel] at both
    have eq := Nat.dvd_one.mp both
    exact (show ¬ 2735 ≤ 1 by decide) (eq ▸ hq)
  by_cases all : ∀ D : ℕ, D ∣ 2 ^ padicValNat 2 n + 1 → D % 3 = 2 → 65537 ∣ D
  · exact (bound n hn hsq S hS hs ha h4 h3 h5 h7 h19 hAll h16 h64 h31 hgap h223 h607 h48 hY hcard h32 h65 hq hSeq h128 no17 no31 no47 no67 all).trans (le_max_left _ _)
  · push_neg at all
    obtain ⟨D, hd, hm, hf⟩ := all
    have forced := (support hd hm).resolve_left hf
    exact (rest n hn hsq S hS hs ha h4 h3 h5 h7 h19 hAll h16 h64 h31 hgap h223 h607 h48 hY hcard h32 h65 hq hSeq h128 no17 no31 no47 no67 forced.2 ⟨D,hd,hm,hf,forced.1⟩
      (fun _ h m => (support h m).imp_right And.left)).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2
