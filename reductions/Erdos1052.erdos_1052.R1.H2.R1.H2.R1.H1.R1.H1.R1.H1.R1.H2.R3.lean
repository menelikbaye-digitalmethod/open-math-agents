import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1

/-!
# A sieve for the exponent of two in the residue class 64 modulo 128

Write a for the exponent of two in n. The factors of the fixed seeds eliminate all
multiples of 3 and 13. If 13 divides a, the seed at 832 factors into three pairwise
coprime numbers congruent to 2 modulo 3. One is 3329. They force three distinct
repeated primes in S, and the existing Fermat alternative supplies a fourth.
The product inequality at 3329 allows at most three.

The same calculation for 5, 23 and 31 gives explicit repeated primes. H1 asks for
a bound on these three restricted families. H2 asks for a bound when a is coprime
to 139035, the product of 3, 5, 13, 23 and 31.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3

namespace SeedSieve

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.Erdos1052C17

theorem seed_forces_769 (a : ℕ) (h : a % 128 = 64) (h3 : 3 ∣ a) :
    769 ∣ 2 ^ a + 1 := by
  have ha : a = 192 * (2 * (a / 384) + 1) := by omega
  have hodd : Odd (2 * (a / 384) + 1) := ⟨a / 384, rfl⟩
  have hd := Odd.nat_add_dvd_pow_add_pow (2 ^ 192) 1 hodd
  rw [one_pow, ← pow_mul, ← ha] at hd
  exact (by decide : 769 ∣ 2 ^ 192 + 1).trans hd

/-- Every prime factor of the seed divides the candidate, except possibly two.
A seed prime equal to two modulo three must be repeated if it is distinct from five:
otherwise it and the simple prime five both supply the single factor of three. -/
theorem seed_facts {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hlarge : ∀ z ∈ S, 128 ≤ z) (heven : 2 ∣ n) (hf : 5 ∣ n) :
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 2 ^ padicValNat 2 n + 1 → p ∣ n) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ∣ 2 ^ padicValNat 2 n + 1 →
      p % 3 = 2 → p ∈ S) := by
  obtain ⟨K, K', P, hP, hK, _, _, E, hmem⟩ := setup7 hn hS heven
  obtain ⟨_, hseed, hunique, _⟩ := facts hP hK E
  have small {p : ℕ} (hp : p < 128) : p ∉ S := fun h => (Nat.not_le.mpr hp) (hlarge p h)
  have m5 : 5 ∈ P := (hmem 5).mpr ⟨by decide, by decide, hf, small (by decide)⟩
  constructor
  · intro p hp hp2 hd
    by_cases h : p ∈ S
    · exact (dvd_pow_self p (by decide : 2 ≠ 0)).trans ((hS p).mp h).2.2
    · exact ((hmem p).mp (hseed p hp hp2 h hd)).2.2.1
  · intro p hp hp2 hp5 hd hr
    by_contra hpS
    have mp := hseed p hp hp2 hpS hd
    exact hp5 (hunique 3 (by decide) (by decide) (small (by decide)) p mp 5 m5
      (by omega) (by decide))

/-- An eligible small member bounds the cardinality through its individual product factor. -/
theorem card_factor_bound {S : Finset ℕ} {z : ℕ} (hz : z ∈ S)
    (hadm : ∀ w ∈ S, S.card + 3 ≤ w)
    (hprod : ∏ w ∈ S, (((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    S.card ≤ (4 * z - 6299) / 2101 := by
  have lower : ∀ w ∈ S, (S.card : ℚ) + 3 ≤ w :=
    fun w hw => by exact_mod_cast hadm w hw
  have hone : ∀ w ∈ S, (1 : ℚ) ≤ ((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ)) := by
    intro w hw
    have h := lower w hw
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hfactor := Finset.prod_le_prod_of_subset_of_one_le
    (f := fun w : ℕ => ((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ)))
    (Finset.singleton_subset_iff.mpr hz)
    (fun w hw => zero_le_one.trans (hone w ((Finset.singleton_subset_iff.mpr hz) hw)))
    (fun w hw _ => hone w hw)
  rw [Finset.prod_singleton] at hfactor
  have h := hfactor.trans hprod
  have hden := lower z hz
  rw [div_le_iff₀ (by linarith)] at h
  have hc : 2101 * (S.card : ℚ) + 6299 ≤ 4 * (z : ℚ) := by linarith
  have hh : 2101 * S.card + 6299 ≤ 4 * z := by exact_mod_cast hc
  omega

/-- Three disjoint factors two modulo three force three different repeated primes.
The Fermat alternative in this branch supplies a fourth prime, one modulo three. -/
theorem four_from_components {D B C z r : ℕ} {S : Finset ℕ}
    (hroot : ∀ p : ℕ, p.Prime → p ∣ D → p % 3 = 2 → p ∈ S)
    (hB : B ∣ D) (hC : C ∣ D) (hzD : z ∣ D)
    (hB3 : B % 3 = 2) (hC3 : C % 3 = 2)
    (hzp : z.Prime) (hz3 : z % 3 = 2)
    (hBC : B.Coprime C) (hzB : ¬z ∣ B) (hzC : ¬z ∣ C)
    (hr : r ∈ S) (hr3 : r % 3 = 1) : z ∈ S ∧ 4 ≤ S.card := by
  obtain ⟨p,hp,hpB,hp3⟩ := exists_prime_mod3 B hB3
  obtain ⟨q,hq,hqC,hq3⟩ := exists_prime_mod3 C hC3
  have hpq : p ≠ q := by
    rintro rfl
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hBC hpB hqC)
  have hzp' : z ≠ p := by rintro rfl; exact hzB hpB
  have hzq : z ≠ q := by rintro rfl; exact hzC hqC
  have hrz : r ≠ z := by omega
  have hrp : r ≠ p := by omega
  have hrq : r ≠ q := by omega
  have hzS := hroot z hzp hzD hz3
  have hpS := hroot p hp (hpB.trans hB) hp3
  have hqS := hroot q hq (hqC.trans hC) hq3
  have sub : ({r,z,p,q} : Finset ℕ) ⊆ S := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hr, hzS, hpS, hqS⟩
  have sz : ({r,z,p,q} : Finset ℕ).card = 4 := by
    simp [Finset.card_insert_of_notMem, hrz, hrp, hrq, hzp', hzq, hpq]
  exact ⟨hzS, sz ▸ Finset.card_le_card sub⟩

/-- For every odd divisor k of the exponent in this residue class,
the quotient of a by 64k is odd, so the smaller seed divides the larger one. -/
theorem seed_factor {a k : ℕ} (ha : a % 128 = 64) (hk : Odd k) (hd : k ∣ a) :
    (2 ^ 64) ^ k + 1 ∣ 2 ^ a + 1 := by
  let t := a / 128
  have hform : a = 64 * (2 * t + 1) := by dsimp [t]; omega
  have hc : k.Coprime 64 := (Nat.coprime_two_right.mpr hk).pow_right 6
  obtain ⟨j, hj⟩ := hc.dvd_of_dvd_mul_left (hform ▸ hd)
  have ho : Odd (k * j) := hj ▸ (show Odd (2 * t + 1) from ⟨t, rfl⟩)
  have heq : a = (64 * k) * j := hform.trans (by rw [hj, Nat.mul_assoc])
  rw [heq]
  simpa only [← pow_mul] using (odd_mult (c := 64 * k) (Nat.odd_mul.mp ho).2)

/-- The numerical certificate concerns only a fixed seed D and its three coprime components. -/
theorem seed_card_lower {a D z : ℕ} {S : Finset ℕ}
    (hD : D ∣ 2 ^ a + 1) (hzp : z.Prime)
    (hroot : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ∣ 2 ^ a + 1 → p % 3 = 2 → p ∈ S)
    (hfermat : ∃ r ∈ S, r % 3 = 1)
    (cert : let B : ℕ := 2 ^ 64 + 1
            let C := D / (B * z)
            B ∣ D ∧ C ∣ D ∧ z ∣ D ∧ C % 3 = 2 ∧ z % 3 = 2 ∧
              B.Coprime C ∧ ¬z ∣ B ∧ ¬z ∣ C ∧ ¬2 ∣ D ∧ ¬5 ∣ D) :
    z ∈ S ∧ 4 ≤ S.card := by
  obtain ⟨hB, hC, hzD, hC3, hz3, hcop, hzb, hzc, h2, h5⟩ := cert
  obtain ⟨r,hr,hr3⟩ := hfermat
  have root : ∀ p : ℕ, p.Prime → p ∣ D → p % 3 = 2 → p ∈ S := by
    intro p hp hd h3
    exact hroot p hp (fun h => h2 (h ▸ hd)) (fun h => h5 (h ▸ hd)) (hd.trans hD) h3
  exact four_from_components root hB hC hzD (by decide) hC3 hzp hz3 hcop hzb hzc hr hr3

set_option maxRecDepth 8192 in
/-- Multiples of thirteen would require four repeated primes, including 3329. -/
theorem thirteen_impossible {a : ℕ} {S : Finset ℕ} (ha : a % 128 = 64)
    (hroot : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ∣ 2 ^ a + 1 → p % 3 = 2 → p ∈ S)
    (hfermat : ∃ r ∈ S, r % 3 = 1)
    (hadm : ∀ w ∈ S, S.card + 3 ≤ w)
    (hprod : ∏ w ∈ S, (((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    ¬13 ∣ a := by
  intro h13
  have hd := seed_factor ha (by decide : Odd 13) h13
  obtain ⟨hz,hfour⟩ := seed_card_lower (z := 3329) hd (by norm_num) hroot hfermat (by decide +kernel)
  have hthree : S.card ≤ 3 := card_factor_bound hz hadm hprod
  exact Nat.not_succ_le_self 3 (hfour.trans hthree)

end SeedSieve

/-- Families with a forced repeated prime and at least four repeated primes in total. -/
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
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 128 = 64 →
    (274177 ^ 2 ∣ n ∨ 137089 ^ 2 ∣ n) →
    (padicValNat 2 n).Coprime 39 → 4 ≤ S.card →
    ((5 ∣ padicValNat 2 n ∧ 286721 ∈ S) ∨
     (23 ∣ padicValNat 2 n ∧ 11777 ∈ S ∧ S.card ≤ 19) ∨
     (31 ∣ padicValNat 2 n ∧ 7937 ∈ S ∧ S.card ≤ 12)) →
    padicValNat 2 n ≤ A

/-- The remaining family, with all five small exponent divisors excluded. -/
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
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 128 = 64 →
    (274177 ^ 2 ∣ n ∨ 137089 ^ 2 ∣ n) →
    (padicValNat 2 n).Coprime 139035 →
    padicValNat 2 n ≤ A

open SeedSieve

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  rintro ⟨A₁, hA₁⟩ ⟨A₂, hA₂⟩
  refine ⟨max A₁ A₂, ?_⟩
  intro n hn hsq S hS hadm hprod h4 h3 h5 h7 h19 hres h16 h64 h31 hlist h223 h607 h48
    hthick hcard ha hF
  have bound₁ := hA₁ n hn hsq S hS hadm hprod h4 h3 h5 h7 h19 hres h16 h64 h31 hlist
    h223 h607 h48 hthick hcard ha hF
  have bound₂ := hA₂ n hn hsq S hS hadm hprod h4 h3 h5 h7 h19 hres h16 h64 h31 hlist
    h223 h607 h48 hthick hcard ha hF
  obtain ⟨seed, root⟩ := seed_facts hn hS (fun z hz => (hadm z hz).1)
    (dvd_of_one_le_padicValNat ((by decide : 1 ≤ 48).trans h48)) h5
  have fermat : ∃ r ∈ S, r % 3 = 1 := by
    rcases hF with h | h
    · exact ⟨274177, (hS _).mpr ⟨by norm_num, by decide, h⟩, by decide⟩
    · exact ⟨137089, (hS _).mpr ⟨by norm_num, by decide, h⟩, by decide⟩
  let a := padicValNat 2 n
  change a % 128 = 64 at ha
  have no3 : ¬3 ∣ a := by
    intro h
    have h769 := seed 769 (by norm_num) (by decide) (seed_forces_769 a ha h)
    have impossible := hlist 769 (by norm_num) h769 (by decide)
    norm_num at impossible
  have no13 : ¬13 ∣ a :=
    thirteen_impossible ha root fermat (fun z hz => (hadm z hz).2) hprod
  have cop {p : ℕ} (hp : p.Prime) (hd : ¬p ∣ a) : a.Coprime p :=
    (hp.coprime_iff_not_dvd.mpr hd).symm
  have h39 : a.Coprime 39 := (cop (by decide) no3).mul_right (cop (by decide) no13)
  by_cases h5a : 5 ∣ a
  · have hd := seed_factor ha (by decide : Odd 5) h5a
    obtain ⟨hz, hc⟩ := seed_card_lower (z := 286721) hd (by norm_num) root fermat
      (by decide +kernel)
    exact (bound₁ h39 hc (Or.inl ⟨h5a, hz⟩)).trans (le_max_left _ _)
  by_cases h23a : 23 ∣ a
  · have hd := seed_factor ha (by decide : Odd 23) h23a
    obtain ⟨hz, hc⟩ := seed_card_lower (z := 11777) hd (by norm_num) root fermat
      (by decide +kernel)
    have limit := card_factor_bound hz (fun w hw => (hadm w hw).2) hprod
    exact (bound₁ h39 hc (Or.inr (Or.inl ⟨h23a, hz, limit⟩))).trans (le_max_left _ _)
  by_cases h31a : 31 ∣ a
  · have hd := seed_factor ha (by decide : Odd 31) h31a
    obtain ⟨hz, hc⟩ := seed_card_lower (z := 7937) hd (by norm_num) root fermat
      (by decide +kernel)
    have limit := card_factor_bound hz (fun w hw => (hadm w hw).2) hprod
    exact (bound₁ h39 hc (Or.inr (Or.inr ⟨h31a, hz, limit⟩))).trans (le_max_left _ _)
  have last : a.Coprime 139035 := ((h39.mul_right (cop (by decide) h5a)).mul_right
    (cop (by decide) h23a)).mul_right (cop (by decide) h31a)
  exact (bound₂ last).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R3
