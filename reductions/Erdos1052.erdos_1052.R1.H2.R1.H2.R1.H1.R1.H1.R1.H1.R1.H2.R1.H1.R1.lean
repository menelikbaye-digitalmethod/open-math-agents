import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar

/-!
# Finite kernel cardinality, Fermat-6 partner forcing, and dyadic exclusions when 274177 repeats

Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1
of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1
Credit: @ApolloLaboratory
-- uses note #224424
-- uses note #229683

Write a = padicValNat 2 n (here a % 128 = 64) and Q = 67280421310721, the large prime factor of
F_6 = 2^64 + 1 = 274177 * 67280421310721.
1. We certify Nat.Prime 67280421310721 via Lucas primality (through 2998279 and 166571). Because
   Q % 3 = 2 and Q divides 2^64 + 1 | 2^a + 1 while simple 5 already supplies the unique factor
   of 3, Q lies in the repeated-prime kernel S with Even (n.factorization Q). Together with
   13 | Q^2 + 1 and 17 | Q^4 + 1 (both blocked below 2100), we obtain 8 | n.factorization Q.
2. Extracting {274177, Q} from the thickness product 5001/5000 < prod_{z in S} (1 + 5/z) rules out
   S.card = 2 and forces 3 <= S.card. Conversely, for S.card >= 53 every z in S satisfies z >= 29000
   and (1 + 5/z)^11 <= 1 + 56/z <= (z + 1)/(z - 2 - S.card), contradicting rem^11 > 2101/2097.
   Thus 3 <= S.card <= 52 unconditionally.
3. For the dyadic exponent a, 3 | a forces 769 | 2^a + 1 (impossible below 2100) and 13 | a forces
   3329 in S together with 4 <= S.card, contradicting 3329 < 3676. Hence a.Coprime 39 always.
4. We split on S.card = 3 (H1) versus 4 <= S.card <= 52 (H2):
   - In H1 (S.card = 3), S = {274177, 67280421310721, w} for a prime w with 3188 <= w <= 27508;
     moreover 5, 23, 31 cannot divide a (each forces 4 <= S.card), so a.Coprime 139035, and
     neither 137089 nor 805109 can lie in S, forcing 8 | n.factorization 274177.
   - In H2 (4 <= S.card <= 52), admissibility forces 3676 <= z for every z in S.
-/

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.Erdos1052C17
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.Erdos1052FermatBranch

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1

theorem zmod_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) : ((c : ℕ) : ZMod p) ≠ 1 := by
  intro h'
  apply h
  have h2 : ((c : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h'
  exact (ZMod.natCast_eq_natCast_iff' c 1 p).mp h2

theorem prime_2998279 : Nat.Prime 2998279 := by
  refine lucas_primality 2998279 (3 : ZMod 2998279) ?_ (fun q hq hd => ?_)
  · rw [show 2998279 - 1 = 2998278 from by norm_num]
    reduce_mod_char
  · have e : 2998279 - 1 = [2 ^ 1, 3 ^ 2, 166571 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2998279 - 1) / 2 = 1499139 from by norm_num]
      have h2 : (3 : ZMod 2998279) ^ 1499139 = ((2998278 : ℕ) : ZMod 2998279) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2998279 - 1) / 3 = 999426 from by norm_num]
      have h2 : (3 : ZMod 2998279) ^ 999426 = ((2714024 : ℕ) : ZMod 2998279) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2998279 - 1) / 166571 = 18 from by norm_num]
      have h2 : (3 : ZMod 2998279) ^ 18 = ((642498 : ℕ) : ZMod 2998279) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)

theorem prime_67280421310721 : Nat.Prime 67280421310721 := by
  refine lucas_primality 67280421310721 (3 : ZMod 67280421310721) ?_ (fun q hq hd => ?_)
  · rw [show 67280421310721 - 1 = 67280421310720 from by norm_num]
    reduce_mod_char
  · have e : 67280421310721 - 1 = [2 ^ 8, 5 ^ 1, 47 ^ 1, 373 ^ 1, 2998279 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 2 = 33640210655360 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 33640210655360 =
          ((67280421310720 : ℕ) : ZMod 67280421310721) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 5 = 13456084262144 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 13456084262144 =
          ((8348471219631 : ℕ) : ZMod 67280421310721) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 47 = 1431498325760 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 1431498325760 =
          ((29801263682154 : ℕ) : ZMod 67280421310721) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 373 = 180376464640 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 180376464640 =
          ((65541179653181 : ℕ) : ZMod 67280421310721) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_2998279).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (67280421310721 - 1) / 2998279 = 22439680 from by norm_num]
      have h2 : (3 : ZMod 67280421310721) ^ 22439680 =
          ((61150258807256 : ℕ) : ZMod 67280421310721) := by
        push_cast; reduce_mod_char
      rw [h2]; exact zmod_ne_one (by norm_num)

theorem div8_of_even {e : ℕ} (h2 : Even e) (h4 : e % 4 ≠ 2) (h8 : e % 8 ≠ 4) : 8 ∣ e := by
  obtain ⟨k, rfl⟩ := h2
  omega

theorem companion_facts {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hlarge : ∀ z ∈ S, 128 ≤ z) (heven : 2 ∣ n) (hf5 : 5 ∣ n) (hf19 : 19 ∣ n) :
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 2 ^ padicValNat 2 n + 1 → p ∣ n) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ∣ 2 ^ padicValNat 2 n + 1 → p % 3 = 2 → p ∈ S) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ∣ n → 3 ∣ p + 1 → p ∈ S) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 19 → p ∣ n → 5 ∣ p + 1 → p ∈ S) := by
  obtain ⟨K, K', P, hP, hK, _, _, E, hmem⟩ := setup7 hn hS heven
  obtain ⟨_, hseed, hunique, _⟩ := facts hP hK E
  have small {p : ℕ} (hp : p < 128) : p ∉ S := fun h => (Nat.not_le.mpr hp) (hlarge p h)
  have m5 : 5 ∈ P := (hmem 5).mpr ⟨by decide, by decide, hf5, small (by decide)⟩
  have m19 : 19 ∈ P := (hmem 19).mpr ⟨by decide, by decide, hf19, small (by decide)⟩
  have hc3 : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ∣ n → 3 ∣ p + 1 → p ∈ S := by
    intro p hp hp2 hp5 hpn h3p
    by_contra hpS
    have mp : p ∈ P := (hmem p).mpr ⟨hp, hp2, hpn, hpS⟩
    exact hp5 (hunique 3 (by decide) (by decide) (small (by decide)) p mp 5 m5 h3p (by decide))
  have hc5 : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 19 → p ∣ n → 5 ∣ p + 1 → p ∈ S := by
    intro p hp hp2 hp19 hpn h5p
    by_contra hpS
    have mp : p ∈ P := (hmem p).mpr ⟨hp, hp2, hpn, hpS⟩
    exact hp19 (hunique 5 (by decide) (by decide) (small (by decide)) p mp 19 m19 h5p (by decide))
  have hsd : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 2 ^ padicValNat 2 n + 1 → p ∣ n := by
    intro p hp hp2 hd
    by_cases h : p ∈ S
    · exact (dvd_pow_self p (by decide : 2 ≠ 0)).trans ((hS p).mp h).2.2
    · exact ((hmem p).mp (hseed p hp hp2 h hd)).2.2.1
  refine ⟨hsd, ?_, hc3, hc5⟩
  intro p hp hp2 hp5 hd hr
  exact hc3 p hp hp2 hp5 (hsd p hp hp2 hd) (by omega)

theorem seed_forces_769 (a : ℕ) (h : a % 128 = 64) (h3 : 3 ∣ a) :
    769 ∣ 2 ^ a + 1 := by
  have ha : a = 192 * (2 * (a / 384) + 1) := by omega
  have hodd : Odd (2 * (a / 384) + 1) := ⟨a / 384, rfl⟩
  have hd := Odd.nat_add_dvd_pow_add_pow (2 ^ 192) 1 hodd
  rw [one_pow, ← pow_mul, ← ha] at hd
  exact (by decide : 769 ∣ 2 ^ 192 + 1).trans hd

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

theorem four_from_components {D B C z r : ℕ} {S : Finset ℕ}
    (hroot : ∀ p : ℕ, p.Prime → p ∣ D → p % 3 = 2 → p ∈ S)
    (hB : B ∣ D) (hC : C ∣ D) (hzD : z ∣ D)
    (hB3 : B % 3 = 2) (hC3 : C % 3 = 2)
    (hzp : z.Prime) (hz3 : z % 3 = 2)
    (hBC : B.Coprime C) (hzB : ¬ z ∣ B) (hzC : ¬ z ∣ C)
    (hr : r ∈ S) (hr3 : r % 3 = 1) : z ∈ S ∧ 4 ≤ S.card := by
  obtain ⟨p, hp, hpB, hp3⟩ := exists_prime_mod3 B hB3
  obtain ⟨q, hq, hqC, hq3⟩ := exists_prime_mod3 C hC3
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
  have sub : ({r, z, p, q} : Finset ℕ) ⊆ S := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hr, hzS, hpS, hqS⟩
  have sz : ({r, z, p, q} : Finset ℕ).card = 4 := by
    simp [Finset.card_insert_of_notMem, hrz, hrp, hrq, hzp', hzq, hpq]
  exact ⟨hzS, sz ▸ Finset.card_le_card sub⟩

theorem seed_card_lower {a D z : ℕ} {S : Finset ℕ}
    (hD : D ∣ 2 ^ a + 1) (hzp : z.Prime)
    (hroot : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ∣ 2 ^ a + 1 → p % 3 = 2 → p ∈ S)
    (hfermat : ∃ r ∈ S, r % 3 = 1)
    (cert : let B : ℕ := 2 ^ 64 + 1
            let C := D / (B * z)
            B ∣ D ∧ C ∣ D ∧ z ∣ D ∧ C % 3 = 2 ∧ z % 3 = 2 ∧
              B.Coprime C ∧ ¬ z ∣ B ∧ ¬ z ∣ C ∧ ¬ 2 ∣ D ∧ ¬ 5 ∣ D) :
    z ∈ S ∧ 4 ≤ S.card := by
  obtain ⟨hB, hC, hzD, hC3, hz3, hcop, hzb, hzc, h2, h5⟩ := cert
  obtain ⟨r, hr, hr3⟩ := hfermat
  have root : ∀ p : ℕ, p.Prime → p ∣ D → p % 3 = 2 → p ∈ S := by
    intro p hp hd h3
    exact hroot p hp (fun h => h2 (h ▸ hd)) (fun h => h5 (h ▸ hd)) (hd.trans hD) h3
  exact four_from_components root hB hC hzD (by decide) hC3 hzp hz3 hcop hzb hzc hr hr3

theorem member_floor {S : Finset ℕ} {z : ℕ} (hz : z ∈ S)
    (hadm : ∀ w ∈ S, S.card + 3 ≤ w)
    (hprod : ∏ w ∈ S, (((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    2101 * (S.card + 3) ≤ 4 * (z + 1) := by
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
  have hc : 2101 * ((S.card : ℚ) + 3) ≤ 4 * ((z : ℚ) + 1) := by linarith
  exact_mod_cast hc

set_option maxRecDepth 8192 in
theorem thirteen_impossible {a : ℕ} {S : Finset ℕ} (ha : a % 128 = 64)
    (hroot : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ∣ 2 ^ a + 1 → p % 3 = 2 → p ∈ S)
    (hfermat : ∃ r ∈ S, r % 3 = 1)
    (hadm : ∀ w ∈ S, S.card + 3 ≤ w)
    (hprod : ∏ w ∈ S, (((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    ¬ 13 ∣ a := by
  intro h13
  have hd := seed_factor ha (by decide : Odd 13) h13
  obtain ⟨hz, hfour⟩ := seed_card_lower (z := 3329) hd (by norm_num) hroot hfermat
    (by decide +kernel)
  have hfl := member_floor hz hadm hprod
  omega

set_option maxRecDepth 8192 in
theorem card3_coprime_extra {a : ℕ} {S : Finset ℕ} (ha : a % 128 = 64)
    (hcard3 : S.card = 3)
    (hroot : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ∣ 2 ^ a + 1 → p % 3 = 2 → p ∈ S)
    (hfermat : ∃ r ∈ S, r % 3 = 1) :
    ¬ 5 ∣ a ∧ ¬ 23 ∣ a ∧ ¬ 31 ∣ a := by
  refine ⟨?_, ?_, ?_⟩
  · intro h5a
    have hd := seed_factor ha (by decide : Odd 5) h5a
    obtain ⟨_, hc⟩ := seed_card_lower (z := 286721) hd (by norm_num) hroot hfermat
      (by decide +kernel)
    omega
  · intro h23a
    have hd := seed_factor ha (by decide : Odd 23) h23a
    obtain ⟨_, hc⟩ := seed_card_lower (z := 11777) hd (by norm_num) hroot hfermat
      (by decide +kernel)
    omega
  · intro h31a
    have hd := seed_factor ha (by decide : Odd 31) h31a
    obtain ⟨_, hc⟩ := seed_card_lower (z := 7937) hd (by norm_num) hroot hfermat
      (by decide +kernel)
    omega

theorem term_pow11_le {z k : ℕ} (hk : 53 ≤ k) (hz1 : 29000 ≤ z) (hz2 : k + 3 ≤ z) :
    (1 + 5 / (z : ℚ)) ^ 11 ≤ ((z : ℚ) + 1) / ((z : ℚ) - 2 - (k : ℚ)) := by
  have hzq : (29000 : ℚ) ≤ z := by exact_mod_cast hz1
  have hkq : (53 : ℚ) ≤ k := by exact_mod_cast hk
  have hk3q : (k : ℚ) + 3 ≤ z := by exact_mod_cast hz2
  have hzpos : (0 : ℚ) < z := by linarith
  have hden : (0 : ℚ) < (z : ℚ) - 2 - (k : ℚ) := by linarith
  let t : ℚ := (z : ℚ) - 29000
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have hid : (z : ℚ) ^ 10 * ((z : ℚ) + 56) - ((z : ℚ) + 5) ^ 11 =
      400749586442467891390963245931139462841796875 +
      138878063309752766947098628003535048828125 * t +
      21656876106627389578882714704970703125 * t ^ 2 +
      2001259368021015988162321810546875 * t ^ 3 +
      121358319532729942297005468750 * t ^ 4 +
      5046244941812167530281250 * t ^ 5 +
      145711594780629806250 * t ^ 6 +
      2885045714793750 * t ^ 7 +
      37486104375 * t ^ 8 +
      288625 * t ^ 9 +
      t ^ 10 := by
    dsimp [t]; ring
  have hpoly : ((z : ℚ) + 5) ^ 11 ≤ (z : ℚ) ^ 10 * ((z : ℚ) + 56) := by
    have hnn : 0 ≤ (z : ℚ) ^ 10 * ((z : ℚ) + 56) - ((z : ℚ) + 5) ^ 11 := by
      rw [hid]; positivity
    linarith
  have hstep1 : (1 + 5 / (z : ℚ)) ^ 11 ≤ ((z : ℚ) + 56) / (z : ℚ) := by
    have heq1 : 1 + 5 / (z : ℚ) = ((z : ℚ) + 5) / (z : ℚ) := by
      field_simp [hzpos.ne']
    rw [heq1, div_pow, div_le_div_iff₀ (pow_pos hzpos 11) hzpos]
    calc
      ((z : ℚ) + 5) ^ 11 * (z : ℚ) ≤ (z : ℚ) ^ 10 * ((z : ℚ) + 56) * (z : ℚ) :=
        mul_le_mul_of_nonneg_right hpoly hzpos.le
      _ = ((z : ℚ) + 56) * (z : ℚ) ^ 11 := by ring
  have hstep2 : ((z : ℚ) + 56) / (z : ℚ) ≤ ((z : ℚ) + 1) / ((z : ℚ) - 2 - (k : ℚ)) := by
    rw [div_le_div_iff₀ hzpos hden]
    nlinarith
  exact hstep1.trans hstep2

theorem card_bounds {S : Finset ℕ} (hP : 274177 ∈ S) (hQ : 67280421310721 ∈ S)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hthick : 5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) :
    3 ≤ S.card ∧ S.card ≤ 52 := by
  let S1 := S.erase 274177
  have hQ1 : 67280421310721 ∈ S1 := Finset.mem_erase.mpr ⟨by norm_num, hQ⟩
  let S2 := S1.erase 67280421310721
  have hsub2 : S2 ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hcard1 : S1.card + 1 = S.card := Finset.card_erase_add_one hP
  have hcard2 : S2.card + 1 = S1.card := Finset.card_erase_add_one hQ1
  have hsplit : ∏ z ∈ S, (1 + 5 / (z : ℚ)) =
      (1 + 5 / (274177 : ℚ)) * ((1 + 5 / (67280421310721 : ℚ)) *
        ∏ z ∈ S2, (1 + 5 / (z : ℚ))) := by
    have e1 := (Finset.mul_prod_erase S (fun z : ℕ => 1 + 5 / (z : ℚ)) hP).symm
    have e2 := (Finset.mul_prod_erase S1 (fun z : ℕ => 1 + 5 / (z : ℚ)) hQ1).symm
    dsimp [S1, S2] at e1 e2 ⊢
    rw [e1, e2]
  let c0 : ℚ := (5001 / 5000) /
    ((1 + 5 / (274177 : ℚ)) * (1 + 5 / (67280421310721 : ℚ)))
  have hc0_lt : c0 < ∏ z ∈ S2, (1 + 5 / (z : ℚ)) := by
    have hpos : (0 : ℚ) < (1 + 5 / (274177 : ℚ)) * (1 + 5 / (67280421310721 : ℚ)) := by norm_num
    rw [div_lt_iff₀ hpos]
    linarith [hthick, hsplit]
  have hlo : 3 ≤ S.card := by
    by_contra hlt
    have h0 : S2.card = 0 := by omega
    rw [Finset.card_eq_zero.mp h0, Finset.prod_empty] at hc0_lt
    have hbad : ¬ (c0 < 1) := by dsimp [c0]; norm_num
    exact hbad hc0_lt
  refine ⟨hlo, ?_⟩
  by_contra hgt
  have hk53 : 53 ≤ S.card := by omega
  have hz_ge : ∀ z ∈ S, 29000 ≤ z := by
    intro z hz
    have hfl := member_floor hz (fun w hw => (hadm1 w hw).2) hadm2
    omega
  have hc0_nonneg : (0 : ℚ) ≤ c0 := by dsimp [c0]; positivity
  have hpow_lt : c0 ^ 11 ≤ (∏ z ∈ S2, (1 + 5 / (z : ℚ))) ^ 11 :=
    pow_le_pow_left₀ hc0_nonneg hc0_lt.le 11
  rw [← Finset.prod_pow] at hpow_lt
  have hprod_step : ∏ z ∈ S2, (1 + 5 / (z : ℚ)) ^ 11 ≤
      ∏ z ∈ S2, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) := by
    refine Finset.prod_le_prod (fun z hz => by positivity) (fun z hz => ?_)
    exact term_pow11_le hk53 (hz_ge z (hsub2 hz)) (hadm1 z (hsub2 hz)).2
  have hone : ∀ w ∈ S, (1 : ℚ) ≤ ((w : ℚ) + 1) / ((w : ℚ) - 2 - (S.card : ℚ)) := by
    intro w hw
    have h := (show (S.card : ℚ) + 3 ≤ w by exact_mod_cast (hadm1 w hw).2)
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hsub_prod : ∏ z ∈ S2, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) :=
    Finset.prod_le_prod_of_subset_of_one_le hsub2
      (fun w hw => zero_le_one.trans (hone w (hsub2 hw)))
      (fun w hw _ => hone w hw)
  have hchain : c0 ^ 11 ≤ 2101 / 2097 :=
    hpow_lt.trans (hprod_step.trans (hsub_prod.trans hadm2))
  have hnum : (2101 : ℚ) / 2097 < c0 ^ 11 := by dsimp [c0]; norm_num
  linarith

theorem card_three_characterization {S : Finset ℕ}
    (hS_prime : ∀ z ∈ S, z.Prime)
    (hP : 274177 ∈ S) (hQ : 67280421310721 ∈ S)
    (hadm1 : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hthick : 5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)))
    (hcard3 : S.card = 3) :
    ∃ w : ℕ, w.Prime ∧ 3188 ≤ w ∧ w ≤ 27508 ∧ S = {274177, 67280421310721, w} := by
  let S1 := S.erase 274177
  have hQ1 : 67280421310721 ∈ S1 := Finset.mem_erase.mpr ⟨by norm_num, hQ⟩
  let S2 := S1.erase 67280421310721
  have hcard1 : S1.card + 1 = S.card := Finset.card_erase_add_one hP
  have hcard2 : S2.card + 1 = S1.card := Finset.card_erase_add_one hQ1
  have hS2_one : S2.card = 1 := by omega
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hS2_one
  have hw_mem2 : w ∈ S2 := by rw [hw_eq]; simp
  have hw_neQ : w ≠ 67280421310721 := (Finset.mem_erase.mp hw_mem2).1
  have hw_mem1 : w ∈ S1 := (Finset.mem_erase.mp hw_mem2).2
  have hw_neP : w ≠ 274177 := (Finset.mem_erase.mp hw_mem1).1
  have hw_mem : w ∈ S := (Finset.mem_erase.mp hw_mem1).2
  have hS_eq : S = {274177, 67280421310721, w} := by
    have e1 : insert 274177 S1 = S := Finset.insert_erase hP
    have e2 : insert 67280421310721 S2 = S1 := Finset.insert_erase hQ1
    rw [← e1, ← e2, hw_eq]
  refine ⟨w, hS_prime w hw_mem, ?_, ?_, hS_eq⟩
  · have hw128 : 128 ≤ w := (hadm1 w hw_mem).1
    have hwq : (128 : ℚ) ≤ w := by exact_mod_cast hw128
    let f : ℕ → ℚ := fun z => ((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))
    have hone : ∀ z ∈ S, (1 : ℚ) ≤ f z := by
      intro z hz
      have h := (show (S.card : ℚ) + 3 ≤ z by exact_mod_cast (hadm1 z hz).2)
      dsimp [f]
      rw [le_div_iff₀ (by linarith)]
      linarith
    have hsub : ({274177, w} : Finset ℕ) ⊆ S := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hP
      · exact hw_mem
    have hpair : ∏ z ∈ ({274177, w} : Finset ℕ), f z ≤ ∏ z ∈ S, f z :=
      Finset.prod_le_prod_of_subset_of_one_le hsub
        (fun z hz => zero_le_one.trans (hone z (hsub hz)))
        (fun z hz _ => hone z hz)
    rw [Finset.prod_pair hw_neP.symm] at hpair
    have hle : f 274177 * f w ≤ 2101 / 2097 := hpair.trans hadm2
    dsimp [f] at hle
    rw [hcard3] at hle
    push_cast at hle
    have hdenw : (0 : ℚ) < (w : ℚ) - 2 - 3 := by linarith
    have hmul : ((274177 : ℚ) + 1) / ((274177 : ℚ) - 2 - 3) * ((w : ℚ) + 1) ≤
        (2101 / 2097) * ((w : ℚ) - 2 - 3) := by
      have h' : ((274177 : ℚ) + 1) / ((274177 : ℚ) - 2 - 3) * ((w : ℚ) + 1) / ((w : ℚ) - 2 - 3) ≤
          2101 / 2097 := by
        simpa [mul_div_assoc] using hle
      exact (div_le_iff₀ hdenw).mp h'
    have hw_gt : (3187 : ℚ) < w := by linarith
    have hw_nat : 3187 < w := by exact_mod_cast hw_gt
    omega
  · by_contra hgt
    have hw27509 : 27509 ≤ w := by omega
    have hwq : (27509 : ℚ) ≤ w := by exact_mod_cast hw27509
    have hsplit : ∏ z ∈ S, (1 + 5 / (z : ℚ)) =
        (1 + 5 / (274177 : ℚ)) * ((1 + 5 / (67280421310721 : ℚ)) * (1 + 5 / (w : ℚ))) := by
      rw [hS_eq]
      rw [Finset.prod_insert (by simp [hw_neP.symm]),
          Finset.prod_insert (by simp [hw_neQ.symm]), Finset.prod_singleton]
      norm_num
    have hw_inv : 1 + 5 / (w : ℚ) ≤ 1 + 5 / (27509 : ℚ) := by
      have hdiv : 5 / (w : ℚ) ≤ 5 / (27509 : ℚ) :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) hwq
      linarith
    have hprod_le : ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤
        (1 + 5 / (274177 : ℚ)) * ((1 + 5 / (67280421310721 : ℚ)) * (1 + 5 / (27509 : ℚ))) := by
      rw [hsplit]
      have hp1 : (0 : ℚ) ≤ 1 + 5 / (274177 : ℚ) := by norm_num
      have hp2 : (0 : ℚ) ≤ 1 + 5 / (67280421310721 : ℚ) := by norm_num
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw_inv hp2) hp1
    have hcap : (1 + 5 / (274177 : ℚ)) *
        ((1 + 5 / (67280421310721 : ℚ)) * (1 + 5 / (27509 : ℚ))) ≤ 5001 / 5000 := by norm_num
    linarith [hthick, hprod_le, hcap]

theorem even_of_not_odd {e : ℕ} (h : ¬ Odd e) : Even e := by
  rw [Nat.even_iff, Nat.odd_iff] at *
  omega

theorem not_eq_of_triple {x w : ℕ} (hw : w ≤ 27508) (hgt : 27508 < x)
    (hne1 : x ≠ 274177) (hne2 : x ≠ 67280421310721)
    (hx : x = 274177 ∨ x = 67280421310721 ∨ x = w) : False := by
  omega

theorem four_le_of_three_le_ne {k : ℕ} (h3 : 3 ≤ k) (hne : k ≠ 3) : 4 ≤ k := by
  omega

theorem floor_3676_of_four_le {k z : ℕ} (hk : 4 ≤ k) (hfl : 2101 * (k + 3) ≤ 4 * (z + 1)) :
    3676 ≤ z := by
  omega

theorem p_mult_div8_of_card3 {n w : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hm : 274177 ^ 2 ∣ n)
    (hc3 : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 → p ∣ n → 3 ∣ p + 1 → p ∈ S)
    (hc5 : ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 19 → p ∣ n → 5 ∣ p + 1 → p ∈ S)
    (h8 : n.factorization 274177 % 8 ≠ 4)
    (hw_hi : w ≤ 27508)
    (hS_eq : S = {274177, 67280421310721, w}) :
    8 ∣ n.factorization 274177 := by
  have hp : Nat.Prime 274177 := by norm_num
  have hdiv : 274177 ∣ n := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hm
  have heven : Even (n.factorization 274177) := by
    apply even_of_not_odd
    intro hodd
    have hd1 : 274177 + 1 ∣ 274177 ^ n.factorization 274177 + 1 := by
      simpa using Odd.nat_add_dvd_pow_add_pow 274177 1 hodd
    have hd2 : 137089 ∣ 274177 ^ n.factorization 274177 + 1 :=
      (by decide : 137089 ∣ 274177 + 1).trans hd1
    have h137n : 137089 ∣ n :=
      oddPrimeFromPower hn hp hdiv (by norm_num) (by decide) hd2
    have h137S : 137089 ∈ S :=
      hc5 137089 (by norm_num) (by decide) (by decide) h137n (by decide)
    rw [hS_eq] at h137S
    simp only [Finset.mem_insert, Finset.mem_singleton] at h137S
    exact not_eq_of_triple hw_hi (by decide) (by decide) (by decide) h137S
  have h4 : n.factorization 274177 % 4 ≠ 2 := by
    intro hmod4
    have hd : 805109 ∣ 274177 ^ n.factorization 274177 + 1 :=
      fromResidue (d := 2) hmod4 (by norm_num)
    have h805n : 805109 ∣ n :=
      oddPrimeFromPower hn hp hdiv (by norm_num) (by decide) hd
    have h805S : 805109 ∈ S :=
      hc3 805109 (by norm_num) (by decide) (by decide) h805n (by decide)
    rw [hS_eq] at h805S
    simp only [Finset.mem_insert, Finset.mem_singleton] at h805S
    exact not_eq_of_triple hw_hi (by decide) (by decide) (by decide) h805S
  exact div8_of_even heven h4 h8

/-- Three-prime kernel branch: S = {274177, 67280421310721, w} with 3188 <= w <= 27508,
8 dividing both fixed multiplicities, and padicValNat 2 n coprime to 139035 = 3*5*13*23*31. -/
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
    padicValNat 2 n % 128 = 64 →
    274177 ^ 2 ∣ n →
    n.factorization 274177 % 32 ≠ 16 →
    n.factorization 274177 % 64 ≠ 32 →
    n.factorization 274177 % 128 ≠ 64 →
    (∃ w : ℕ, w.Prime ∧ 3188 ≤ w ∧ w ≤ 27508 ∧ S = {274177, 67280421310721, w}) →
    8 ∣ n.factorization 274177 →
    8 ∣ n.factorization 67280421310721 →
    (padicValNat 2 n).Coprime 139035 →
    padicValNat 2 n ≤ A

/-- Larger-kernel branch: 4 <= S.card <= 52 with all kernel primes >= 3676,
67280421310721 in S with multiplicity divisible by 8, and padicValNat 2 n coprime to 39 = 3*13. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 3676 ≤ z ∧ S.card + 3 ≤ z) →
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
    4 ≤ S.card → S.card ≤ 52 →
    padicValNat 2 n % 128 = 64 →
    274177 ^ 2 ∣ n →
    67280421310721 ∈ S →
    8 ∣ n.factorization 67280421310721 →
    n.factorization 274177 % 8 ≠ 4 →
    n.factorization 274177 % 32 ≠ 16 →
    n.factorization 274177 % 64 ≠ 32 →
    n.factorization 274177 % 128 ≠ 64 →
    (padicValNat 2 n).Coprime 39 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  classical
  rintro ⟨A₁, hA₁⟩ ⟨A₂, hA₂⟩
  refine ⟨max A₁ A₂, ?_⟩
  intro n hn hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h223 h607 h48
    hthick hcard2 ha hm hP8 hP32 hP64 hP128
  have heven2 : 2 ∣ n := dvd_of_one_le_padicValNat ((by decide : 1 ≤ 48).trans h48)
  obtain ⟨hseed, hroot, hc3, hc5⟩ :=
    companion_facts hn hS (fun z hz => (hadm1 z hz).1) heven2 h5 h19
  have hPmem : 274177 ∈ S := (hS 274177).mpr ⟨by norm_num, by decide, hm⟩
  have hF6 : 2 ^ 64 + 1 ∣ 2 ^ padicValNat 2 n + 1 :=
    fromResidue (b := 2) (d := 64) ha dvd_rfl
  have hQseed : 67280421310721 ∣ 2 ^ padicValNat 2 n + 1 :=
    (by norm_num : 67280421310721 ∣ 2 ^ 64 + 1).trans hF6
  have hQmem : 67280421310721 ∈ S :=
    hroot 67280421310721 prime_67280421310721 (by decide) (by decide) hQseed (by norm_num)
  have hQsq : 67280421310721 ^ 2 ∣ n := ((hS 67280421310721).mp hQmem).2.2
  have hQeven : Even (n.factorization 67280421310721) := by
    have hNS := hN S Subset.rfl (fun z hz => ⟨((hS z).mp hz).1, hadm1 z hz⟩) hadm2
    exact hNS.2 67280421310721 hQmem (by norm_num)
  have blocked (p : ℕ) (hp : p.Prime) (hlt : p < 2100)
      (hne : ¬ (p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 19 ∨ p = 31 ∨ p = 223 ∨ p = 607)) :
      ¬ p ∣ n := fun hd => hne (hsmall p hp hd hlt)
  have hQ4 : n.factorization 67280421310721 % 4 ≠ 2 :=
    forbiddenResidue (d := 2) hn prime_67280421310721 hQsq (by norm_num : Nat.Prime 13)
      (by decide) (blocked 13 (by norm_num) (by decide) (by decide)) (by norm_num)
  have hQ8_ne : n.factorization 67280421310721 % 8 ≠ 4 :=
    forbiddenResidue (d := 4) hn prime_67280421310721 hQsq (by norm_num : Nat.Prime 17)
      (by decide) (blocked 17 (by norm_num) (by decide) (by decide)) (by norm_num)
  have hQdiv8 : 8 ∣ n.factorization 67280421310721 := div8_of_even hQeven hQ4 hQ8_ne
  obtain ⟨hcard_lo, hcard_hi⟩ := card_bounds hPmem hQmem hadm1 hadm2 hthick
  have hfermat : ∃ r ∈ S, r % 3 = 1 := ⟨274177, hPmem, by decide⟩
  have hno3 : ¬ 3 ∣ padicValNat 2 n := by
    intro h3a
    have h769 := hseed 769 (by norm_num) (by decide) (seed_forces_769 _ ha h3a)
    exact blocked 769 (by norm_num) (by decide) (by decide) h769
  have hno13 : ¬ 13 ∣ padicValNat 2 n :=
    thirteen_impossible ha hroot hfermat (fun z hz => (hadm1 z hz).2) hadm2
  have cop {p : ℕ} (hp : p.Prime) (hd : ¬ p ∣ padicValNat 2 n) : (padicValNat 2 n).Coprime p :=
    (hp.coprime_iff_not_dvd.mpr hd).symm
  have hcop39 : (padicValNat 2 n).Coprime 39 :=
    (cop (by decide) hno3).mul_right (cop (by decide) hno13)
  by_cases hc3_eq : S.card = 3
  · obtain ⟨w, hwp, hw_lo, hw_hi, hS_eq⟩ :=
      card_three_characterization (fun z hz => ((hS z).mp hz).1) hPmem hQmem hadm1 hadm2 hthick hc3_eq
    obtain ⟨hno5, hno23, hno31⟩ := card3_coprime_extra ha hc3_eq hroot hfermat
    have hcop139035 : (padicValNat 2 n).Coprime 139035 :=
      (((hcop39.mul_right (cop (by decide) hno5)).mul_right
        (cop (by decide) hno23)).mul_right (cop (by decide) hno31))
    have hPdiv8 : 8 ∣ n.factorization 274177 :=
      p_mult_div8_of_card3 hn hm hc3 hc5 hP8 hw_hi hS_eq
    exact (hA₁ n hn hsq S hS hadm1 hadm2 h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h223 h607 h48
      hthick ha hm hP32 hP64 hP128 ⟨w, hwp, hw_lo, hw_hi, hS_eq⟩ hPdiv8 hQdiv8 hcop139035).trans
      (le_max_left _ _)
  · have hc4 : 4 ≤ S.card := four_le_of_three_le_ne hcard_lo hc3_eq
    have hadm3676 : ∀ z ∈ S, 3676 ≤ z ∧ S.card + 3 ≤ z := by
      intro z hz
      have hfl := member_floor hz (fun w hw => (hadm1 w hw).2) hadm2
      exact ⟨floor_3676_of_four_le hc4 hfl, (hadm1 z hz).2⟩
    exact (hA₂ n hn hsq S hS hadm3676 hadm2 h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h223 h607 h48
      hthick hc4 hcard_hi ha hm hQmem hQdiv8 hP8 hP32 hP64 hP128 hcop39).trans
      (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
