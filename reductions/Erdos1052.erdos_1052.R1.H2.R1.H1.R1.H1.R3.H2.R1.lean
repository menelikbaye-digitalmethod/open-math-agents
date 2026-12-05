import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3

/-!
# Depth-4 reduction of H2 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R3

Pure 3-core (`z = 3`), `e % 4 = 2`, `42 <= e`, `5 | 1 + 3^e`.

Proved unconditionally in `main`:
1. Verified Pratt/Lucas primality table certifying all 40 large primes needed for the
   `1 + 3^d` and `2^d + 1` successor-chain exclusions (up to `6700417`).
2. 16 new primitive `d = 2 mod 4` exponent exclusions (`e % (2*d) != d`) beyond the parent set.
3. 46 primitive `2^d + 1` exclusions (`padicValNat 2 n % (2*d) != d`) combining general `z = 3`
   chains with `5 | 1 + 3^e` collisions — in particular proving `padicValNat 2 n % 4 != 2`,
   `padicValNat 2 n % 64 != 32` (via `6700417 -> 3350209 -> 5`), and `padicValNat 2 n % 128 != 64`
   (via `274177 -> 137089 -> 5`).
4. Clean disjoint split on `padicValNat 2 n` (`a % 4 != 2` leaves only `Odd a` or `4 | a`):
   - `H1`: `Odd (padicValNat 2 n)`
   - `H2`: `padicValNat 2 n % 8 = 4` (forcing `17 | n`)
   - `H3`: `padicValNat 2 n % 16 = 8` (forcing `{257, 43, 11} | n`)
   - `H4`: `16 | padicValNat 2 n` with `a % 32 = 16 -> {65537, 331, 83, 7, 11} | n` and `a % 64 != 32`, `a % 128 != 64`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one prime_dvd_prime_pow
  one_add_pow_dvd_of_odd_mul S_sq)
open scoped BigOperators

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    42 ≤ n.factorization 3 → n.factorization 3 % 4 = 2 →
    (∀ d ∈ ({58, 74, 86, 134, 146, 194, 218, 226, 254, 262, 326, 386, 394, 398, 478, 482} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    Odd (padicValNat 2 n) →
    (∀ d ∈ ({2, 9, 11, 12, 13, 20, 21, 24, 25, 29, 32, 35, 44, 48, 51, 56, 59, 64, 68, 69, 73, 76, 83, 85, 89, 95, 97, 111, 112, 113, 115, 116, 119, 123, 131, 133, 137, 149, 152, 155, 157, 173, 181, 185, 196, 200} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    5 ∣ 1 + 3 ^ n.factorization 3 → 5 ∣ n →
    padicValNat 2 n = ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p).factorization 2 →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    42 ≤ n.factorization 3 → n.factorization 3 % 4 = 2 →
    (∀ d ∈ ({58, 74, 86, 134, 146, 194, 218, 226, 254, 262, 326, 386, 394, 398, 478, 482} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    padicValNat 2 n % 8 = 4 →
    (∀ d ∈ ({2, 9, 11, 12, 13, 20, 21, 24, 25, 29, 32, 35, 44, 48, 51, 56, 59, 64, 68, 69, 73, 76, 83, 85, 89, 95, 97, 111, 112, 113, 115, 116, 119, 123, 131, 133, 137, 149, 152, 155, 157, 173, 181, 185, 196, 200} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    5 ∣ 1 + 3 ^ n.factorization 3 → 5 ∣ n → 17 ∣ n →
    padicValNat 2 n = ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p).factorization 2 →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    42 ≤ n.factorization 3 → n.factorization 3 % 4 = 2 →
    (∀ d ∈ ({58, 74, 86, 134, 146, 194, 218, 226, 254, 262, 326, 386, 394, 398, 478, 482} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    padicValNat 2 n % 16 = 8 →
    (∀ d ∈ ({2, 9, 11, 12, 13, 20, 21, 24, 25, 29, 32, 35, 44, 48, 51, 56, 59, 64, 68, 69, 73, 76, 83, 85, 89, 95, 97, 111, 112, 113, 115, 116, 119, 123, 131, 133, 137, 149, 152, 155, 157, 173, 181, 185, 196, 200} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    5 ∣ 1 + 3 ^ n.factorization 3 → 5 ∣ n →
    (∀ q ∈ ({11, 43, 257} : Finset ℕ), q ∣ n) →
    padicValNat 2 n = ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p).factorization 2 →
    padicValNat 2 n ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    42 ≤ n.factorization 3 → n.factorization 3 % 4 = 2 →
    (∀ d ∈ ({58, 74, 86, 134, 146, 194, 218, 226, 254, 262, 326, 386, 394, 398, 478, 482} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    16 ∣ padicValNat 2 n →
    (padicValNat 2 n % 32 = 16 → ∀ q ∈ ({7, 11, 83, 331, 65537} : Finset ℕ), q ∣ n) →
    (padicValNat 2 n % 32 = 16 ∨ 128 ∣ padicValNat 2 n) →
    (∀ d ∈ ({2, 9, 11, 12, 13, 20, 21, 24, 25, 29, 32, 35, 44, 48, 51, 56, 59, 64, 68, 69, 73, 76, 83, 85, 89, 95, 97, 111, 112, 113, 115, 116, 119, 123, 131, 133, 137, 149, 152, 155, 157, 173, 181, 185, 196, 200} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    5 ∣ 1 + 3 ^ n.factorization 3 → 5 ∣ n →
    padicValNat 2 n = ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p).factorization 2 →
    padicValNat 2 n ≤ A

-- Section 1. Fast MSB modular exponentiation, Pratt primality, and unified collision engine.

theorem tpd {d m : ℕ} (h : m % (2 * d) = d) : 2 ^ d + 1 ∣ 2 ^ m + 1 := by
  have := one_add_pow_dvd_of_odd_mul (z := 2) h
  rwa [add_comm 1 (2 ^ d), add_comm 1 (2 ^ m)] at this

theorem prime_of_no_small_dvd {p : ℕ}
    (hok : (decide (2 ≤ p) && decide (p < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (p ≤ d) || (p % d != 0))) = true) : p.Prime := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨hp2, hplt⟩, hall⟩ := hok
  by_contra hnp
  have hmf_p : p.minFac.Prime := Nat.minFac_prime (by omega)
  have hmf_d : p.minFac ∣ p := Nat.minFac_dvd p
  have hmf_lt : p.minFac < p := lt_of_le_of_ne (Nat.minFac_le (by omega)) (fun he => hnp (he ▸ hmf_p))
  have hmf_sq : p.minFac * p.minFac ≤ p := by
    obtain ⟨m, hm⟩ := hmf_d
    have hm2 : 2 ≤ m := by
      rcases (by omega : m = 0 ∨ m = 1 ∨ 2 ≤ m) with rfl | rfl | h2
      · omega
      · simp at hm; exact absurd (hm ▸ hmf_p) hnp
      · exact h2
    have hle : p.minFac ≤ m := Nat.minFac_le_of_dvd hm2 ⟨p.minFac, by linarith⟩
    nlinarith
  have hmf_47 : p.minFac < 47 := by nlinarith
  have hmem : p.minFac ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ) := by
    have hm2 : 2 ≤ p.minFac := hmf_p.two_le
    interval_cases h : p.minFac <;> first | decide | norm_num at hmf_p
  have hbad := List.all_eq_true.mp hall p.minFac hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hbad
  rcases hbad with hle | hnd
  · omega
  · exact hnd (Nat.mod_eq_zero_of_dvd hmf_d)

theorem prime_of_small_or_big {p : ℕ} {bigP : List ℕ} (hbigP : ∀ q ∈ bigP, q.Prime)
    (hok : ((decide (2 ≤ p) && decide (p < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (p ≤ d) || (p % d != 0))) || bigP.contains p) = true) : p.Prime := by
  rcases (Bool.or_eq_true _ _).mp hok with hs | hb
  · exact prime_of_no_small_dvd hs
  · exact hbigP p (by simpa [List.contains_eq_mem] using hb)

theorem pow_mod_msb_aux (p a : ℕ) (hp : 1 < p) :
    ∀ (k e : ℕ), e < 2 ^ k →
      let out := (List.range k).foldr
        (fun i acc => (acc ^ 2 * (if (e / 2 ^ i) % 2 == 1 then a else 1)) % p) 1
      out < p ∧ out ≡ a ^ e [MOD p] := by
  intro k
  induction k with
  | zero =>
    intro e he
    have he0 : e = 0 := by omega
    subst he0
    simp only [List.range_zero, List.foldr_nil, pow_zero]
    exact ⟨hp, Nat.ModEq.refl 1⟩
  | succ k ih =>
    intro e he
    rw [List.range_succ_eq_map, List.foldr_cons, List.foldr_map]
    have he2 : e / 2 < 2 ^ k := by rw [pow_succ'] at he; omega
    have hfun : (fun i acc => (acc ^ 2 * (if (e / 2 ^ (i + 1)) % 2 == 1 then a else 1)) % p) =
        (fun i acc => (acc ^ 2 * (if ((e / 2) / 2 ^ i) % 2 == 1 then a else 1)) % p) := by
      funext i acc
      rw [Nat.div_div_eq_div_mul, pow_succ' 2 i]
    dsimp only
    rw [hfun]
    have hih := ih (e / 2) he2
    dsimp only at hih
    set r := (List.range k).foldr (fun i acc => (acc ^ 2 * (if ((e / 2) / 2 ^ i) % 2 == 1 then a else 1)) % p) 1
    refine ⟨Nat.mod_lt _ (by omega), (Nat.mod_modEq _ p).trans ?_⟩
    have hr2 : r ^ 2 ≡ (a ^ (e / 2)) ^ 2 [MOD p] := hih.2.pow 2
    by_cases h1 : e % 2 = 1
    · simp only [pow_zero, Nat.div_one, h1, beq_self_eq_true, ↓reduceIte]
      have hmul := hr2.mul (Nat.ModEq.refl a)
      have hexp : (a ^ (e / 2)) ^ 2 * a = a ^ e := by
        rw [← pow_mul, ← pow_succ]; congr 1; omega
      rwa [hexp] at hmul
    · have h1f : (e % 2 == 1) = false := beq_false_of_ne h1
      simp only [pow_zero, Nat.div_one, h1f, Bool.false_eq_true, ↓reduceIte, mul_one]
      have hexp : (a ^ (e / 2)) ^ 2 = a ^ e := by
        rw [← pow_mul]; congr 1; omega
      rwa [hexp] at hr2

theorem pow_mod_msb_eq {p a e k : ℕ} (hp : 1 < p) (he : e < 2 ^ k) :
    (List.range k).foldr
      (fun i acc => (acc ^ 2 * (if (e / 2 ^ i) % 2 == 1 then a else 1)) % p) 1 = a ^ e % p := by
  have haux := pow_mod_msb_aux p a hp k e he
  dsimp only at haux
  have hmod : _ % p = a ^ e % p := haux.2
  rwa [Nat.mod_eq_of_lt haux.1] at hmod

theorem dvd_one_add_pow_of_msb {m base d : ℕ} (hm : 1 < m) (hd : d < 4096)
    (hzero : ((List.range 12).foldr
      (fun i acc => (acc ^ 2 * (if (d / 2 ^ i) % 2 == 1 then base else 1)) % m) 1 + 1) % m = 0) :
    m ∣ 1 + base ^ d := by
  have heq := pow_mod_msb_eq (k := 12) (a := base) hm (by omega : d < 2 ^ 12)
  rw [heq] at hzero
  have hmod : (1 + base ^ d) % m = 0 := by
    rw [add_comm, Nat.add_mod, ← Nat.mod_mod (base ^ d) m, ← Nat.add_mod]
    exact hzero
  exact Nat.dvd_of_mod_eq_zero hmod

theorem prime_of_lucas_msb {p a : ℕ} (hp2 : 2 ≤ p) (hplt : p < 16777216)
    (hb1_res : (List.range 24).foldr
      (fun i r => (r ^ 2 * (if ((p - 1) / 2 ^ i) % 2 == 1 then a else 1)) % p) 1 = 1)
    (fac : List (ℕ × ℕ))
    (hprod : fac.foldl (fun acc it => acc * it.1 ^ it.2) 1 = p - 1)
    (hfac_p : ∀ it ∈ fac, it.1.Prime)
    (hfac_ok : fac.all (fun it =>
      (List.range 24).foldr
        (fun i r => (r ^ 2 * (if (((p - 1) / it.1) / 2 ^ i) % 2 == 1 then a else 1)) % p) 1 != 1) = true) :
    p.Prime := by
  have hp1 : 1 < p := by omega
  have ha1_mod : a ^ (p - 1) % p = 1 :=
    (pow_mod_msb_eq (k := 24) hp1 (by omega : p - 1 < 2 ^ 24)).symm.trans hb1_res
  have ha1 : (a : ZMod p) ^ (p - 1) = 1 := by
    have hmeq : a ^ (p - 1) ≡ 1 [MOD p] := by rw [Nat.ModEq, ha1_mod, Nat.mod_eq_of_lt hp1]
    have := (ZMod.natCast_eq_natCast_iff _ _ p).mpr hmeq
    push_cast at this; exact this
  apply lucas_primality p (a : ZMod p) ha1
  intro q hq hqd
  have hmem : ∃ it ∈ fac, it.1 = q := by
    have hd : q ∣ fac.foldl (fun acc it => acc * it.1 ^ it.2) 1 := hprod ▸ hqd
    have haux : ∀ (xs : List (ℕ × ℕ)) (init : ℕ),
        (∀ it ∈ xs, it.1.Prime) →
        q ∣ xs.foldl (fun acc it => acc * it.1 ^ it.2) init →
        q ∣ init ∨ ∃ it ∈ xs, it.1 = q := by
      intro xs
      induction xs with
      | nil => intro init _ h; exact Or.inl h
      | cons x rest ih =>
        intro init hxp h
        simp only [List.foldl_cons] at h
        rcases ih (init * x.1 ^ x.2) (fun it hit => hxp it (List.mem_cons_of_mem x hit)) h with h1 | ⟨it, hit, heq⟩
        · rcases hq.dvd_mul.mp h1 with hi | hx
          · exact Or.inl hi
          · have hqeq := (Nat.prime_dvd_prime_iff_eq hq (hxp x (List.mem_cons_self ..))).mp (hq.dvd_of_dvd_pow hx)
            exact Or.inr ⟨x, List.mem_cons_self .., hqeq.symm⟩
        · exact Or.inr ⟨it, List.mem_cons_of_mem x hit, heq⟩
    rcases haux fac 1 hfac_p hd with h1 | h2
    · exact absurd (Nat.dvd_one.mp h1) hq.ne_one
    · exact h2
  obtain ⟨⟨q0, k0⟩, hmem_fac, heq⟩ := hmem
  dsimp only at heq; subst heq
  have hok := List.all_eq_true.mp hfac_ok (q0, k0) hmem_fac
  have hne1 : (List.range 24).foldr
      (fun i r => (r ^ 2 * (if (((p - 1) / q0) / 2 ^ i) % 2 == 1 then a else 1)) % p) 1 ≠ 1 := by
    simpa [bne_iff_ne] using hok
  have hqlt : (p - 1) / q0 < 2 ^ 24 := lt_of_le_of_lt (Nat.div_le_self _ _) (by omega)
  have hmod_ne : a ^ ((p - 1) / q0) % p ≠ 1 := by
    rw [← pow_mod_msb_eq (k := 24) hp1 hqlt]; exact hne1
  intro hbad
  have hmod : a ^ ((p - 1) / q0) ≡ 1 [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ p).mp
    push_cast; exact hbad
  change a ^ ((p - 1) / q0) % p = 1 % p at hmod
  rw [Nat.mod_eq_of_lt hp1] at hmod
  exact hmod_ne hmod

theorem pratt_chunk_all_prime
    (xs : List (ℕ × ℕ × List (ℕ × ℕ))) (seen : List ℕ)
    (hseen : ∀ q ∈ seen, q.Prime)
    (hok : (xs.foldl (fun (acc : Bool × List ℕ) item =>
      let p := item.1; let a := item.2.1; let fac := item.2.2
      (acc.1 && decide (2 ≤ p) && decide (p < 16777216) &&
        ((List.range 24).foldr (fun i r => (r ^ 2 * (if ((p - 1) / 2 ^ i) % 2 == 1 then a else 1)) % p) 1 == 1) &&
        (fac.foldl (fun r it => r * it.1 ^ it.2) 1 == p - 1) &&
        fac.all (fun it =>
          ((decide (2 ≤ it.1) && decide (it.1 < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (it.1 ≤ d) || (it.1 % d != 0))) || acc.2.contains it.1) &&
          ((List.range 24).foldr (fun i r => (r ^ 2 * (if (((p - 1) / it.1) / 2 ^ i) % 2 == 1 then a else 1)) % p) 1 != 1)),
       p :: acc.2)) (true, seen)).1 = true) :
    ∀ p ∈ xs.map Prod.fst ++ seen, p.Prime := by
  induction xs generalizing seen with
  | nil => simpa using hseen
  | cons item rest ih =>
    rcases item with ⟨p, a, fac⟩
    simp only [List.foldl_cons, Bool.true_and] at hok
    have hstep : (decide (2 ≤ p) && decide (p < 16777216) &&
        ((List.range 24).foldr (fun i r => (r ^ 2 * (if ((p - 1) / 2 ^ i) % 2 == 1 then a else 1)) % p) 1 == 1) &&
        (fac.foldl (fun r it => r * it.1 ^ it.2) 1 == p - 1) &&
        fac.all (fun it =>
          ((decide (2 ≤ it.1) && decide (it.1 < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (it.1 ≤ d) || (it.1 % d != 0))) || seen.contains it.1) &&
          ((List.range 24).foldr (fun i r => (r ^ 2 * (if (((p - 1) / it.1) / 2 ^ i) % 2 == 1 then a else 1)) % p) 1 != 1))) = true := by
      by_contra hf
      have hf' := Bool.eq_false_iff.mpr hf
      rw [hf'] at hok
      have hfls : ∀ (ys : List (ℕ × ℕ × List (ℕ × ℕ))) (s : List ℕ),
          (ys.foldl (fun (acc : Bool × List ℕ) item =>
            let p0 := item.1; let a0 := item.2.1; let f0 := item.2.2
            (acc.1 && decide (2 ≤ p0) && decide (p0 < 16777216) &&
              ((List.range 24).foldr (fun i r => (r ^ 2 * (if ((p0 - 1) / 2 ^ i) % 2 == 1 then a0 else 1)) % p0) 1 == 1) &&
              (f0.foldl (fun r it => r * it.1 ^ it.2) 1 == p0 - 1) &&
              f0.all (fun it =>
                ((decide (2 ≤ it.1) && decide (it.1 < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (it.1 ≤ d) || (it.1 % d != 0))) || acc.2.contains it.1) &&
                ((List.range 24).foldr (fun i r => (r ^ 2 * (if (((p0 - 1) / it.1) / 2 ^ i) % 2 == 1 then a0 else 1)) % p0) 1 != 1)),
             p0 :: acc.2)) (false, s)).1 = false := by
        intro ys; induction ys with
        | nil => intro s; rfl
        | cons y ys2 ih2 => intro s; simp only [List.foldl_cons, Bool.false_and]; exact ih2 _
      rw [hfls] at hok; exact Bool.false_ne_true hok
    rw [hstep] at hok
    have hs1 := (Bool.and_eq_true _ _).mp hstep
    have hs2 := (Bool.and_eq_true _ _).mp hs1.1
    have hs3 := (Bool.and_eq_true _ _).mp hs2.1
    have hs4 := (Bool.and_eq_true _ _).mp hs3.1
    have hfac_all := List.all_eq_true.mp hs1.2
    have hpp : p.Prime := prime_of_lucas_msb (decide_eq_true_eq.mp hs4.1) (decide_eq_true_eq.mp hs4.2)
      (beq_iff_eq.mp hs3.2) fac (beq_iff_eq.mp hs2.2)
      (fun it hit => prime_of_small_or_big hseen ((Bool.and_eq_true _ _).mp (hfac_all it hit)).1)
      (List.all_eq_true.mpr fun it hit => ((Bool.and_eq_true _ _).mp (hfac_all it hit)).2)
    have hseen' : ∀ q ∈ p :: seen, q.Prime := by
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hqs
      · exact hpp
      · exact hseen q hqs
    have hres := ih (p :: seen) hseen' hok
    intro q hq
    simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append] at hq
    apply hres
    simp only [List.mem_append, List.mem_cons]
    rcases hq with rfl | h1 | h2
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl h1
    · exact Or.inr (Or.inr h2)

set_option maxRecDepth 8192 in
theorem pratt_all_prime : ∀ p ∈ ([2281, 2617, 2621, 2713, 2731, 2791, 2833, 3331, 3529, 3769, 4051, 4523, 4729, 5153, 5233, 5419, 5581, 5737, 6529, 6841, 7057, 7537, 10037, 11161, 12413, 13681, 15073, 15619, 17449, 27361, 30841, 41453, 43691, 59393, 61681, 65537, 137089, 274177, 3350209, 6700417] : List ℕ), p.Prime := by
  let pt : List (ℕ × ℕ × List (ℕ × ℕ)) := [
    (2281, 7, [(2, 3), (3, 1), (5, 1), (19, 1)]),
    (2617, 5, [(2, 3), (3, 1), (109, 1)]),
    (2621, 2, [(2, 2), (5, 1), (131, 1)]),
    (2713, 5, [(2, 3), (3, 1), (113, 1)]),
    (2731, 3, [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1)]),
    (2791, 6, [(2, 1), (3, 2), (5, 1), (31, 1)]),
    (2833, 5, [(2, 4), (3, 1), (59, 1)]),
    (3331, 3, [(2, 1), (3, 2), (5, 1), (37, 1)]),
    (3529, 17, [(2, 3), (3, 2), (7, 2)]),
    (3769, 7, [(2, 3), (3, 1), (157, 1)]),
    (4051, 10, [(2, 1), (3, 4), (5, 2)]),
    (4523, 5, [(2, 1), (7, 1), (17, 1), (19, 1)]),
    (4729, 17, [(2, 3), (3, 1), (197, 1)]),
    (5153, 5, [(2, 5), (7, 1), (23, 1)]),
    (5233, 10, [(2, 4), (3, 1), (109, 1)]),
    (5419, 3, [(2, 1), (3, 2), (7, 1), (43, 1)]),
    (5581, 6, [(2, 2), (3, 2), (5, 1), (31, 1)]),
    (5737, 5, [(2, 3), (3, 1), (239, 1)]),
    (6529, 7, [(2, 7), (3, 1), (17, 1)]),
    (6841, 22, [(2, 3), (3, 2), (5, 1), (19, 1)]),
    (7057, 5, [(2, 4), (3, 2), (7, 2)]),
    (7537, 7, [(2, 4), (3, 1), (157, 1)]),
    (10037, 2, [(2, 2), (13, 1), (193, 1)]),
    (11161, 7, [(2, 3), (3, 2), (5, 1), (31, 1)]),
    (12413, 2, [(2, 2), (29, 1), (107, 1)]),
    (13681, 22, [(2, 4), (3, 2), (5, 1), (19, 1)]),
    (15073, 5, [(2, 5), (3, 1), (157, 1)]),
    (15619, 7, [(2, 1), (3, 1), (19, 1), (137, 1)]),
    (17449, 14, [(2, 3), (3, 1), (727, 1)]),
    (27361, 7, [(2, 5), (3, 2), (5, 1), (19, 1)]),
    (30841, 7, [(2, 3), (3, 1), (5, 1), (257, 1)]),
    (41453, 2, [(2, 2), (43, 1), (241, 1)]),
    (43691, 6, [(2, 1), (5, 1), (17, 1), (257, 1)]),
    (59393, 5, [(2, 11), (29, 1)]),
    (61681, 29, [(2, 4), (3, 1), (5, 1), (257, 1)]),
    (65537, 3, [(2, 16)]),
    (137089, 11, [(2, 7), (3, 2), (7, 1), (17, 1)]),
    (274177, 5, [(2, 8), (3, 2), (7, 1), (17, 1)]),
    (3350209, 13, [(2, 6), (3, 1), (17449, 1)]),
    (6700417, 5, [(2, 7), (3, 1), (17449, 1)])
  ]
  have hok : (pt.foldl (fun (acc : Bool × List ℕ) item =>
    let p := item.1; let a := item.2.1; let fac := item.2.2
    (acc.1 && decide (2 ≤ p) && decide (p < 16777216) &&
      ((List.range 24).foldr (fun i r => (r ^ 2 * (if ((p - 1) / 2 ^ i) % 2 == 1 then a else 1)) % p) 1 == 1) &&
      (fac.foldl (fun r it => r * it.1 ^ it.2) 1 == p - 1) &&
      fac.all (fun it =>
        ((decide (2 ≤ it.1) && decide (it.1 < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (it.1 ≤ d) || (it.1 % d != 0))) || acc.2.contains it.1) &&
        ((List.range 24).foldr (fun i r => (r ^ 2 * (if (((p - 1) / it.1) / 2 ^ i) % 2 == 1 then a else 1)) % p) 1 != 1)),
     p :: acc.2)) (true, [])).1 = true := by decide
  have hres := pratt_chunk_all_prime pt [] (by simp) hok
  have hseq : pt.map Prod.fst ++ [] = [2281, 2617, 2621, 2713, 2731, 2791, 2833, 3331, 3529, 3769, 4051, 4523, 4729, 5153, 5233, 5419, 5581, 5737, 6529, 6841, 7057, 7537, 10037, 11161, 12413, 13681, 15073, 15619, 17449, 27361, 30841, 41453, 43691, 59393, 61681, 65537, 137089, 274177, 3350209, 6700417] := by decide
  rw [← hseq]; exact hres

theorem foldl_chain_in_P {m e base d extra : ℕ} {P : Finset ℕ} {bigP : List ℕ}
    (hbigP : ∀ p ∈ bigP, p.Prime)
    (hd : d < 4096)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hAB : (1 + base ^ d) * extra ∣ (2 ^ m + 1) * (1 + 3 ^ e))
    (l : List ℕ) (prev : ℕ) (hprev : prev = 0 ∨ prev ∈ P)
    (hok : (l.foldl (fun (acc : Bool × ℕ) y =>
      (acc.1 && ((decide (2 ≤ y) && decide (y < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (y ≤ d) || (y % d != 0))) || bigP.contains y) && (y != 2) && (y != 3) &&
        (if acc.2 == 0 then
           ((extra % y == 0) ||
            (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then base else 1)) % y) 1 + 1) % y == 0))
         else (acc.2 + 1) % y == 0), y)) (true, prev)).1 = true) :
    ∀ p, l.getLast? = some p → p ∈ P := by
  obtain ⟨F1, F2, -, -, -, -, F7, -⟩ := facts hP (prime_dvd_prime_pow Nat.prime_three) E
  induction l generalizing prev with
  | nil => intro p hp; simp at hp
  | cons y ys ih =>
    simp only [List.foldl_cons, Bool.true_and] at hok
    have hstep : (((decide (2 ≤ y) && decide (y < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (y ≤ d) || (y % d != 0))) || bigP.contains y) && (y != 2) && (y != 3) &&
        (if prev == 0 then
           ((extra % y == 0) ||
            (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then base else 1)) % y) 1 + 1) % y == 0))
         else (prev + 1) % y == 0)) = true := by
      by_contra hf
      have hf' := Bool.eq_false_iff.mpr hf
      rw [hf'] at hok
      have hfls : ∀ (xs : List ℕ) (u : ℕ),
          (xs.foldl (fun (acc : Bool × ℕ) w =>
            (acc.1 && ((decide (2 ≤ w) && decide (w < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (w ≤ d) || (w % d != 0))) || bigP.contains w) && (w != 2) && (w != 3) &&
              (if acc.2 == 0 then
                 ((extra % w == 0) ||
                  (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then base else 1)) % w) 1 + 1) % w == 0))
               else (acc.2 + 1) % w == 0), w)) (false, u)).1 = false := by
        intro xs; induction xs with
        | nil => intro u; rfl
        | cons w ws ih2 => intro u; simp only [List.foldl_cons, Bool.false_and]; exact ih2 w
      rw [hfls] at hok; exact Bool.false_ne_true hok
    rw [hstep] at hok
    have hs1 := (Bool.and_eq_true _ _).mp hstep
    have hs2 := (Bool.and_eq_true _ _).mp hs1.1
    have hs3 := (Bool.and_eq_true _ _).mp hs2.1
    have hyp : y.Prime := prime_of_small_or_big hbigP hs3.1
    have hy2 : y ≠ 2 := by simpa [bne_iff_ne] using hs3.2
    have hy3 : y ≠ 3 := by simpa [bne_iff_ne] using hs2.2
    have hyP : y ∈ P := by
      have hcond := hs1.2
      by_cases hp0 : prev = 0
      · simp only [hp0, beq_self_eq_true, ↓reduceIte] at hcond
        have hyAB : y ∣ (1 + base ^ d) * extra := by
          rcases (Bool.or_eq_true _ _).mp hcond with hex | hpw
          · exact (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hex)).trans (dvd_mul_left _ _)
          · exact (dvd_one_add_pow_of_msb hyp.one_lt hd (beq_iff_eq.mp hpw)).trans (dvd_mul_right _ _)
        rcases hyp.dvd_mul.mp (hyAB.trans hAB) with h2m | h3e
        · exact F2 y hyp hy2 (by simpa using hy3) h2m
        · exact F7 y hyp hy2 (by simpa using hy3) h3e
      · simp only [beq_false_of_ne hp0, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hcond
        exact F1 y hyp hy2 (by simpa using hy3) prev (hprev.resolve_left hp0) (Nat.dvd_of_mod_eq_zero hcond)
    intro p hp
    cases ys with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hp
      subst hp; exact hyP
    | cons w ws =>
      exact ih y (Or.inr hyP) hok p (by simpa using hp)

theorem kill_of_z3_cert {m e base d extra q : ℕ} {P : Finset ℕ} {bigP l1 l2 : List ℕ}
    (hbigP : ∀ p ∈ bigP, p.Prime)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hAB : (1 + base ^ d) * extra ∣ (2 ^ m + 1) * (1 + 3 ^ e))
    (hcert : (decide (d < 4096) && ((decide (2 ≤ q) && decide (q < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (q ≤ d) || (q % d != 0))) || bigP.contains q) && (q != 2) && (q != 3) &&
      (l1.foldl (fun (acc : Bool × ℕ) y =>
        (acc.1 && ((decide (2 ≤ y) && decide (y < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (y ≤ d) || (y % d != 0))) || bigP.contains y) && (y != 2) && (y != 3) &&
          (if acc.2 == 0 then
             ((extra % y == 0) ||
              (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then base else 1)) % y) 1 + 1) % y == 0))
           else (acc.2 + 1) % y == 0), y)) (true, 0)).1 &&
      (l2.foldl (fun (acc : Bool × ℕ) y =>
        (acc.1 && ((decide (2 ≤ y) && decide (y < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (y ≤ d) || (y % d != 0))) || bigP.contains y) && (y != 2) && (y != 3) &&
          (if acc.2 == 0 then
             ((extra % y == 0) ||
              (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then base else 1)) % y) 1 + 1) % y == 0))
           else (acc.2 + 1) % y == 0), y)) (true, 0)).1 &&
      (match l1.getLast?, l2.getLast? with
       | none, none =>
           (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then base else 1)) % (q * q)) 1 + 1) % (q * q) == 0) ||
           ((extra % q == 0) && (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then base else 1)) % q) 1 + 1) % q == 0))
       | some a, none =>
           ((a + 1) % q == 0) &&
           ((extra % q == 0) || (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then base else 1)) % q) 1 + 1) % q == 0))
       | none, some b =>
           ((b + 1) % q == 0) &&
           ((extra % q == 0) || (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then base else 1)) % q) 1 + 1) % q == 0))
       | some a, some b =>
           if a == b then (a + 1) % (q * q) == 0 else ((a + 1) % q == 0) && ((b + 1) % q == 0))) = true) :
    False := by
  obtain ⟨-, -, F3, -, -, F6, -, -⟩ := facts hP (prime_dvd_prime_pow Nat.prime_three) E
  have hc1 := (Bool.and_eq_true _ _).mp hcert
  have hc2 := (Bool.and_eq_true _ _).mp hc1.1
  have hc3 := (Bool.and_eq_true _ _).mp hc2.1
  have hc4 := (Bool.and_eq_true _ _).mp hc3.1
  have hc5 := (Bool.and_eq_true _ _).mp hc4.1
  have hc6 := (Bool.and_eq_true _ _).mp hc5.1
  have hd : d < 4096 := decide_eq_true_eq.mp hc6.1
  have hqp : q.Prime := prime_of_small_or_big hbigP hc6.2
  have hq2 : q ≠ 2 := by simpa [bne_iff_ne] using hc5.2
  have hq3 : q ≠ 3 := by simpa [bne_iff_ne] using hc4.2
  have hqsq_gt1 : 1 < q * q := by have := hqp.two_le; nlinarith
  have hr1 := foldl_chain_in_P hbigP hd hP E hAB l1 0 (Or.inl rfl) hc3.2
  have hr2 := foldl_chain_in_P hbigP hd hP E hAB l2 0 (Or.inl rfl) hc2.2
  have hfin := hc1.2
  cases h1 : l1.getLast? with
  | none =>
    cases h2 : l2.getLast? with
    | none =>
      rw [h1, h2] at hfin
      have hqq : q * q ∣ (1 + base ^ d) * extra := by
        rcases (Bool.or_eq_true _ _).mp hfin with hsq | hboth
        · exact (dvd_one_add_pow_of_msb hqsq_gt1 hd (beq_iff_eq.mp hsq)).trans (dvd_mul_right _ _)
        · have hb := (Bool.and_eq_true _ _).mp hboth
          exact mul_dvd_mul (dvd_one_add_pow_of_msb hqp.one_lt hd (beq_iff_eq.mp hb.2))
            (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hb.1))
      exact S_sq hP (prime_dvd_prime_pow Nat.prime_three) E hqp hq2 (by simpa using hq3)
        ((hqq.trans hAB).mul_right _)
    | some b =>
      rw [h1, h2] at hfin
      have hbP : b ∈ P := hr2 b h2
      have hf' := (Bool.and_eq_true _ _).mp hfin
      have hqb : q ∣ b + 1 := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hf'.1)
      have hqAB : q ∣ (1 + base ^ d) * extra := by
        rcases (Bool.or_eq_true _ _).mp hf'.2 with hex | hpw
        · exact (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hex)).trans (dvd_mul_left _ _)
        · exact (dvd_one_add_pow_of_msb hqp.one_lt hd (beq_iff_eq.mp hpw)).trans (dvd_mul_right _ _)
      exact S_sq hP (prime_dvd_prime_pow Nat.prime_three) E hqp hq2 (by simpa using hq3)
        (mul_dvd_mul (hqAB.trans hAB) (hqb.trans (Finset.dvd_prod_of_mem _ hbP)))
  | some a =>
    cases h2 : l2.getLast? with
    | none =>
      rw [h1, h2] at hfin
      have haP : a ∈ P := hr1 a h1
      have hf' := (Bool.and_eq_true _ _).mp hfin
      have hqa : q ∣ a + 1 := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hf'.1)
      have hqAB : q ∣ (1 + base ^ d) * extra := by
        rcases (Bool.or_eq_true _ _).mp hf'.2 with hex | hpw
        · exact (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hex)).trans (dvd_mul_left _ _)
        · exact (dvd_one_add_pow_of_msb hqp.one_lt hd (beq_iff_eq.mp hpw)).trans (dvd_mul_right _ _)
      exact S_sq hP (prime_dvd_prime_pow Nat.prime_three) E hqp hq2 (by simpa using hq3)
        (mul_dvd_mul (hqAB.trans hAB) (hqa.trans (Finset.dvd_prod_of_mem _ haP)))
    | some b =>
      rw [h1, h2] at hfin
      have haP : a ∈ P := hr1 a h1
      have hbP : b ∈ P := hr2 b h2
      by_cases hab : a = b
      · subst hab
        simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hfin
        exact F6 q hqp hq2 (by simpa using hq3) a haP (Nat.dvd_of_mod_eq_zero hfin)
      · have hne : (a == b) = false := beq_false_of_ne hab
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at hfin
        have hf' := (Bool.and_eq_true _ _).mp hfin
        exact hab (F3 q hqp hq2 (by simpa using hq3) a haP b hbP
          (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hf'.1))
          (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hf'.2)))


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem kill_3_2mod4 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p) :
    ∀ d ∈ ({58, 74, 86, 134, 146, 194, 218, 226, 254, 262, 326, 386, 394, 398, 478, 482} : Finset ℕ), e % (2 * d) ≠ d := by
  let bigP : List ℕ := [2281, 2617, 2621, 2713, 2731, 2791, 2833, 3331, 3529, 3769, 4051, 4523, 4729, 5153, 5233, 5419, 5581, 5737, 6529, 6841, 7057, 7537, 10037, 11161, 12413, 13681, 15073, 15619, 17449, 27361, 30841, 41453, 43691, 59393, 61681, 65537, 137089, 274177, 3350209, 6700417]
  have hbigP : ∀ p ∈ bigP, p.Prime := pratt_all_prime
  let certs : List (ℕ × ℕ × List ℕ × List ℕ) := [
    (58, 5, [], [12413, 2069]), (74, 5, [149], [149]), (86, 5, [], [173, 29]),
    (134, 5, [], [269]), (146, 7, [293], [293]), (194, 5, [], [389]),
    (218, 2617, [], [5233]), (226, 5, [], [2713, 59]), (254, 5, [], [509]),
    (262, 5, [], [2621, 19]), (326, 5, [], [653, 109]), (386, 5, [], [10037, 239]),
    (394, 5, [], [4729]), (398, 5, [], [797, 19]), (478, 5, [], [5737, 19]),
    (482, 7, [41453], [41453])
  ]
  let checkCert : (ℕ × ℕ × List ℕ × List ℕ) → Bool := fun c =>
    let d := c.1; let q := c.2.1; let l1 := c.2.2.1; let l2 := c.2.2.2
    decide (d < 4096) && ((decide (2 ≤ q) && decide (q < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (q ≤ d) || (q % d != 0))) || bigP.contains q) && (q != 2) && (q != 3) &&
    (l1.foldl (fun (acc : Bool × ℕ) y =>
      (acc.1 && ((decide (2 ≤ y) && decide (y < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (y ≤ d) || (y % d != 0))) || bigP.contains y) && (y != 2) && (y != 3) &&
        (if acc.2 == 0 then
           ((1 % y == 0) ||
            (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 3 else 1)) % y) 1 + 1) % y == 0))
         else (acc.2 + 1) % y == 0), y)) (true, 0)).1 &&
    (l2.foldl (fun (acc : Bool × ℕ) y =>
      (acc.1 && ((decide (2 ≤ y) && decide (y < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (y ≤ d) || (y % d != 0))) || bigP.contains y) && (y != 2) && (y != 3) &&
        (if acc.2 == 0 then
           ((1 % y == 0) ||
            (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 3 else 1)) % y) 1 + 1) % y == 0))
         else (acc.2 + 1) % y == 0), y)) (true, 0)).1 &&
    (match l1.getLast?, l2.getLast? with
     | none, none =>
         (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 3 else 1)) % (q * q)) 1 + 1) % (q * q) == 0) ||
         ((1 % q == 0) && (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 3 else 1)) % q) 1 + 1) % q == 0))
     | some a, none =>
         ((a + 1) % q == 0) &&
         ((1 % q == 0) || (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 3 else 1)) % q) 1 + 1) % q == 0))
     | none, some b =>
         ((b + 1) % q == 0) &&
         ((1 % q == 0) || (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 3 else 1)) % q) 1 + 1) % q == 0))
     | some a, some b =>
         if a == b then (a + 1) % (q * q) == 0 else ((a + 1) % q == 0) && ((b + 1) % q == 0))
  have hAll : certs.all checkCert = true := by decide
  have hCov : ([58, 74, 86, 134, 146, 194, 218, 226, 254, 262, 326, 386, 394, 398, 478, 482] : List ℕ).all (fun d0 => certs.any (fun c => c.1 == d0)) = true := by decide
  intro d hd hmod
  have hdl : d ∈ ([58, 74, 86, 134, 146, 194, 218, 226, 254, 262, 326, 386, 394, 398, 478, 482] : List ℕ) := by simpa using hd
  have hcov := List.all_eq_true.mp hCov d hdl
  simp only [List.any_eq_true, beq_iff_eq] at hcov
  obtain ⟨⟨d0, q, l1, l2⟩, hmem, heq⟩ := hcov
  dsimp only at heq; subst heq
  have hok := List.all_eq_true.mp hAll (d0, q, l1, l2) hmem
  have hAB : (1 + 3 ^ d0) * 1 ∣ (2 ^ m + 1) * (1 + 3 ^ e) := by simpa only [mul_one] using (one_add_pow_dvd_of_odd_mul (z := 3) hmod).trans (dvd_mul_left _ _)
  exact kill_of_z3_cert hbigP hP E hAB hok


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem kill_2_with_5 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p) (hextra : 5 ∣ 1 + 3 ^ e) :
    ∀ d ∈ ({2, 9, 11, 12, 13, 20, 21, 24, 25, 29, 32, 35, 44, 48, 51, 56, 59, 64, 68, 69, 73, 76, 83, 85, 89, 95, 97, 111, 112, 113, 115, 116, 119, 123, 131, 133, 137, 149, 152, 155, 157, 173, 181, 185, 196, 200} : Finset ℕ), m % (2 * d) ≠ d := by
  let bigP : List ℕ := [2281, 2617, 2621, 2713, 2731, 2791, 2833, 3331, 3529, 3769, 4051, 4523, 4729, 5153, 5233, 5419, 5581, 5737, 6529, 6841, 7057, 7537, 10037, 11161, 12413, 13681, 15073, 15619, 17449, 27361, 30841, 41453, 43691, 59393, 61681, 65537, 137089, 274177, 3350209, 6700417]
  have hbigP : ∀ p ∈ bigP, p.Prime := pratt_all_prime
  let certs : List (ℕ × ℕ × List ℕ × List ℕ) := [
    (2, 5, [], []), (9, 5, [], [19]), (11, 5, [], [683, 19]),
    (12, 11, [241], [241]), (13, 5, [], [2731, 683, 19]), (20, 5, [], [61681, 30841, 2203, 19]),
    (21, 5, [], [5419]), (24, 7, [97], [97]), (25, 13, [4051, 1013], [4051, 1013]),
    (29, 5, [], [59]), (32, 5, [], [6700417, 3350209]), (35, 11, [], [43]),
    (44, 5, [], [353, 59]), (48, 7, [193, 97], [193, 97]), (51, 5, [], [6529]),
    (56, 5, [], [5153, 859]), (59, 5, [], [2833, 109]), (64, 5, [], [274177, 137089]),
    (68, 17, [], []), (69, 5, [], [139]), (73, 5, [], [1753, 877, 439]),
    (76, 5, [], [1217, 29]), (83, 5, [499], [499]), (85, 11, [], [43691]),
    (89, 5, [], [179]), (95, 7, [2281], [2281, 163, 41]), (97, 5, [], [1553, 37, 19]),
    (111, 7, [3331], [3331]), (112, 5, [449], [449]), (113, 5, [], [227, 19]),
    (115, 5, [], [691, 173, 29]), (116, 5, [], [59393, 19]), (119, 11, [43], [43691]),
    (123, 5, [], [739]), (131, 5, [1049], [1049]), (133, 5, [], [4523, 29]),
    (137, 5, [], [15619]), (149, 5, [1193, 199], [1193, 199]), (152, 11, [257, 43], [27361, 13681, 6841]),
    (155, 5, [11161, 5581, 2791, 349], [11161, 5581, 2791, 349]), (157, 5, [], [15073, 7537, 3769]), (173, 5, [], [347, 29]),
    (181, 5, [], [1811, 151, 19]), (185, 7, [1777], [1481, 13]), (196, 5, [], [7057, 3529]),
    (200, 5, [], [1601, 89])
  ]
  let checkCert : (ℕ × ℕ × List ℕ × List ℕ) → Bool := fun c =>
    let d := c.1; let q := c.2.1; let l1 := c.2.2.1; let l2 := c.2.2.2
    decide (d < 4096) && ((decide (2 ≤ q) && decide (q < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (q ≤ d) || (q % d != 0))) || bigP.contains q) && (q != 2) && (q != 3) &&
    (l1.foldl (fun (acc : Bool × ℕ) y =>
      (acc.1 && ((decide (2 ≤ y) && decide (y < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (y ≤ d) || (y % d != 0))) || bigP.contains y) && (y != 2) && (y != 3) &&
        (if acc.2 == 0 then
           ((5 % y == 0) ||
            (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 2 else 1)) % y) 1 + 1) % y == 0))
         else (acc.2 + 1) % y == 0), y)) (true, 0)).1 &&
    (l2.foldl (fun (acc : Bool × ℕ) y =>
      (acc.1 && ((decide (2 ≤ y) && decide (y < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (y ≤ d) || (y % d != 0))) || bigP.contains y) && (y != 2) && (y != 3) &&
        (if acc.2 == 0 then
           ((5 % y == 0) ||
            (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 2 else 1)) % y) 1 + 1) % y == 0))
         else (acc.2 + 1) % y == 0), y)) (true, 0)).1 &&
    (match l1.getLast?, l2.getLast? with
     | none, none =>
         (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 2 else 1)) % (q * q)) 1 + 1) % (q * q) == 0) ||
         ((5 % q == 0) && (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 2 else 1)) % q) 1 + 1) % q == 0))
     | some a, none =>
         ((a + 1) % q == 0) &&
         ((5 % q == 0) || (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 2 else 1)) % q) 1 + 1) % q == 0))
     | none, some b =>
         ((b + 1) % q == 0) &&
         ((5 % q == 0) || (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 2 else 1)) % q) 1 + 1) % q == 0))
     | some a, some b =>
         if a == b then (a + 1) % (q * q) == 0 else ((a + 1) % q == 0) && ((b + 1) % q == 0))
  have hAll : certs.all checkCert = true := by decide
  have hCov : ([2, 9, 11, 12, 13, 20, 21, 24, 25, 29, 32, 35, 44, 48, 51, 56, 59, 64, 68, 69, 73, 76, 83, 85, 89, 95, 97, 111, 112, 113, 115, 116, 119, 123, 131, 133, 137, 149, 152, 155, 157, 173, 181, 185, 196, 200] : List ℕ).all (fun d0 => certs.any (fun c => c.1 == d0)) = true := by decide
  intro d hd hmod
  have hdl : d ∈ ([2, 9, 11, 12, 13, 20, 21, 24, 25, 29, 32, 35, 44, 48, 51, 56, 59, 64, 68, 69, 73, 76, 83, 85, 89, 95, 97, 111, 112, 113, 115, 116, 119, 123, 131, 133, 137, 149, 152, 155, 157, 173, 181, 185, 196, 200] : List ℕ) := by simpa using hd
  have hcov := List.all_eq_true.mp hCov d hdl
  simp only [List.any_eq_true, beq_iff_eq] at hcov
  obtain ⟨⟨d0, q, l1, l2⟩, hmem, heq⟩ := hcov
  dsimp only at heq; subst heq
  have hok := List.all_eq_true.mp hAll (d0, q, l1, l2) hmem
  have hAB : (1 + 2 ^ d0) * 5 ∣ (2 ^ m + 1) * (1 + 3 ^ e) := mul_dvd_mul (by simpa [add_comm 1 (2 ^ d0)] using tpd hmod) hextra
  exact kill_of_z3_cert hbigP hP E hAB hok


set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max A1 (max A2 (max A3 A4)), ?_⟩
  intro n hn honly3 he42 he2 _hD3 _hv2 hbud h5s h5n _h5f _hq4
  have h3sq : 3 ^ 2 ∣ n := ((honly3 3).mpr rfl).2.2
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, (dvd_pow_self 3 (by decide)).trans h3sq, hn.2.ne'⟩
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have rp := Nat.prime_of_mem_primeFactors hr
    have hpos := rp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hr)
    have hx : ¬ 2 ≤ n.factorization r := fun k =>
      hr3 ((honly3 r).mp ⟨rp, hr2, (rp.pow_dvd_iff_le_factorization hn.2.ne').mpr k⟩)
    omega
  obtain ⟨hP, E⟩ := kernel_balance_one hn h3pf (by decide) hsimple
  rw [Nat.factorization_def n Nat.prime_two] at E
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  set a := padicValNat 2 n
  have hPn : ∀ p ∈ P, p ∣ n := fun p hp =>
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
  obtain ⟨F1, F2, -, -, -, -, -, -⟩ := facts hP (prime_dvd_prime_pow Nat.prime_three) E
  have h3ex := kill_3_2mod4 hP E
  have h2ex := kill_2_with_5 hP E h5s
  have ha_ne2 : a % 4 ≠ 2 := h2ex 2 (by decide)
  have ha_ne32 : a % 64 ≠ 32 := h2ex 32 (by decide)
  have ha_ne64 : a % 128 ≠ 64 := h2ex 64 (by decide)
  rcases Nat.even_or_odd a with ha_ev | ha_odd
  · have ha4 : a % 4 = 0 := by have := Nat.even_iff.mp ha_ev; omega
    by_cases h8 : a % 8 = 4
    · have h17P : 17 ∈ P := F2 17 (by norm_num) (by norm_num) (by decide)
        ((by norm_num : 17 ∣ 2 ^ 4 + 1).trans (tpd (d := 4) (by omega)))
      exact (h2 n hn honly3 he42 he2 h3ex h8 h2ex h5s h5n (hPn 17 h17P) hbud).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · by_cases h16 : a % 16 = 8
      · have h257P : 257 ∈ P := F2 257 (by norm_num) (by norm_num) (by decide)
          ((by norm_num : 257 ∣ 2 ^ 8 + 1).trans (tpd (d := 8) (by omega)))
        have h43P : 43 ∈ P := F1 43 (by norm_num) (by norm_num) (by decide) 257 h257P (by decide)
        have h11P : 11 ∈ P := F1 11 (by norm_num) (by norm_num) (by decide) 43 h43P (by decide)
        have hq : ∀ q ∈ ({11, 43, 257} : Finset ℕ), q ∣ n := by
          intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl <;> exact hPn _ (by assumption)
        exact (h3 n hn honly3 he42 he2 h3ex h16 h2ex h5s h5n hq hbud).trans
          (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
      · have h16dvd : 16 ∣ a := Nat.dvd_of_mod_eq_zero (by omega)
        have hor : a % 32 = 16 ∨ 128 ∣ a := by
          by_cases h32 : a % 32 = 16
          · exact Or.inl h32
          · exact Or.inr (Nat.dvd_of_mod_eq_zero (by omega))
        have h32imp : a % 32 = 16 → ∀ q ∈ ({7, 11, 83, 331, 65537} : Finset ℕ), q ∣ n := by
          intro h32
          have h65537p : Nat.Prime 65537 := pratt_all_prime 65537 (by decide)
          have h65537P : 65537 ∈ P := F2 65537 h65537p (by norm_num) (by decide)
            ((by norm_num : 65537 ∣ 2 ^ 16 + 1).trans (tpd (d := 16) (by omega)))
          have h331P : 331 ∈ P := F1 331 (by norm_num) (by norm_num) (by decide) 65537 h65537P (by decide)
          have h11P : 11 ∈ P := F1 11 (by norm_num) (by norm_num) (by decide) 65537 h65537P (by decide)
          have h83P : 83 ∈ P := F1 83 (by norm_num) (by norm_num) (by decide) 331 h331P (by decide)
          have h7P : 7 ∈ P := F1 7 (by norm_num) (by norm_num) (by decide) 83 h83P (by decide)
          intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl <;> exact hPn _ (by assumption)
        exact (h4 n hn honly3 he42 he2 h3ex h16dvd h32imp hor h2ex h5s h5n hbud).trans
          (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  · exact (h1 n hn honly3 he42 he2 h3ex ha_odd h2ex h5s h5n hbud).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H2_R1
