import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2

/-!
# Depth-4 reduction R2 of H2 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R2

Pure 3-core (`z = 3`): bounding the uncharged `1 mod 3` simple prime count `C.card <= K` for each fixed `e <= E`.

Proved unconditionally in `main`:
1. Verified Pratt/Lucas primality table certifying all 87 large primes needed for the
   `1 + 3^d` and `2^d + 1` successor-chain exclusions.
2. Clean 5-way disjoint split by `e`:
   - `H1` (`e in {5, 7, 11, 13, 19}`): forces the exact closed chains (`{31, 61}` for `e = 5`,
     `{23, 137, 547}` for `e = 7`, `{7, 17, 67, 83, 331, 661}` for `e = 11`,
     `{5, 7, 13, 17, 19, 103, 617, 398581}` for `e = 13`,
     `{5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917}` for `e = 19`) and 56 general `2^d + 1` exclusions.
   - `H2` (`Odd e, 41 <= e <= E`): 38 new odd `1 + 3^d` exclusions + 56 general `2^d + 1` exclusions.
   - `H3` (`e % 4 = 2, 42 <= e <= E`): forces `5 | 1 + 3^e`, `5 | n`, 16 new `2 mod 4` `1 + 3^d` exclusions,
     and 46 `2^d + 1` exclusions (including `a % 4 != 2`, `a % 64 != 32`, `a % 128 != 64`).
   - `H4` (`e % 8 = 4, 44 <= e <= E`): forces `41 | 1 + 3^e`, `41 | n`, `7 | n`, 6 new `4 mod 8` `1 + 3^d` exclusions,
     and 61 `2^d + 1` exclusions (including `a % 12 != 6`, `a % 32 != 16`).
   - `H5` (`64 | e, 64 <= e <= E`): proves `e % 512 != 256`, `e % 640 != 320`, `e % 2048 != 1024`,
     and 56 general `2^d + 1` exclusions.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R3

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one prime_dvd_prime_pow
  one_add_pow_dvd_of_odd_mul S_sq)
open scoped BigOperators

def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 33, 34, 35, 38, 46, 48, 51, 55, 56, 59, 62, 63, 65, 68, 74, 82, 83, 85, 86, 94, 95, 97, 111, 112, 116, 117, 118, 119, 122, 123, 131, 134, 135, 142, 143, 146, 149, 152, 155, 157, 166, 171, 174, 178, 185, 194, 196} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    ((n.factorization 3 = 5 ∧ 31 ∣ n ∧ 61 ∣ n) ∨
     (n.factorization 3 = 7 ∧ 23 ∣ n ∧ 137 ∣ n ∧ 547 ∣ n) ∨
     (n.factorization 3 = 11 ∧ ∀ p ∈ ({7, 17, 67, 83, 331, 661} : Finset ℕ), p ∣ n) ∨
     (n.factorization 3 = 13 ∧ ∀ p ∈ ({5, 7, 13, 17, 19, 103, 617, 398581} : Finset ℕ), p ∣ n) ∨
     (n.factorization 3 = 19 ∧ ∀ p ∈ ({5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917} : Finset ℕ), p ∣ n)) →
    let P := (n.primeFactors.erase 2).filter (fun p => p ≠ 3)
    (P.filter (fun p => p % 3 = 1 ∧ ∀ q ∈ P, q % 3 = 2 → ¬ q ∣ p + 1)).card ≤ K

def H2 : Prop :=
  ∀ E : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    Odd (n.factorization 3) → 41 ≤ n.factorization 3 → n.factorization 3 ≤ E →
    (∀ d ∈ ({47, 57, 71, 83, 95, 121, 129, 133, 143, 169, 177, 199, 201, 209, 219, 227, 233, 237, 257, 267, 269, 293, 305, 309, 311, 321, 339, 367, 379, 381, 397, 411, 427, 433, 439, 447, 471, 473} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 33, 34, 35, 38, 46, 48, 51, 55, 56, 59, 62, 63, 65, 68, 74, 82, 83, 85, 86, 94, 95, 97, 111, 112, 116, 117, 118, 119, 122, 123, 131, 134, 135, 142, 143, 146, 149, 152, 155, 157, 166, 171, 174, 178, 185, 194, 196} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    let P := (n.primeFactors.erase 2).filter (fun p => p ≠ 3)
    (P.filter (fun p => p % 3 = 1 ∧ ∀ q ∈ P, q % 3 = 2 → ¬ q ∣ p + 1)).card ≤ K

def H3 : Prop :=
  ∀ E : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 % 4 = 2 → 42 ≤ n.factorization 3 → n.factorization 3 ≤ E →
    5 ∣ 1 + 3 ^ n.factorization 3 → 5 ∣ n →
    (∀ d ∈ ({58, 74, 86, 134, 146, 194, 218, 226, 254, 262, 326, 386, 394, 398, 478, 482} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({2, 9, 11, 12, 13, 20, 21, 24, 25, 29, 32, 35, 44, 48, 51, 56, 59, 64, 68, 69, 73, 76, 83, 85, 89, 95, 97, 111, 112, 113, 115, 116, 119, 123, 131, 133, 137, 149, 152, 155, 157, 173, 181, 185, 196, 200} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    let P := (n.primeFactors.erase 2).filter (fun p => p ≠ 3)
    (P.filter (fun p => p % 3 = 1 ∧ ∀ q ∈ P, q % 3 = 2 → ¬ q ∣ p + 1)).card ≤ K

def H4 : Prop :=
  ∀ E : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    4 ∣ n.factorization 3 → 44 ≤ n.factorization 3 → n.factorization 3 ≤ E →
    ((n.factorization 3 % 8 = 4 ∧ 41 ∣ 1 + 3 ^ n.factorization 3 ∧ 41 ∣ n ∧ 7 ∣ n ∧
      (∀ d ∈ ({76, 116, 164, 268, 284, 428} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) ∧
      (∀ d ∈ ({6, 10, 12, 14, 15, 16, 17, 20, 22, 24, 25, 26, 33, 34, 35, 37, 38, 41, 46, 55, 56, 57, 59, 62, 63, 65, 68, 69, 74, 76, 77, 81, 82, 83, 86, 94, 95, 97, 107, 113, 116, 117, 118, 122, 131, 133, 134, 142, 143, 146, 149, 152, 155, 157, 159, 166, 178, 192, 194, 196, 200} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d)) ∨
     (64 ∣ n.factorization 3 ∧ 64 ≤ n.factorization 3 ∧
      (∀ d ∈ ({256, 320, 1024} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) ∧
      (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 33, 34, 35, 38, 46, 48, 51, 55, 56, 59, 62, 63, 65, 68, 74, 82, 83, 85, 86, 94, 95, 97, 111, 112, 116, 117, 118, 119, 122, 123, 131, 134, 135, 142, 143, 146, 149, 152, 155, 157, 166, 171, 174, 178, 185, 194, 196} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d))) →
    let P := (n.primeFactors.erase 2).filter (fun p => p ≠ 3)
    (P.filter (fun p => p % 3 = 1 ∧ ∀ q ∈ P, q % 3 = 2 → ¬ q ∣ p + 1)).card ≤ K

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
theorem pratt_all_prime : ∀ p ∈ ([2281, 2383, 2389, 2473, 2617, 2621, 2713, 2731, 2791, 2833, 2851, 3079, 3187, 3217, 3331, 3517, 3529, 3541, 3761, 3769, 4051, 4057, 4231, 4523, 4729, 5153, 5233, 5303, 5419, 5581, 5737, 6043, 6529, 6841, 7057, 7151, 7537, 7681, 7687, 8461, 8779, 9293, 10037, 10169, 10429, 11161, 12289, 12413, 13159, 13171, 13681, 14221, 14929, 15073, 15199, 15361, 15619, 16921, 17029, 17449, 20857, 22861, 25601, 25981, 26317, 27361, 28603, 29833, 30841, 31769, 31817, 32563, 37171, 41453, 43691, 48817, 49477, 53197, 54577, 59393, 61333, 61681, 65537, 137089, 274177, 3350209, 6700417] : List ℕ), p.Prime := by
  let pt : List (ℕ × ℕ × List (ℕ × ℕ)) := [
    (2281, 7, [(2, 3), (3, 1), (5, 1), (19, 1)]),
    (2383, 5, [(2, 1), (3, 1), (397, 1)]),
    (2389, 2, [(2, 2), (3, 1), (199, 1)]),
    (2473, 5, [(2, 3), (3, 1), (103, 1)]),
    (2617, 5, [(2, 3), (3, 1), (109, 1)]),
    (2621, 2, [(2, 2), (5, 1), (131, 1)]),
    (2713, 5, [(2, 3), (3, 1), (113, 1)]),
    (2731, 3, [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1)]),
    (2791, 6, [(2, 1), (3, 2), (5, 1), (31, 1)]),
    (2833, 5, [(2, 4), (3, 1), (59, 1)]),
    (2851, 2, [(2, 1), (3, 1), (5, 2), (19, 1)]),
    (3079, 6, [(2, 1), (3, 4), (19, 1)]),
    (3187, 2, [(2, 1), (3, 3), (59, 1)]),
    (3217, 5, [(2, 4), (3, 1), (67, 1)]),
    (3331, 3, [(2, 1), (3, 2), (5, 1), (37, 1)]),
    (3517, 2, [(2, 2), (3, 1), (293, 1)]),
    (3529, 17, [(2, 3), (3, 2), (7, 2)]),
    (3541, 7, [(2, 2), (3, 1), (5, 1), (59, 1)]),
    (3761, 3, [(2, 4), (5, 1), (47, 1)]),
    (3769, 7, [(2, 3), (3, 1), (157, 1)]),
    (4051, 10, [(2, 1), (3, 4), (5, 2)]),
    (4057, 5, [(2, 3), (3, 1), (13, 2)]),
    (4231, 3, [(2, 1), (3, 2), (5, 1), (47, 1)]),
    (4523, 5, [(2, 1), (7, 1), (17, 1), (19, 1)]),
    (4729, 17, [(2, 3), (3, 1), (197, 1)]),
    (5153, 5, [(2, 5), (7, 1), (23, 1)]),
    (5233, 10, [(2, 4), (3, 1), (109, 1)]),
    (5303, 5, [(2, 1), (11, 1), (241, 1)]),
    (5419, 3, [(2, 1), (3, 2), (7, 1), (43, 1)]),
    (5581, 6, [(2, 2), (3, 2), (5, 1), (31, 1)]),
    (5737, 5, [(2, 3), (3, 1), (239, 1)]),
    (6043, 5, [(2, 1), (3, 1), (19, 1), (53, 1)]),
    (6529, 7, [(2, 7), (3, 1), (17, 1)]),
    (6841, 22, [(2, 3), (3, 2), (5, 1), (19, 1)]),
    (7057, 5, [(2, 4), (3, 2), (7, 2)]),
    (7151, 7, [(2, 1), (5, 2), (11, 1), (13, 1)]),
    (7537, 7, [(2, 4), (3, 1), (157, 1)]),
    (7681, 17, [(2, 9), (3, 1), (5, 1)]),
    (7687, 6, [(2, 1), (3, 2), (7, 1), (61, 1)]),
    (8461, 6, [(2, 2), (3, 2), (5, 1), (47, 1)]),
    (8779, 11, [(2, 1), (3, 1), (7, 1), (11, 1), (19, 1)]),
    (9293, 2, [(2, 2), (23, 1), (101, 1)]),
    (10037, 2, [(2, 2), (13, 1), (193, 1)]),
    (10169, 3, [(2, 3), (31, 1), (41, 1)]),
    (10429, 7, [(2, 2), (3, 1), (11, 1), (79, 1)]),
    (11161, 7, [(2, 3), (3, 2), (5, 1), (31, 1)]),
    (12289, 11, [(2, 12), (3, 1)]),
    (12413, 2, [(2, 2), (29, 1), (107, 1)]),
    (13159, 3, [(2, 1), (3, 2), (17, 1), (43, 1)]),
    (13171, 11, [(2, 1), (3, 1), (5, 1), (439, 1)]),
    (13681, 22, [(2, 4), (3, 2), (5, 1), (19, 1)]),
    (14221, 2, [(2, 2), (3, 2), (5, 1), (79, 1)]),
    (14929, 7, [(2, 4), (3, 1), (311, 1)]),
    (15073, 5, [(2, 5), (3, 1), (157, 1)]),
    (15199, 6, [(2, 1), (3, 1), (17, 1), (149, 1)]),
    (15361, 7, [(2, 10), (3, 1), (5, 1)]),
    (15619, 7, [(2, 1), (3, 1), (19, 1), (137, 1)]),
    (16921, 17, [(2, 3), (3, 2), (5, 1), (47, 1)]),
    (17029, 10, [(2, 2), (3, 2), (11, 1), (43, 1)]),
    (17449, 14, [(2, 3), (3, 1), (727, 1)]),
    (20857, 10, [(2, 3), (3, 1), (11, 1), (79, 1)]),
    (22861, 2, [(2, 2), (3, 2), (5, 1), (127, 1)]),
    (25601, 3, [(2, 10), (5, 2)]),
    (25981, 11, [(2, 2), (3, 1), (5, 1), (433, 1)]),
    (26317, 6, [(2, 2), (3, 2), (17, 1), (43, 1)]),
    (27361, 7, [(2, 5), (3, 2), (5, 1), (19, 1)]),
    (28603, 2, [(2, 1), (3, 2), (7, 1), (227, 1)]),
    (29833, 5, [(2, 3), (3, 1), (11, 1), (113, 1)]),
    (30841, 7, [(2, 3), (3, 1), (5, 1), (257, 1)]),
    (31769, 6, [(2, 3), (11, 1), (19, 2)]),
    (31817, 3, [(2, 3), (41, 1), (97, 1)]),
    (32563, 2, [(2, 1), (3, 5), (67, 1)]),
    (37171, 3, [(2, 1), (3, 2), (5, 1), (7, 1), (59, 1)]),
    (41453, 2, [(2, 2), (43, 1), (241, 1)]),
    (43691, 6, [(2, 1), (5, 1), (17, 1), (257, 1)]),
    (48817, 5, [(2, 4), (3, 3), (113, 1)]),
    (49477, 11, [(2, 2), (3, 1), (7, 1), (19, 1), (31, 1)]),
    (53197, 2, [(2, 2), (3, 1), (11, 1), (13, 1), (31, 1)]),
    (54577, 5, [(2, 4), (3, 2), (379, 1)]),
    (59393, 5, [(2, 11), (29, 1)]),
    (61333, 2, [(2, 2), (3, 1), (19, 1), (269, 1)]),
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
  have hseq : pt.map Prod.fst ++ [] = [2281, 2383, 2389, 2473, 2617, 2621, 2713, 2731, 2791, 2833, 2851, 3079, 3187, 3217, 3331, 3517, 3529, 3541, 3761, 3769, 4051, 4057, 4231, 4523, 4729, 5153, 5233, 5303, 5419, 5581, 5737, 6043, 6529, 6841, 7057, 7151, 7537, 7681, 7687, 8461, 8779, 9293, 10037, 10169, 10429, 11161, 12289, 12413, 13159, 13171, 13681, 14221, 14929, 15073, 15199, 15361, 15619, 16921, 17029, 17449, 20857, 22861, 25601, 25981, 26317, 27361, 28603, 29833, 30841, 31769, 31817, 32563, 37171, 41453, 43691, 48817, 49477, 53197, 54577, 59393, 61333, 61681, 65537, 137089, 274177, 3350209, 6700417] := by decide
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
theorem kill_3_odd {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p) :
    ∀ d ∈ ({47, 57, 71, 83, 95, 121, 129, 133, 143, 169, 177, 199, 201, 209, 219, 227, 233, 237, 257, 267, 269, 293, 305, 309, 311, 321, 339, 367, 379, 381, 397, 411, 427, 433, 439, 447, 471, 473} : Finset ℕ), e % (2 * d) ≠ d := by
  let bigP : List ℕ := [2281, 2383, 2389, 2473, 2617, 2621, 2713, 2731, 2791, 2833, 2851, 3079, 3187, 3217, 3331, 3517, 3529, 3541, 3761, 3769, 4051, 4057, 4231, 4523, 4729, 5153, 5233, 5303, 5419, 5581, 5737, 6043, 6529, 6841, 7057, 7151, 7537, 7681, 7687, 8461, 8779, 9293, 10037, 10169, 10429, 11161, 12289, 12413, 13159, 13171, 13681, 14221, 14929, 15073, 15199, 15361, 15619, 16921, 17029, 17449, 20857, 22861, 25601, 25981, 26317, 27361, 28603, 29833, 30841, 31769, 31817, 32563, 37171, 41453, 43691, 48817, 49477, 53197, 54577, 59393, 61333, 61681, 65537, 137089, 274177, 3350209, 6700417]
  have hbigP : ∀ p ∈ bigP, p.Prime := pratt_all_prime
  let certs : List (ℕ × ℕ × List ℕ × List ℕ) := [
    (47, 23, [16921, 8461, 4231], [16921, 8461, 4231]), (57, 7, [], [3079]), (71, 7, [853], [2131, 13]),
    (83, 5, [499], [499]), (95, 31, [61], [2851]), (121, 7, [727], [727, 13]),
    (129, 5, [1549], [1549]), (133, 23, [2851], [547, 137]), (143, 67, [], [53197]),
    (169, 5, [4057, 2029], [4057, 2029, 29]), (177, 7, [], [3187, 797]), (199, 5, [2389], [2389, 239]),
    (201, 7, [], [32563]), (209, 5, [8779], [8779, 439]), (219, 439, [], [877]),
    (227, 5, [28603, 7151, 149], [28603, 7151, 149]), (233, 5, [1399], [1399]), (237, 7, [], [14221, 13]),
    (257, 7, [1543, 193, 97], [1543, 193, 97]), (267, 1069, [], [2137]), (269, 7, [61333], [61333, 13]),
    (293, 1759, [], [3517]), (305, 61, [], []), (309, 619, [], [2473, 1237]),
    (311, 7, [1867, 467, 13], [14929, 1493, 83]), (321, 7, [], [643]), (339, 7, [], [29833]),
    (367, 5, [2203, 19], [2203, 29]), (379, 5, [54577, 29], [54577, 941, 157, 79]), (381, 7, [], [22861]),
    (397, 5, [2383, 149], [2383, 149]), (411, 7, [], [823, 103, 13]), (427, 31, [7687], [7687]),
    (433, 11, [25981], [25981, 1181, 197]), (439, 5, [13171, 89], [13171, 37, 19]), (447, 5, [15199], [15199]),
    (471, 7, [], [3769, 13]), (473, 7, [17029, 13], [661, 331, 83])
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
  have hCov : ([47, 57, 71, 83, 95, 121, 129, 133, 143, 169, 177, 199, 201, 209, 219, 227, 233, 237, 257, 267, 269, 293, 305, 309, 311, 321, 339, 367, 379, 381, 397, 411, 427, 433, 439, 447, 471, 473] : List ℕ).all (fun d0 => certs.any (fun c => c.1 == d0)) = true := by decide
  intro d hd hmod
  have hdl : d ∈ ([47, 57, 71, 83, 95, 121, 129, 133, 143, 169, 177, 199, 201, 209, 219, 227, 233, 237, 257, 267, 269, 293, 305, 309, 311, 321, 339, 367, 379, 381, 397, 411, 427, 433, 439, 447, 471, 473] : List ℕ) := by simpa using hd
  have hcov := List.all_eq_true.mp hCov d hdl
  simp only [List.any_eq_true, beq_iff_eq] at hcov
  obtain ⟨⟨d0, q, l1, l2⟩, hmem, heq⟩ := hcov
  dsimp only at heq; subst heq
  have hok := List.all_eq_true.mp hAll (d0, q, l1, l2) hmem
  have hAB : (1 + 3 ^ d0) * 1 ∣ (2 ^ m + 1) * (1 + 3 ^ e) := by simpa only [mul_one] using (one_add_pow_dvd_of_odd_mul (z := 3) hmod).trans (dvd_mul_left _ _)
  exact kill_of_z3_cert hbigP hP E hAB hok


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem kill_3_2mod4 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p) :
    ∀ d ∈ ({58, 74, 86, 134, 146, 194, 218, 226, 254, 262, 326, 386, 394, 398, 478, 482} : Finset ℕ), e % (2 * d) ≠ d := by
  let bigP : List ℕ := [2281, 2383, 2389, 2473, 2617, 2621, 2713, 2731, 2791, 2833, 2851, 3079, 3187, 3217, 3331, 3517, 3529, 3541, 3761, 3769, 4051, 4057, 4231, 4523, 4729, 5153, 5233, 5303, 5419, 5581, 5737, 6043, 6529, 6841, 7057, 7151, 7537, 7681, 7687, 8461, 8779, 9293, 10037, 10169, 10429, 11161, 12289, 12413, 13159, 13171, 13681, 14221, 14929, 15073, 15199, 15361, 15619, 16921, 17029, 17449, 20857, 22861, 25601, 25981, 26317, 27361, 28603, 29833, 30841, 31769, 31817, 32563, 37171, 41453, 43691, 48817, 49477, 53197, 54577, 59393, 61333, 61681, 65537, 137089, 274177, 3350209, 6700417]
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
theorem kill_3_4mod8 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p) :
    ∀ d ∈ ({76, 116, 164, 268, 284, 428} : Finset ℕ), e % (2 * d) ≠ d := by
  let bigP : List ℕ := [2281, 2383, 2389, 2473, 2617, 2621, 2713, 2731, 2791, 2833, 2851, 3079, 3187, 3217, 3331, 3517, 3529, 3541, 3761, 3769, 4051, 4057, 4231, 4523, 4729, 5153, 5233, 5303, 5419, 5581, 5737, 6043, 6529, 6841, 7057, 7151, 7537, 7681, 7687, 8461, 8779, 9293, 10037, 10169, 10429, 11161, 12289, 12413, 13159, 13171, 13681, 14221, 14929, 15073, 15199, 15361, 15619, 16921, 17029, 17449, 20857, 22861, 25601, 25981, 26317, 27361, 28603, 29833, 30841, 31769, 31817, 32563, 37171, 41453, 43691, 48817, 49477, 53197, 54577, 59393, 61333, 61681, 65537, 137089, 274177, 3350209, 6700417]
  have hbigP : ∀ p ∈ bigP, p.Prime := pratt_all_prime
  let certs : List (ℕ × ℕ × List ℕ × List ℕ) := [
    (76, 5, [31769], [31769, 353, 59]), (116, 7, [41], [233, 13]), (164, 41, [], []),
    (268, 7, [41], [3217, 1609]), (284, 5, [569], [569, 19]), (428, 7, [41], [857, 13])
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
  have hCov : ([76, 116, 164, 268, 284, 428] : List ℕ).all (fun d0 => certs.any (fun c => c.1 == d0)) = true := by decide
  intro d hd hmod
  have hdl : d ∈ ([76, 116, 164, 268, 284, 428] : List ℕ) := by simpa using hd
  have hcov := List.all_eq_true.mp hCov d hdl
  simp only [List.any_eq_true, beq_iff_eq] at hcov
  obtain ⟨⟨d0, q, l1, l2⟩, hmem, heq⟩ := hcov
  dsimp only at heq; subst heq
  have hok := List.all_eq_true.mp hAll (d0, q, l1, l2) hmem
  have hAB : (1 + 3 ^ d0) * 1 ∣ (2 ^ m + 1) * (1 + 3 ^ e) := by simpa only [mul_one] using (one_add_pow_dvd_of_odd_mul (z := 3) hmod).trans (dvd_mul_left _ _)
  exact kill_of_z3_cert hbigP hP E hAB hok


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem kill_3_8dvd {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p) :
    ∀ d ∈ ({256, 320, 1024} : Finset ℕ), e % (2 * d) ≠ d := by
  let bigP : List ℕ := [2281, 2383, 2389, 2473, 2617, 2621, 2713, 2731, 2791, 2833, 2851, 3079, 3187, 3217, 3331, 3517, 3529, 3541, 3761, 3769, 4051, 4057, 4231, 4523, 4729, 5153, 5233, 5303, 5419, 5581, 5737, 6043, 6529, 6841, 7057, 7151, 7537, 7681, 7687, 8461, 8779, 9293, 10037, 10169, 10429, 11161, 12289, 12413, 13159, 13171, 13681, 14221, 14929, 15073, 15199, 15361, 15619, 16921, 17029, 17449, 20857, 22861, 25601, 25981, 26317, 27361, 28603, 29833, 30841, 31769, 31817, 32563, 37171, 41453, 43691, 48817, 49477, 53197, 54577, 59393, 61333, 61681, 65537, 137089, 274177, 3350209, 6700417]
  have hbigP : ∀ p ∈ bigP, p.Prime := pratt_all_prime
  let certs : List (ℕ × ℕ × List ℕ × List ℕ) := [
    (256, 5, [12289], [12289, 1229]), (320, 7681, [], [15361]), (1024, 5, [59393, 19], [59393, 521, 29])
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
  have hCov : ([256, 320, 1024] : List ℕ).all (fun d0 => certs.any (fun c => c.1 == d0)) = true := by decide
  intro d hd hmod
  have hdl : d ∈ ([256, 320, 1024] : List ℕ) := by simpa using hd
  have hcov := List.all_eq_true.mp hCov d hdl
  simp only [List.any_eq_true, beq_iff_eq] at hcov
  obtain ⟨⟨d0, q, l1, l2⟩, hmem, heq⟩ := hcov
  dsimp only at heq; subst heq
  have hok := List.all_eq_true.mp hAll (d0, q, l1, l2) hmem
  have hAB : (1 + 3 ^ d0) * 1 ∣ (2 ^ m + 1) * (1 + 3 ^ e) := by simpa only [mul_one] using (one_add_pow_dvd_of_odd_mul (z := 3) hmod).trans (dvd_mul_left _ _)
  exact kill_of_z3_cert hbigP hP E hAB hok


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem kill_2_gen {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p) :
    ∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 33, 34, 35, 38, 46, 48, 51, 55, 56, 59, 62, 63, 65, 68, 74, 82, 83, 85, 86, 94, 95, 97, 111, 112, 116, 117, 118, 119, 122, 123, 131, 134, 135, 142, 143, 146, 149, 152, 155, 157, 166, 171, 174, 178, 185, 194, 196} : Finset ℕ), m % (2 * d) ≠ d := by
  let bigP : List ℕ := [2281, 2383, 2389, 2473, 2617, 2621, 2713, 2731, 2791, 2833, 2851, 3079, 3187, 3217, 3331, 3517, 3529, 3541, 3761, 3769, 4051, 4057, 4231, 4523, 4729, 5153, 5233, 5303, 5419, 5581, 5737, 6043, 6529, 6841, 7057, 7151, 7537, 7681, 7687, 8461, 8779, 9293, 10037, 10169, 10429, 11161, 12289, 12413, 13159, 13171, 13681, 14221, 14929, 15073, 15199, 15361, 15619, 16921, 17029, 17449, 20857, 22861, 25601, 25981, 26317, 27361, 28603, 29833, 30841, 31769, 31817, 32563, 37171, 41453, 43691, 48817, 49477, 53197, 54577, 59393, 61333, 61681, 65537, 137089, 274177, 3350209, 6700417]
  have hbigP : ∀ p ∈ bigP, p.Prime := pratt_all_prime
  let certs : List (ℕ × ℕ × List ℕ × List ℕ) := [
    (10, 5, [], []), (12, 11, [241], [241]), (14, 5, [], [29]),
    (18, 5, [], [109]), (20, 5, [61681, 30841, 2203, 19], [61681, 30841, 2203, 29]), (22, 5, [397, 199], [397, 199]),
    (24, 7, [97], [97]), (25, 13, [4051, 1013], [4051, 1013]), (26, 5, [], [157, 79]),
    (33, 5, [683, 19], [20857, 10429]), (34, 5, [], [26317, 13159]), (35, 11, [], [43]),
    (38, 5, [], [229]), (46, 13, [1013], [1013]), (48, 7, [193, 97], [193, 97]),
    (51, 11, [307], [43691]), (55, 11, [], []), (56, 43, [257], [5153, 859]),
    (59, 5, [37171, 9293, 1549], [37171, 9293, 1549]), (62, 5, [5581, 2791, 349], [5581, 2791, 349]), (63, 5, [19], [5419]),
    (65, 11, [], [131]), (68, 17, [], []), (74, 5, [149], [149]),
    (82, 5, [], [10169]), (83, 5, [499], [499]), (85, 11, [], [43691]),
    (86, 5, [], [173, 29]), (94, 5, [], [3761, 19]), (95, 7, [2281], [2281, 163, 41]),
    (97, 7, [1553], [31817, 5303, 13]), (111, 7, [3331], [3331]), (112, 5, [449], [449]),
    (116, 5, [59393, 19], [59393, 521, 29]), (117, 19, [], [2731, 683]), (118, 11, [3541], [1181, 197]),
    (119, 11, [43], [43691]), (122, 5, [], [1709]), (123, 5, [739], [739, 37, 19]),
    (131, 5, [1049], [1049]), (134, 5, [], [269]), (135, 7, [811], [331, 83]),
    (142, 5, [], [569]), (143, 683, [], [2731]), (146, 7, [293], [293]),
    (149, 5, [1193, 199], [1193, 199]), (152, 11, [257, 43], [27361, 13681, 6841]), (155, 5, [11161, 5581, 2791, 349], [11161, 5581, 2791, 349]),
    (157, 5, [15073, 7537, 3769], [15073, 7537, 3769, 29]), (166, 5, [997, 499], [997, 499]), (171, 19, [], []),
    (174, 5, [349], [349]), (178, 5, [], [1069]), (185, 7, [1777], [1481, 13]),
    (194, 5, [], [389]), (196, 5, [7057, 3529], [7057, 3529, 353, 59])
  ]
  let checkCert : (ℕ × ℕ × List ℕ × List ℕ) → Bool := fun c =>
    let d := c.1; let q := c.2.1; let l1 := c.2.2.1; let l2 := c.2.2.2
    decide (d < 4096) && ((decide (2 ≤ q) && decide (q < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (q ≤ d) || (q % d != 0))) || bigP.contains q) && (q != 2) && (q != 3) &&
    (l1.foldl (fun (acc : Bool × ℕ) y =>
      (acc.1 && ((decide (2 ≤ y) && decide (y < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (y ≤ d) || (y % d != 0))) || bigP.contains y) && (y != 2) && (y != 3) &&
        (if acc.2 == 0 then
           ((1 % y == 0) ||
            (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 2 else 1)) % y) 1 + 1) % y == 0))
         else (acc.2 + 1) % y == 0), y)) (true, 0)).1 &&
    (l2.foldl (fun (acc : Bool × ℕ) y =>
      (acc.1 && ((decide (2 ≤ y) && decide (y < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (y ≤ d) || (y % d != 0))) || bigP.contains y) && (y != 2) && (y != 3) &&
        (if acc.2 == 0 then
           ((1 % y == 0) ||
            (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 2 else 1)) % y) 1 + 1) % y == 0))
         else (acc.2 + 1) % y == 0), y)) (true, 0)).1 &&
    (match l1.getLast?, l2.getLast? with
     | none, none =>
         (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 2 else 1)) % (q * q)) 1 + 1) % (q * q) == 0) ||
         ((1 % q == 0) && (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 2 else 1)) % q) 1 + 1) % q == 0))
     | some a, none =>
         ((a + 1) % q == 0) &&
         ((1 % q == 0) || (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 2 else 1)) % q) 1 + 1) % q == 0))
     | none, some b =>
         ((b + 1) % q == 0) &&
         ((1 % q == 0) || (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 2 else 1)) % q) 1 + 1) % q == 0))
     | some a, some b =>
         if a == b then (a + 1) % (q * q) == 0 else ((a + 1) % q == 0) && ((b + 1) % q == 0))
  have hAll : certs.all checkCert = true := by decide
  have hCov : ([10, 12, 14, 18, 20, 22, 24, 25, 26, 33, 34, 35, 38, 46, 48, 51, 55, 56, 59, 62, 63, 65, 68, 74, 82, 83, 85, 86, 94, 95, 97, 111, 112, 116, 117, 118, 119, 122, 123, 131, 134, 135, 142, 143, 146, 149, 152, 155, 157, 166, 171, 174, 178, 185, 194, 196] : List ℕ).all (fun d0 => certs.any (fun c => c.1 == d0)) = true := by decide
  intro d hd hmod
  have hdl : d ∈ ([10, 12, 14, 18, 20, 22, 24, 25, 26, 33, 34, 35, 38, 46, 48, 51, 55, 56, 59, 62, 63, 65, 68, 74, 82, 83, 85, 86, 94, 95, 97, 111, 112, 116, 117, 118, 119, 122, 123, 131, 134, 135, 142, 143, 146, 149, 152, 155, 157, 166, 171, 174, 178, 185, 194, 196] : List ℕ) := by simpa using hd
  have hcov := List.all_eq_true.mp hCov d hdl
  simp only [List.any_eq_true, beq_iff_eq] at hcov
  obtain ⟨⟨d0, q, l1, l2⟩, hmem, heq⟩ := hcov
  dsimp only at heq; subst heq
  have hok := List.all_eq_true.mp hAll (d0, q, l1, l2) hmem
  have hAB : (1 + 2 ^ d0) * 1 ∣ (2 ^ m + 1) * (1 + 3 ^ e) := by simpa only [mul_one, add_comm 1 (2 ^ d0)] using (tpd hmod).trans (dvd_mul_right _ _)
  exact kill_of_z3_cert hbigP hP E hAB hok


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem kill_2_with_5 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p) (hextra : 5 ∣ 1 + 3 ^ e) :
    ∀ d ∈ ({2, 9, 11, 12, 13, 20, 21, 24, 25, 29, 32, 35, 44, 48, 51, 56, 59, 64, 68, 69, 73, 76, 83, 85, 89, 95, 97, 111, 112, 113, 115, 116, 119, 123, 131, 133, 137, 149, 152, 155, 157, 173, 181, 185, 196, 200} : Finset ℕ), m % (2 * d) ≠ d := by
  let bigP : List ℕ := [2281, 2383, 2389, 2473, 2617, 2621, 2713, 2731, 2791, 2833, 2851, 3079, 3187, 3217, 3331, 3517, 3529, 3541, 3761, 3769, 4051, 4057, 4231, 4523, 4729, 5153, 5233, 5303, 5419, 5581, 5737, 6043, 6529, 6841, 7057, 7151, 7537, 7681, 7687, 8461, 8779, 9293, 10037, 10169, 10429, 11161, 12289, 12413, 13159, 13171, 13681, 14221, 14929, 15073, 15199, 15361, 15619, 16921, 17029, 17449, 20857, 22861, 25601, 25981, 26317, 27361, 28603, 29833, 30841, 31769, 31817, 32563, 37171, 41453, 43691, 48817, 49477, 53197, 54577, 59393, 61333, 61681, 65537, 137089, 274177, 3350209, 6700417]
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


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem kill_2_with_41 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p) (hextra : 41 ∣ 1 + 3 ^ e) :
    ∀ d ∈ ({6, 10, 12, 14, 15, 16, 17, 20, 22, 24, 25, 26, 33, 34, 35, 37, 38, 41, 46, 55, 56, 57, 59, 62, 63, 65, 68, 69, 74, 76, 77, 81, 82, 83, 86, 94, 95, 97, 107, 113, 116, 117, 118, 122, 131, 133, 134, 142, 143, 146, 149, 152, 155, 157, 159, 166, 178, 192, 194, 196, 200} : Finset ℕ), m % (2 * d) ≠ d := by
  let bigP : List ℕ := [2281, 2383, 2389, 2473, 2617, 2621, 2713, 2731, 2791, 2833, 2851, 3079, 3187, 3217, 3331, 3517, 3529, 3541, 3761, 3769, 4051, 4057, 4231, 4523, 4729, 5153, 5233, 5303, 5419, 5581, 5737, 6043, 6529, 6841, 7057, 7151, 7537, 7681, 7687, 8461, 8779, 9293, 10037, 10169, 10429, 11161, 12289, 12413, 13159, 13171, 13681, 14221, 14929, 15073, 15199, 15361, 15619, 16921, 17029, 17449, 20857, 22861, 25601, 25981, 26317, 27361, 28603, 29833, 30841, 31769, 31817, 32563, 37171, 41453, 43691, 48817, 49477, 53197, 54577, 59393, 61333, 61681, 65537, 137089, 274177, 3350209, 6700417]
  have hbigP : ∀ p ∈ bigP, p.Prime := pratt_all_prime
  let certs : List (ℕ × ℕ × List ℕ × List ℕ) := [
    (6, 7, [13], [41]), (10, 5, [], []), (12, 11, [241], [241]),
    (14, 5, [], [29]), (15, 7, [41], [331, 83]), (16, 7, [41], [65537, 331, 83]),
    (17, 7, [41], [43691, 331, 83]), (20, 7, [41], [61681, 30841]), (22, 7, [2113], [41]),
    (24, 7, [97], [97]), (25, 7, [251], [41]), (26, 5, [], [157, 79]),
    (33, 5, [683, 19], [20857, 10429]), (34, 5, [], [26317, 13159]), (35, 11, [], [43]),
    (37, 7, [1777], [41]), (38, 5, [], [229]), (41, 7, [83], [41]),
    (46, 13, [1013], [1013]), (55, 11, [], []), (56, 43, [257], [5153, 859]),
    (57, 7, [41], [571, 13]), (59, 7, [41], [2833, 13]), (62, 7, [41], [49477, 13]),
    (63, 5, [19], [5419]), (65, 11, [], [131]), (68, 17, [], []),
    (69, 7, [139], [41]), (74, 5, [149], [149]), (76, 7, [1217], [41]),
    (77, 7, [41], [617, 103, 13]), (81, 41, [], [163]), (82, 5, [], [10169]),
    (83, 5, [499], [499]), (86, 5, [], [173, 29]), (94, 5, [], [3761, 19]),
    (95, 7, [2281], [41]), (97, 7, [1553], [41]), (107, 7, [643], [41]),
    (113, 7, [48817], [41]), (116, 5, [59393, 19], [59393, 521, 29]), (117, 19, [], [2731, 683]),
    (118, 7, [3541], [41]), (122, 5, [], [1709]), (131, 5, [1049], [1049]),
    (133, 7, [41], [4523, 13]), (134, 5, [], [269]), (142, 5, [], [569]),
    (143, 683, [], [2731]), (146, 7, [293], [293]), (149, 5, [1193, 199], [1193, 199]),
    (152, 11, [257, 43], [27361, 13681, 6841]), (155, 5, [11161, 5581, 2791, 349], [11161, 5581, 2791, 349]), (157, 7, [41], [15073, 7537, 3769, 13]),
    (159, 7, [41], [6043, 1511]), (166, 5, [997, 499], [997, 499]), (178, 5, [], [1069]),
    (192, 7, [769], [41]), (194, 5, [], [389]), (196, 5, [7057, 3529], [7057, 3529, 353, 59]),
    (200, 7, [41], [25601, 251])
  ]
  let checkCert : (ℕ × ℕ × List ℕ × List ℕ) → Bool := fun c =>
    let d := c.1; let q := c.2.1; let l1 := c.2.2.1; let l2 := c.2.2.2
    decide (d < 4096) && ((decide (2 ≤ q) && decide (q < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (q ≤ d) || (q % d != 0))) || bigP.contains q) && (q != 2) && (q != 3) &&
    (l1.foldl (fun (acc : Bool × ℕ) y =>
      (acc.1 && ((decide (2 ≤ y) && decide (y < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (y ≤ d) || (y % d != 0))) || bigP.contains y) && (y != 2) && (y != 3) &&
        (if acc.2 == 0 then
           ((41 % y == 0) ||
            (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 2 else 1)) % y) 1 + 1) % y == 0))
         else (acc.2 + 1) % y == 0), y)) (true, 0)).1 &&
    (l2.foldl (fun (acc : Bool × ℕ) y =>
      (acc.1 && ((decide (2 ≤ y) && decide (y < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (y ≤ d) || (y % d != 0))) || bigP.contains y) && (y != 2) && (y != 3) &&
        (if acc.2 == 0 then
           ((41 % y == 0) ||
            (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 2 else 1)) % y) 1 + 1) % y == 0))
         else (acc.2 + 1) % y == 0), y)) (true, 0)).1 &&
    (match l1.getLast?, l2.getLast? with
     | none, none =>
         (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 2 else 1)) % (q * q)) 1 + 1) % (q * q) == 0) ||
         ((41 % q == 0) && (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 2 else 1)) % q) 1 + 1) % q == 0))
     | some a, none =>
         ((a + 1) % q == 0) &&
         ((41 % q == 0) || (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 2 else 1)) % q) 1 + 1) % q == 0))
     | none, some b =>
         ((b + 1) % q == 0) &&
         ((41 % q == 0) || (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 2 else 1)) % q) 1 + 1) % q == 0))
     | some a, some b =>
         if a == b then (a + 1) % (q * q) == 0 else ((a + 1) % q == 0) && ((b + 1) % q == 0))
  have hAll : certs.all checkCert = true := by decide
  have hCov : ([6, 10, 12, 14, 15, 16, 17, 20, 22, 24, 25, 26, 33, 34, 35, 37, 38, 41, 46, 55, 56, 57, 59, 62, 63, 65, 68, 69, 74, 76, 77, 81, 82, 83, 86, 94, 95, 97, 107, 113, 116, 117, 118, 122, 131, 133, 134, 142, 143, 146, 149, 152, 155, 157, 159, 166, 178, 192, 194, 196, 200] : List ℕ).all (fun d0 => certs.any (fun c => c.1 == d0)) = true := by decide
  intro d hd hmod
  have hdl : d ∈ ([6, 10, 12, 14, 15, 16, 17, 20, 22, 24, 25, 26, 33, 34, 35, 37, 38, 41, 46, 55, 56, 57, 59, 62, 63, 65, 68, 69, 74, 76, 77, 81, 82, 83, 86, 94, 95, 97, 107, 113, 116, 117, 118, 122, 131, 133, 134, 142, 143, 146, 149, 152, 155, 157, 159, 166, 178, 192, 194, 196, 200] : List ℕ) := by simpa using hd
  have hcov := List.all_eq_true.mp hCov d hdl
  simp only [List.any_eq_true, beq_iff_eq] at hcov
  obtain ⟨⟨d0, q, l1, l2⟩, hmem, heq⟩ := hcov
  dsimp only at heq; subst heq
  have hok := List.all_eq_true.mp hAll (d0, q, l1, l2) hmem
  have hAB : (1 + 2 ^ d0) * 41 ∣ (2 ^ m + 1) * (1 + 3 ^ e) := mul_dvd_mul (by simpa [add_comm 1 (2 ^ d0)] using tpd hmod) hextra
  exact kill_of_z3_cert hbigP hP E hAB hok


set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2.H2 := by
  rintro ⟨K1, h1⟩ h2 h3 h4 E_lim
  obtain ⟨K2, hK2⟩ := h2 E_lim
  obtain ⟨K3, hK3⟩ := h3 E_lim
  obtain ⟨K4, hK4⟩ := h4 E_lim
  refine ⟨max K1 (max K2 (max K3 K4)), ?_⟩
  intro n hn honly3 hcases hD3 he_le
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
  have hPn : ∀ p ∈ P, p ∣ n := fun p hp =>
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
  have h2gen := kill_2_gen hP E
  rcases hcases with he5 | he7 | he11 | he13 | he19 | he41
  · rw [he5] at E
    obtain ⟨S1, -, -, -, -, -, S7, -⟩ := facts hP (prime_dvd_prime_pow Nat.prime_three) E
    have h61 : 61 ∈ P := S7 61 (by norm_num) (by norm_num) (by decide) (by norm_num)
    have h31 : 31 ∈ P := S1 31 (by norm_num) (by norm_num) (by decide) 61 h61 (by norm_num)
    exact (h1 n hn honly3 h2gen (Or.inl ⟨he5, hPn 31 h31, hPn 61 h61⟩)).trans (le_max_left _ _)
  · rw [he7] at E
    obtain ⟨S1, -, -, -, -, -, S7, -⟩ := facts hP (prime_dvd_prime_pow Nat.prime_three) E
    have h547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (by decide) (by norm_num)
    have h137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (by decide) 547 h547 (by norm_num)
    have h23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (by decide) 137 h137 (by norm_num)
    exact (h1 n hn honly3 h2gen (Or.inr (Or.inl ⟨he7, hPn 23 h23, hPn 137 h137, hPn 547 h547⟩))).trans (le_max_left _ _)
  · rw [he11] at E
    obtain ⟨S1, -, -, -, -, -, S7, -⟩ := facts hP (prime_dvd_prime_pow Nat.prime_three) E
    have h67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (by decide) (by norm_num)
    have h661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (by decide) (by norm_num)
    have h17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (by decide) 67 h67 (by norm_num)
    have h331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (by decide) 661 h661 (by norm_num)
    have h83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (by decide) 331 h331 (by norm_num)
    have h7 : 7 ∈ P := S1 7 (by norm_num) (by norm_num) (by decide) 83 h83 (by norm_num)
    have h6n : ∀ p ∈ ({7, 17, 67, 83, 331, 661} : Finset ℕ), p ∣ n := by
      intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hPn _ (by assumption)
    exact (h1 n hn honly3 h2gen (Or.inr (Or.inr (Or.inl ⟨he11, h6n⟩)))).trans (le_max_left _ _)
  · rw [he13] at E
    obtain ⟨S1, -, -, -, -, -, S7, -⟩ := facts hP (prime_dvd_prime_pow Nat.prime_three) E
    have h398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (by decide) (by norm_num)
    have h17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (by decide) 398581 h398581 (by norm_num)
    have h19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (by decide) 398581 h398581 (by norm_num)
    have h617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (by decide) 398581 h398581 (by norm_num)
    have h5 : 5 ∈ P := S1 5 Nat.prime_five (by norm_num) (by decide) 19 h19 (by norm_num)
    have h103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (by decide) 617 h617 (by norm_num)
    have h13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (by decide) 103 h103 (by norm_num)
    have h7 : 7 ∈ P := S1 7 (by norm_num) (by norm_num) (by decide) 13 h13 (by norm_num)
    have h8n : ∀ p ∈ ({5, 7, 13, 17, 19, 103, 617, 398581} : Finset ℕ), p ∣ n := by
      intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hPn _ (by assumption)
    exact (h1 n hn honly3 h2gen (Or.inr (Or.inr (Or.inr (Or.inl ⟨he13, h8n⟩))))).trans (le_max_left _ _)
  · rw [he19] at E
    obtain ⟨S1, -, -, -, -, -, S7, -⟩ := facts hP (prime_dvd_prime_pow Nat.prime_three) E
    have h2851 : 2851 ∈ P := S7 2851 (by norm_num) (by norm_num) (by decide) (by norm_num)
    have h101917 : 101917 ∈ P := S7 101917 (by norm_num) (by norm_num) (by decide) (by norm_num)
    have h23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (by decide) 2851 h2851 (by norm_num)
    have h31 : 31 ∈ P := S1 31 (by norm_num) (by norm_num) (by decide) 2851 h2851 (by norm_num)
    have h131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (by decide) 101917 h101917 (by norm_num)
    have h389 : 389 ∈ P := S1 389 (by norm_num) (by norm_num) (by decide) 101917 h101917 (by norm_num)
    have h11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (by decide) 131 h131 (by norm_num)
    have h5 : 5 ∈ P := S1 5 Nat.prime_five (by norm_num) (by decide) 389 h389 (by norm_num)
    have h13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (by decide) 389 h389 (by norm_num)
    have h7 : 7 ∈ P := S1 7 (by norm_num) (by norm_num) (by decide) 13 h13 (by norm_num)
    have h10n : ∀ p ∈ ({5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917} : Finset ℕ), p ∣ n := by
      intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hPn _ (by assumption)
    exact (h1 n hn honly3 h2gen (Or.inr (Or.inr (Or.inr (Or.inr ⟨he19, h10n⟩))))).trans (le_max_left _ _)
  · obtain ⟨F1, -, -, -, -, -, F7, -⟩ := facts hP (prime_dvd_prime_pow Nat.prime_three) E
    rcases Nat.even_or_odd (n.factorization 3) with he_ev | he_odd
    · have hmod2 : n.factorization 3 % 2 = 0 := Nat.even_iff.mp he_ev
      by_cases he4 : n.factorization 3 % 4 = 2
      · have h5s : 5 ∣ 1 + 3 ^ n.factorization 3 :=
          (by norm_num : 5 ∣ 1 + 3 ^ 2).trans (one_add_pow_dvd_of_odd_mul (z := 3) (by omega : n.factorization 3 % (2 * 2) = 2))
        have h5P : 5 ∈ P := F7 5 Nat.prime_five (by norm_num) (by decide) h5s
        have h3ex := kill_3_2mod4 hP E
        have h2ex := kill_2_with_5 hP E h5s
        exact (hK3 n hn honly3 he4 (by omega) he_le h5s (hPn 5 h5P) h3ex h2ex).trans
          (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
      · have h4dvd : 4 ∣ n.factorization 3 := Nat.dvd_of_mod_eq_zero (by omega)
        by_cases he8 : n.factorization 3 % 8 = 4
        · have h41s : 41 ∣ 1 + 3 ^ n.factorization 3 :=
            (by norm_num : 41 ∣ 1 + 3 ^ 4).trans (one_add_pow_dvd_of_odd_mul (z := 3) (by omega : n.factorization 3 % (2 * 4) = 4))
          have h41P : 41 ∈ P := F7 41 (by norm_num) (by norm_num) (by decide) h41s
          have h7P : 7 ∈ P := F1 7 (by norm_num) (by norm_num) (by decide) 41 h41P (by decide)
          have h3ex := kill_3_4mod8 hP E
          have h2ex := kill_2_with_41 hP E h41s
          exact (hK4 n hn honly3 h4dvd (by omega) he_le (Or.inl ⟨he8, h41s, hPn 41 h41P, hPn 7 h7P, h3ex, h2ex⟩)).trans
            (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
        · have hne8  : n.factorization 3 % 16 ≠ 8  := hD3 8  (by decide)
          have hne16 : n.factorization 3 % 32 ≠ 16 := hD3 16 (by decide)
          have hne32 : n.factorization 3 % 64 ≠ 32 := hD3 32 (by decide)
          have h64dvd : 64 ∣ n.factorization 3 := Nat.dvd_of_mod_eq_zero (by omega)
          have h64le : 64 ≤ n.factorization 3 := by
            have : n.factorization 3 % 64 = 0 := Nat.mod_eq_zero_of_dvd h64dvd
            omega
          have h3ex := kill_3_8dvd hP E
          exact (hK4 n hn honly3 h4dvd (by omega) he_le (Or.inr ⟨h64dvd, h64le, h3ex, h2gen⟩)).trans
            (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    · have h3ex := kill_3_odd hP E
      exact (hK2 n hn honly3 he_odd he41 he_le h3ex h2gen).trans ((le_max_left _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R2_H2_R3
