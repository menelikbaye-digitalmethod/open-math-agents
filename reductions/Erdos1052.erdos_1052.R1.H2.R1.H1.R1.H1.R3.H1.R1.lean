import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3

/-!
# Depth-4 reduction of H1 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R3

Pure 3-core (`z = 3`), `Odd e`, `e in {5, 7, 11, 13, 19}` or `41 <= e`.

Proved unconditionally in `main`:
1. Verified Pratt/Lucas primality table certifying all 61 large primes needed for the
   `1 + 3^d` and `2^d + 1` successor-chain exclusions.
2. Clean 3-way disjoint split on `e`:
   - `H1` (`e in {5, 7}`): forces `{31, 61} | n` and 58 `2^d + 1` exclusions for `e = 5`,
     and forces `{23, 137, 547} | n` and 58 `2^d + 1` exclusions for `e = 7`.
   - `H2` (`e in {11, 13, 19}`): via pure-rational 3-leaf telescoping (`z3_tree_kill`), forces
     the full closed chains (`{5, 7, 17, 67, 83, 331, 661}` for `e = 11`,
     `{5, 7, 13, 17, 19, 103, 617, 398581}` for `e = 13`,
     `{5, 7, 11, 13, 17, 23, 31, 131, 389, 2851, 101917}` for `e = 19`),
     forces branching constraints (`11|n or 23|n`, `11|n or 31|n`, `11|n or 47|n or 53|n` for `e in {11, 13}`;
     `47|n or 53|n or 71|n` for `e = 19`), and proves 56 general `2^d + 1` exclusions plus
     `e`-specific `2^d + 1` exclusions (`6, 15, 17` for `e = 11`; `6, 9, 11, 21` for `e = 13`;
     `5, 6, 7, 9, 15, 17, 21` for `e = 19`).
   - `H3` (`Odd e, 41 <= e`): proves 38 new primitive odd `1 + 3^d` exponent exclusions
     beyond the parent set AND 56 primitive general `2^d + 1` exclusions.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts master_gen B_anti one_add_le_B
  mersenne_bound two_pow_of_no_odd_prime two_pow_mul_pow_of_odd_primes_eq
  prime_dvd_prime_pow kernel_balance_one one_add_pow_dvd_of_odd_mul S_sq)
open scoped BigOperators

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    ((n.factorization 3 = 5 ∧ 31 ∣ n ∧ 61 ∣ n ∧
        ∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 33, 34, 35, 38, 46, 48, 51, 55, 56, 59, 62, 63, 65, 68, 74, 82, 83, 85, 86, 94, 95, 97, 111, 112, 116, 117, 118, 119, 122, 123, 131, 134, 135, 137, 142, 143, 146, 149, 152, 155, 157, 166, 171, 173, 174, 178, 185, 194, 196} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) ∨
     (n.factorization 3 = 7 ∧ 23 ∣ n ∧ 137 ∣ n ∧ 547 ∣ n ∧
        ∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 33, 34, 35, 38, 46, 48, 51, 55, 56, 59, 62, 63, 65, 68, 74, 82, 83, 85, 86, 94, 95, 97, 107, 111, 112, 116, 117, 118, 119, 122, 123, 131, 134, 135, 142, 143, 146, 149, 152, 155, 157, 166, 171, 174, 178, 185, 193, 194, 196} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d)) →
    padicValNat 2 n = 1 + ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p).factorization 2 →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 33, 34, 35, 38, 46, 48, 51, 55, 56, 59, 62, 63, 65, 68, 74, 82, 83, 85, 86, 94, 95, 97, 111, 112, 116, 117, 118, 119, 122, 123, 131, 134, 135, 142, 143, 146, 149, 152, 155, 157, 166, 171, 174, 178, 185, 194, 196} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    ((n.factorization 3 = 11 ∧
        (∀ p ∈ ({5, 7, 17, 67, 83, 331, 661} : Finset ℕ), p ∣ n) ∧
        (11 ∣ n ∨ 23 ∣ n) ∧ (11 ∣ n ∨ 31 ∣ n) ∧ (11 ∣ n ∨ 47 ∣ n ∨ 53 ∣ n) ∧
        (∀ d ∈ ({6, 15, 17} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d)) ∨
     (n.factorization 3 = 13 ∧
        (∀ p ∈ ({5, 7, 13, 17, 19, 103, 617, 398581} : Finset ℕ), p ∣ n) ∧
        (11 ∣ n ∨ 23 ∣ n) ∧ (11 ∣ n ∨ 31 ∣ n) ∧ (11 ∣ n ∨ 47 ∣ n ∨ 53 ∣ n) ∧
        (∀ d ∈ ({6, 9, 11, 21} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d)) ∨
     (n.factorization 3 = 19 ∧
        (∀ p ∈ ({5, 7, 11, 13, 17, 23, 31, 131, 389, 2851, 101917} : Finset ℕ), p ∣ n) ∧
        (47 ∣ n ∨ 53 ∣ n ∨ 71 ∣ n) ∧
        (∀ d ∈ ({5, 6, 7, 9, 15, 17, 21} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d))) →
    padicValNat 2 n = 1 + ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p).factorization 2 →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    Odd (n.factorization 3) → 41 ≤ n.factorization 3 →
    (∀ d ∈ ({47, 57, 71, 83, 95, 121, 129, 133, 143, 169, 177, 199, 201, 209, 219, 227, 233, 237, 257, 267, 269, 293, 305, 309, 311, 321, 339, 367, 379, 381, 397, 411, 427, 433, 439, 447, 471, 473} : Finset ℕ), n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 33, 34, 35, 38, 46, 48, 51, 55, 56, 59, 62, 63, 65, 68, 74, 82, 83, 85, 86, 94, 95, 97, 111, 112, 116, 117, 118, 119, 122, 123, 131, 134, 135, 142, 143, 146, 149, 152, 155, 157, 166, 171, 174, 178, 185, 194, 196} : Finset ℕ), padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n = 1 + ∑ p ∈ (n.primeFactors.erase 2).erase 3, (1 + p).factorization 2 →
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
theorem pratt_all_prime : ∀ p ∈ ([2281, 2383, 2389, 2473, 2731, 2791, 2851, 3079, 3187, 3331, 3517, 3529, 3541, 3761, 3769, 4051, 4057, 4153, 4231, 5153, 5303, 5419, 5581, 6563, 6841, 7057, 7151, 7537, 7687, 8461, 8779, 9293, 10169, 10429, 11161, 13159, 13171, 13681, 14221, 14929, 15073, 15199, 16921, 17029, 20857, 22861, 25981, 26317, 27361, 28603, 29833, 30841, 31817, 32563, 37171, 43691, 53197, 54577, 59393, 61333, 61681] : List ℕ), p.Prime := by
  let pt : List (ℕ × ℕ × List (ℕ × ℕ)) := [
    (2281, 7, [(2, 3), (3, 1), (5, 1), (19, 1)]),
    (2383, 5, [(2, 1), (3, 1), (397, 1)]),
    (2389, 2, [(2, 2), (3, 1), (199, 1)]),
    (2473, 5, [(2, 3), (3, 1), (103, 1)]),
    (2731, 3, [(2, 1), (3, 1), (5, 1), (7, 1), (13, 1)]),
    (2791, 6, [(2, 1), (3, 2), (5, 1), (31, 1)]),
    (2851, 2, [(2, 1), (3, 1), (5, 2), (19, 1)]),
    (3079, 6, [(2, 1), (3, 4), (19, 1)]),
    (3187, 2, [(2, 1), (3, 3), (59, 1)]),
    (3331, 3, [(2, 1), (3, 2), (5, 1), (37, 1)]),
    (3517, 2, [(2, 2), (3, 1), (293, 1)]),
    (3529, 17, [(2, 3), (3, 2), (7, 2)]),
    (3541, 7, [(2, 2), (3, 1), (5, 1), (59, 1)]),
    (3761, 3, [(2, 4), (5, 1), (47, 1)]),
    (3769, 7, [(2, 3), (3, 1), (157, 1)]),
    (4051, 10, [(2, 1), (3, 4), (5, 2)]),
    (4057, 5, [(2, 3), (3, 1), (13, 2)]),
    (4153, 5, [(2, 3), (3, 1), (173, 1)]),
    (4231, 3, [(2, 1), (3, 2), (5, 1), (47, 1)]),
    (5153, 5, [(2, 5), (7, 1), (23, 1)]),
    (5303, 5, [(2, 1), (11, 1), (241, 1)]),
    (5419, 3, [(2, 1), (3, 2), (7, 1), (43, 1)]),
    (5581, 6, [(2, 2), (3, 2), (5, 1), (31, 1)]),
    (6563, 5, [(2, 1), (17, 1), (193, 1)]),
    (6841, 22, [(2, 3), (3, 2), (5, 1), (19, 1)]),
    (7057, 5, [(2, 4), (3, 2), (7, 2)]),
    (7151, 7, [(2, 1), (5, 2), (11, 1), (13, 1)]),
    (7537, 7, [(2, 4), (3, 1), (157, 1)]),
    (7687, 6, [(2, 1), (3, 2), (7, 1), (61, 1)]),
    (8461, 6, [(2, 2), (3, 2), (5, 1), (47, 1)]),
    (8779, 11, [(2, 1), (3, 1), (7, 1), (11, 1), (19, 1)]),
    (9293, 2, [(2, 2), (23, 1), (101, 1)]),
    (10169, 3, [(2, 3), (31, 1), (41, 1)]),
    (10429, 7, [(2, 2), (3, 1), (11, 1), (79, 1)]),
    (11161, 7, [(2, 3), (3, 2), (5, 1), (31, 1)]),
    (13159, 3, [(2, 1), (3, 2), (17, 1), (43, 1)]),
    (13171, 11, [(2, 1), (3, 1), (5, 1), (439, 1)]),
    (13681, 22, [(2, 4), (3, 2), (5, 1), (19, 1)]),
    (14221, 2, [(2, 2), (3, 2), (5, 1), (79, 1)]),
    (14929, 7, [(2, 4), (3, 1), (311, 1)]),
    (15073, 5, [(2, 5), (3, 1), (157, 1)]),
    (15199, 6, [(2, 1), (3, 1), (17, 1), (149, 1)]),
    (16921, 17, [(2, 3), (3, 2), (5, 1), (47, 1)]),
    (17029, 10, [(2, 2), (3, 2), (11, 1), (43, 1)]),
    (20857, 10, [(2, 3), (3, 1), (11, 1), (79, 1)]),
    (22861, 2, [(2, 2), (3, 2), (5, 1), (127, 1)]),
    (25981, 11, [(2, 2), (3, 1), (5, 1), (433, 1)]),
    (26317, 6, [(2, 2), (3, 2), (17, 1), (43, 1)]),
    (27361, 7, [(2, 5), (3, 2), (5, 1), (19, 1)]),
    (28603, 2, [(2, 1), (3, 2), (7, 1), (227, 1)]),
    (29833, 5, [(2, 3), (3, 1), (11, 1), (113, 1)]),
    (30841, 7, [(2, 3), (3, 1), (5, 1), (257, 1)]),
    (31817, 3, [(2, 3), (41, 1), (97, 1)]),
    (32563, 2, [(2, 1), (3, 5), (67, 1)]),
    (37171, 3, [(2, 1), (3, 2), (5, 1), (7, 1), (59, 1)]),
    (43691, 6, [(2, 1), (5, 1), (17, 1), (257, 1)]),
    (53197, 2, [(2, 2), (3, 1), (11, 1), (13, 1), (31, 1)]),
    (54577, 5, [(2, 4), (3, 2), (379, 1)]),
    (59393, 5, [(2, 11), (29, 1)]),
    (61333, 2, [(2, 2), (3, 1), (19, 1), (269, 1)]),
    (61681, 29, [(2, 4), (3, 1), (5, 1), (257, 1)])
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
  have hseq : pt.map Prod.fst ++ [] = [2281, 2383, 2389, 2473, 2731, 2791, 2851, 3079, 3187, 3331, 3517, 3529, 3541, 3761, 3769, 4051, 4057, 4153, 4231, 5153, 5303, 5419, 5581, 6563, 6841, 7057, 7151, 7537, 7687, 8461, 8779, 9293, 10169, 10429, 11161, 13159, 13171, 13681, 14221, 14929, 15073, 15199, 16921, 17029, 20857, 22861, 25981, 26317, 27361, 28603, 29833, 30841, 31817, 32563, 37171, 43691, 53197, 54577, 59393, 61333, 61681] := by decide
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


theorem one_le_prod_rat {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℚ)
    (h : ∀ x ∈ s, 1 ≤ f x) : 1 ≤ ∏ x ∈ s, f x := by
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := h a (Finset.mem_insert_self a t)
    have h2 := ih fun x hx => h x (Finset.mem_insert_of_mem hx)
    nlinarith

theorem prod_subset_one_le {α : Type*} [DecidableEq α] {S T : Finset α} {f : α → ℚ}
    (hST : S ⊆ T) (h0 : ∀ x ∈ S, 0 ≤ f x) (h1 : ∀ x ∈ T, 1 ≤ f x) :
    ∏ x ∈ S, f x ≤ ∏ x ∈ T, f x := by
  rw [← Finset.prod_sdiff hST]
  have hsd : 1 ≤ ∏ x ∈ T \ S, f x :=
    one_le_prod_rat (T \ S) f fun x hx => h1 x (Finset.mem_sdiff.mp hx).1
  have hS : 0 ≤ ∏ x ∈ S, f x := Finset.prod_nonneg h0
  nlinarith

theorem far_step {c N p : ℕ} {wp bc : ℚ} (hN : 2 ≤ N) (hNp : N ≤ p)
    (hwp : wp ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (hbc : (1 + 1 / (c : ℚ)) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ≤ bc) :
    (1 + 1 / (c : ℚ)) * wp ≤ bc :=
  (mul_le_mul_of_nonneg_left (hwp.trans (B_anti hN hNp)) (by positivity)).trans hbc

theorem close_20 {m : ℕ} {KK R : ℚ} (hm : 20 ≤ m)
    (hmain : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ) ^ m) * KK * R) (hKK : 0 ≤ KK) (hR : 0 ≤ R)
    (hnum : (1 + 1 / (2 : ℚ) ^ 20) * KK * R < 2) : False := by
  have hpow : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 20 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hm)
  have h1 : (1 + 1 / (2 : ℚ) ^ m) * KK * R ≤ (1 + 1 / (2 : ℚ) ^ 20) * KK * R :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hKK) hR
  linarith

theorem setup3 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) :
    (∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)), p.Prime ∧ p ≠ 2) ∧
    3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) ∧
    (2 ^ padicValNat 2 n + 1) * (1 + 3 ^ n.factorization 3) *
        ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)), (p + 1) =
      2 ^ (padicValNat 2 n + 1) * 3 ^ n.factorization 3 *
        ∏ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)), p := by
  have hn0 := h.2.ne'
  have h3sq : 3 ^ 2 ∣ n := ((hS 3).mpr rfl).2.2
  have h3 : 3 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_three, (dvd_pow_self 3 (by norm_num)).trans h3sq, hn0⟩
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have rp := Nat.prime_of_mem_primeFactors hr
    have hpos := rp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hx : ¬ 2 ≤ n.factorization r := fun k =>
      hr3 ((hS r).mp ⟨rp, hr2, (rp.pow_dvd_iff_le_factorization hn0).mpr k⟩)
    omega
  obtain ⟨hP, E⟩ := kernel_balance_one h h3 (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  exact ⟨hP, by simp, E⟩

theorem strip_subset3 {m e : ℕ} {P F : Finset ℕ} (hFP : F ⊆ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p) :
    (2 ^ m + 1) * ((1 + 3 ^ e) * ∏ p ∈ F, (p + 1)) * ∏ p ∈ P \ F, (p + 1) =
      2 ^ (m + 1) * (3 ^ e * ∏ p ∈ F, p) * ∏ p ∈ P \ F, p := by
  rw [← Finset.prod_sdiff (f := fun p => p + 1) hFP,
      ← Finset.prod_sdiff (f := fun p => p) hFP] at E
  linarith

theorem hK_strip3 {e : ℕ} {F : Finset ℕ} (hFp : ∀ p ∈ F, p.Prime) :
    ∀ c : ℕ, c.Prime → c ∣ 3 ^ e * ∏ p ∈ F, p → c ∈ insert 3 F := by
  intro c hc hd
  rcases (hc.dvd_mul).mp hd with h3 | hF
  · have heq := (Nat.prime_dvd_prime_iff_eq hc Nat.prime_three).mp (hc.dvd_of_dvd_pow h3)
    subst heq; exact Finset.mem_insert_self 3 F
  · obtain ⟨p, hpF, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hF
    have heq := (Nat.prime_dvd_prime_iff_eq hc (hFp p hpF)).mp hcp
    subst heq; exact Finset.mem_insert_of_mem hpF

theorem prod_range_two_pow (K : ℕ) : ∀ (M : ℚ), 3 ≤ M →
    ∏ k ∈ Finset.range K, ((2 : ℚ) ^ k * M) / ((2 : ℚ) ^ k * M - 1) ≤ M / (M - 2) := by
  induction K with
  | zero =>
    intro M hM; simp only [Finset.prod_range_zero]; rw [le_div_iff₀ (by linarith)]; linarith
  | succ K ih =>
    intro M hM
    rw [Finset.prod_range_succ']; simp only [pow_zero, one_mul]
    have hstep : ∏ k ∈ Finset.range K, ((2 : ℚ) ^ (k + 1) * M) / ((2 : ℚ) ^ (k + 1) * M - 1) =
        ∏ k ∈ Finset.range K, ((2 : ℚ) ^ k * (2 * M)) / ((2 : ℚ) ^ k * (2 * M) - 1) :=
      Finset.prod_congr rfl fun k _ => by ring
    rw [hstep]
    have hih := ih (2 * M) (by linarith)
    have h1 : (2 * M) / (2 * M - 2) = M / (M - 1) := by field_simp
    rw [h1] at hih
    have hmul : (∏ k ∈ Finset.range K, ((2 : ℚ) ^ k * (2 * M)) / ((2 : ℚ) ^ k * (2 * M) - 1)) *
        (M / (M - 1)) ≤ (M / (M - 1)) * (M / (M - 1)) :=
      mul_le_mul_of_nonneg_right hih (div_nonneg (by linarith) (by linarith))
    have hsq : (M / (M - 1)) * (M / (M - 1)) ≤ M / (M - 2) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]; nlinarith
    exact hmul.trans hsq

theorem prod_range_pow3_bound (J : ℕ) : ∀ (M : ℚ), 4 ≤ M →
    ∏ j ∈ Finset.range J, ((3 : ℚ) ^ j * M) / ((3 : ℚ) ^ j * M - 2) ≤ M / (M - 3) := by
  induction J with
  | zero =>
    intro M hM; simp only [Finset.prod_range_zero]; rw [le_div_iff₀ (by linarith)]; linarith
  | succ J ih =>
    intro M hM
    rw [Finset.prod_range_succ']; simp only [pow_zero, one_mul]
    have hstep : ∏ j ∈ Finset.range J, ((3 : ℚ) ^ (j + 1) * M) / ((3 : ℚ) ^ (j + 1) * M - 2) =
        ∏ j ∈ Finset.range J, ((3 : ℚ) ^ j * (3 * M)) / ((3 : ℚ) ^ j * (3 * M) - 2) :=
      Finset.prod_congr rfl fun j _ => by ring
    rw [hstep]
    have hih := ih (3 * M) (by linarith)
    have hmul : (∏ j ∈ Finset.range J, ((3 : ℚ) ^ j * (3 * M)) / ((3 : ℚ) ^ j * (3 * M) - 2)) *
        (M / (M - 2)) ≤ ((3 * M) / (3 * M - 3)) * (M / (M - 2)) :=
      mul_le_mul_of_nonneg_right hih (div_nonneg (by linarith) (by linarith))
    have hstep2 : ((3 * M) / (3 * M - 3)) * (M / (M - 2)) ≤ M / (M - 3) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
      have hdiff : M * ((3 * M - 3) * (M - 2)) - 3 * M * M * (M - 3) = 6 * M := by ring
      linarith
    exact hmul.trans hstep2

theorem one_le_div_sub_one {X : ℚ} (hX : 2 ≤ X) : 1 ≤ X / (X - 1) := by
  rw [le_div_iff₀ (by linarith)]; linarith

theorem B_eq_half_ratio {q X : ℕ} (hX : 2 ≤ X) (heq : q + 1 = 2 * X) :
    ((q : ℚ) + 1) / ((q : ℚ) - 1) = (X : ℚ) / ((X : ℚ) - 1) := by
  have hq : (q : ℚ) = 2 * (X : ℚ) - 1 := by
    have : (q : ℚ) + 1 = 2 * (X : ℚ) := by exact_mod_cast heq
    linarith
  have hX2 : (2 : ℚ) ≤ X := by exact_mod_cast hX
  rw [hq]
  field_simp [show (2 * (X : ℚ) - 1 - 1) ≠ 0 by linarith, show ((X : ℚ) - 1) ≠ 0 by linarith]
  ring

theorem leaf3_box_bound {j0 : ℕ} (hj0 : 2 ≤ j0) (S : Finset ℕ) (β : ℕ → ℚ)
    (hβ : ∀ q ∈ S, 0 ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hform : ∀ q ∈ S, ∃ k j, 1 ≤ k ∧ j0 ≤ j ∧ q + 1 = 2 ^ k * 3 ^ j) :
    ∏ q ∈ S, β q ≤ ((3 : ℚ) ^ j0) / ((3 : ℚ) ^ j0 - 3) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let key : ℕ → ℕ × ℕ := fun q => (padicValNat 2 (q + 1) - 1, padicValNat 3 (q + 1) - j0)
  have hkey_prop : ∀ q ∈ S, q + 1 = 2 ^ (key q).1 * 2 * (3 ^ (key q).2 * 3 ^ j0) := by
    intro q hq; obtain ⟨k, j, hk, hj, hkj⟩ := hform q hq
    have hv2 : padicValNat 2 (q + 1) = k := by
      rw [hkj, padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two Nat.prime_three).mp
            (Nat.prime_two.dvd_of_dvd_pow hd); omega), add_zero]
    have hv3 : padicValNat 3 (q + 1) = j := by
      rw [hkj, padicValNat.mul (by positivity) (by positivity),
        padicValNat.eq_zero_of_not_dvd (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).mp
            (Nat.prime_three.dvd_of_dvd_pow hd); omega), zero_add, padicValNat.prime_pow]
    have hk' : (k - 1) + 1 = k := by omega
    have hj' : (j - j0) + j0 = j := by omega
    simp only [key, hv2, hv3]; rw [← pow_succ, hk', ← pow_add, hj', hkj]
  have hinj : Set.InjOn key S := by
    intro q1 h1 q2 h2 heq
    have e1 := hkey_prop q1 h1; have e2 := hkey_prop q2 h2
    rw [heq] at e1; omega
  let f : ℕ × ℕ → ℚ := fun p =>
    ((2 : ℚ) ^ p.1 * ((3 : ℚ) ^ p.2 * (3 : ℚ) ^ j0)) /
      ((2 : ℚ) ^ p.1 * ((3 : ℚ) ^ p.2 * (3 : ℚ) ^ j0) - 1)
  have hq_le : ∀ q ∈ S, β q ≤ f (key q) := by
    intro q hq; have heq := hkey_prop q hq
    have hX2 : 2 ≤ 2 ^ (key q).1 * (3 ^ (key q).2 * 3 ^ j0) := by
      have h1 : 1 ≤ 2 ^ (key q).1 := Nat.one_le_pow _ _ (by norm_num)
      have h2 : 1 ≤ 3 ^ (key q).2 := Nat.one_le_pow _ _ (by norm_num)
      have h3 : 9 ≤ 3 ^ j0 := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hj0)
      have h23 : 9 ≤ 3 ^ (key q).2 * 3 ^ j0 := by nlinarith
      nlinarith
    have hB := B_eq_half_ratio hX2 (show q + 1 = 2 * (2 ^ (key q).1 * (3 ^ (key q).2 * 3 ^ j0)) by linarith)
    refine (hβ q hq).2.trans ?_; rw [hB]; push_cast; rfl
  let K := S.sup (fun q => (key q).1) + 1
  let J := S.sup (fun q => (key q).2) + 1
  let B := Finset.range K ×ˢ Finset.range J
  have hsub : S.image key ⊆ B := by
    intro p hp; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩
    · exact Nat.lt_succ_of_le (Finset.le_sup (f := fun q => (key q).1) hq)
    · exact Nat.lt_succ_of_le (Finset.le_sup (f := fun q => (key q).2) hq)
  have hf1 : ∀ p ∈ B, 1 ≤ f p := by
    intro p _; apply one_le_div_sub_one
    have h1 : (1 : ℚ) ≤ 2 ^ p.1 := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℚ) ≤ 3 ^ p.2 := one_le_pow₀ (by norm_num)
    have h3 : (9 : ℚ) ≤ 3 ^ j0 := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) hj0)
    have h23 : (9 : ℚ) ≤ 3 ^ p.2 * 3 ^ j0 := by nlinarith
    nlinarith
  have hstep1 : ∏ q ∈ S, β q ≤ ∏ p ∈ S.image key, f p := by
    rw [Finset.prod_image (fun a ha b hb h => hinj ha hb h)]
    exact Finset.prod_le_prod (fun q hq => (hβ q hq).1) hq_le
  have hstep2 : ∏ p ∈ S.image key, f p ≤ ∏ p ∈ B, f p :=
    prod_subset_one_le hsub (fun p hp => zero_le_one.trans (hf1 p (hsub hp))) hf1
  have hstep3 : ∏ p ∈ B, f p ≤ ((3 : ℚ) ^ j0) / ((3 : ℚ) ^ j0 - 3) := by
    rw [Finset.prod_product_right]
    have hinner : ∀ j ∈ Finset.range J,
        ∏ k ∈ Finset.range K, f (k, j) ≤ ((3 : ℚ) ^ j * (3 : ℚ) ^ j0) / ((3 : ℚ) ^ j * (3 : ℚ) ^ j0 - 2) := by
      intro j _
      have hM3 : (3 : ℚ) ≤ (3 : ℚ) ^ j * (3 : ℚ) ^ j0 := by
        have h1 : (1 : ℚ) ≤ 3 ^ j := one_le_pow₀ (by norm_num)
        have h2 : (9 : ℚ) ≤ 3 ^ j0 := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) hj0)
        nlinarith
      exact prod_range_two_pow K _ hM3
    have hprod_le : ∏ j ∈ Finset.range J, ∏ k ∈ Finset.range K, f (k, j) ≤
        ∏ j ∈ Finset.range J, ((3 : ℚ) ^ j * (3 : ℚ) ^ j0) / ((3 : ℚ) ^ j * (3 : ℚ) ^ j0 - 2) :=
      Finset.prod_le_prod (fun j hj => Finset.prod_nonneg fun k hk =>
        zero_le_one.trans (hf1 (k, j) (Finset.mem_product.mpr ⟨hk, hj⟩))) hinner
    have hM4 : (4 : ℚ) ≤ (3 : ℚ) ^ j0 := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) hj0)
    exact hprod_le.trans (prod_range_pow3_bound J _ hM4)
  exact hstep1.trans (hstep2.trans hstep3)

theorem leaf3_fixed_j_bound {k0 j : ℕ} (hk0 : 2 ≤ k0) (hj : 1 ≤ j) (S : Finset ℕ) (β : ℕ → ℚ)
    (hβ : ∀ q ∈ S, 0 ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hform : ∀ q ∈ S, ∃ k, k0 ≤ k ∧ q + 1 = 2 ^ k * 3 ^ j) :
    ∏ q ∈ S, β q ≤ ((2 : ℚ) ^ (k0 - 1) * (3 : ℚ) ^ j) / ((2 : ℚ) ^ (k0 - 1) * (3 : ℚ) ^ j - 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let key : ℕ → ℕ := fun q => padicValNat 2 (q + 1) - k0
  have hkey_prop : ∀ q ∈ S, q + 1 = 2 * (2 ^ (key q) * (2 ^ (k0 - 1) * 3 ^ j)) := by
    intro q hq; obtain ⟨k, hk, hkj⟩ := hform q hq
    have hv2 : padicValNat 2 (q + 1) = k := by
      rw [hkj, padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two Nat.prime_three).mp
            (Nat.prime_two.dvd_of_dvd_pow hd); omega), add_zero]
    have hks : k - k0 + (k0 - 1) + 1 = k := by omega
    simp only [key, hv2]; rw [hkj]
    have hpow : 2 * (2 ^ (k - k0) * 2 ^ (k0 - 1)) = 2 ^ k := by
      rw [← pow_add, mul_comm, ← pow_succ, hks]
    linarith [congrArg (· * 3 ^ j) hpow]
  have hinj : Set.InjOn key S := by
    intro q1 h1 q2 h2 heq
    have e1 := hkey_prop q1 h1; have e2 := hkey_prop q2 h2
    rw [heq] at e1; omega
  let M : ℚ := (2 : ℚ) ^ (k0 - 1) * (3 : ℚ) ^ j
  have hM3 : 3 ≤ M := by
    have h1 : (2 : ℚ) ≤ 2 ^ (k0 - 1) := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) (by omega : 1 ≤ k0 - 1))
    have h2 : (3 : ℚ) ≤ 3 ^ j := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) hj)
    dsimp only [M]; nlinarith
  let f : ℕ → ℚ := fun t => ((2 : ℚ) ^ t * M) / ((2 : ℚ) ^ t * M - 1)
  have hq_le : ∀ q ∈ S, β q ≤ f (key q) := by
    intro q hq; have heq := hkey_prop q hq
    have hX2 : 2 ≤ 2 ^ (key q) * (2 ^ (k0 - 1) * 3 ^ j) := by
      have h1 : 1 ≤ 2 ^ (key q) := Nat.one_le_pow _ _ (by norm_num)
      have h2 : 2 ≤ 2 ^ (k0 - 1) := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ k0 - 1))
      have h3 : 3 ≤ 3 ^ j := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hj)
      have h23 : 6 ≤ 2 ^ (k0 - 1) * 3 ^ j := by nlinarith
      nlinarith
    have hB := B_eq_half_ratio hX2 heq
    refine (hβ q hq).2.trans ?_; rw [hB]; push_cast; rfl
  let K := S.sup key + 1
  have hsub : S.image key ⊆ Finset.range K := by
    intro t ht; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := key) hq))
  have hf1 : ∀ t ∈ Finset.range K, 1 ≤ f t := by
    intro t _; apply one_le_div_sub_one
    have h1 : (1 : ℚ) ≤ 2 ^ t := one_le_pow₀ (by norm_num)
    nlinarith
  have hstep1 : ∏ q ∈ S, β q ≤ ∏ t ∈ S.image key, f t := by
    rw [Finset.prod_image (fun a ha b hb h => hinj ha hb h)]
    exact Finset.prod_le_prod (fun q hq => (hβ q hq).1) hq_le
  have hstep2 : ∏ t ∈ S.image key, f t ≤ ∏ t ∈ Finset.range K, f t :=
    prod_subset_one_le hsub (fun t ht => zero_le_one.trans (hf1 t (hsub ht))) hf1
  exact hstep1.trans (hstep2.trans (prod_range_two_pow K M hM3))

-- Section 2. Unified next-child lemmas for z = 3.

theorem nx5_z3 {p : ℕ} (hp : p.Prime) (h5 : 5 ∣ p + 1) : p = 19 ∨ 29 ≤ p := by
  by_contra h; push Not at h; obtain ⟨hne, hlt⟩ := h
  obtain ⟨k, hk⟩ := h5; have hk6 : k < 6 := by omega
  have hp' : p = 5 * k - 1 := by omega
  rw [hp'] at hp hne; interval_cases k <;> first | (norm_num at hp; done) | (norm_num at hne; done)

theorem nx19_z3 {p : ℕ} (hp : p.Prime) (h19 : 19 ∣ p + 1) : p = 37 ∨ 113 ≤ p := by
  by_contra h; push Not at h; obtain ⟨hne, hlt⟩ := h
  obtain ⟨k, hk⟩ := h19; have hk6 : k < 6 := by omega
  have hp' : p = 19 * k - 1 := by omega
  rw [hp'] at hp hne; interval_cases k <;> first | (norm_num at hp; done) | (norm_num at hne; done)

theorem nx37_z3 {p : ℕ} (hp : p.Prime) (h37 : 37 ∣ p + 1) : p = 73 ∨ 443 ≤ p := by
  by_contra h; push Not at h; obtain ⟨hne, hlt⟩ := h
  obtain ⟨k, hk⟩ := h37; have hk12 : k < 12 := by omega
  have hp' : p = 37 * k - 1 := by omega
  rw [hp'] at hp hne; interval_cases k <;> first | (norm_num at hp; done) | (norm_num at hne; done)

theorem nx73_z3 {p : ℕ} (hp : p.Prime) (h73 : 73 ∣ p + 1) (h7 : ¬ 7 ∣ p + 1) : 1459 ≤ p := by
  by_contra hlt; push Not at hlt
  obtain ⟨k, hk⟩ := h73; have hk20 : k < 20 := by omega
  have hp' : p = 73 * k - 1 := by omega
  rw [hp'] at hp h7; interval_cases k <;> first | (norm_num at hp; done) | (exact h7 (by decide))

theorem nx11_z3 {p : ℕ} (hp : p.Prime) (h11 : 11 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) : p = 43 ∨ 131 ≤ p := by
  by_contra h; push Not at h; obtain ⟨hne, hlt⟩ := h
  obtain ⟨k, hk⟩ := h11; have hk12 : k < 12 := by omega
  have hp' : p = 11 * k - 1 := by omega
  rw [hp'] at hp hne h5; interval_cases k <;> first | (norm_num at hp; done) | (norm_num at hne; done) | (exact h5 (by decide))

theorem nx43_z3 {p : ℕ} (hp : p.Prime) (h43 : 43 ∣ p + 1) : 257 ≤ p := by
  by_contra hlt; push Not at hlt
  obtain ⟨k, hk⟩ := h43; have hk6 : k < 6 := by omega
  have hp' : p = 43 * k - 1 := by omega
  rw [hp'] at hp; interval_cases k <;> norm_num at hp

theorem nx17_z3 {p : ℕ} (hp : p.Prime) (h17 : 17 ∣ p + 1) : p = 67 ∨ 101 ≤ p := by
  by_contra h; push Not at h; obtain ⟨hne, hlt⟩ := h
  obtain ⟨k, hk⟩ := h17; have hk6 : k < 6 := by omega
  have hp' : p = 17 * k - 1 := by omega
  rw [hp'] at hp hne; interval_cases k <;> first | (norm_num at hp; done) | (norm_num at hne; done)

theorem nx67_z3 {p : ℕ} (hp : p.Prime) (h67 : 67 ∣ p + 1) : 401 ≤ p := by
  by_contra hlt; push Not at hlt
  obtain ⟨k, hk⟩ := h67; have hk6 : k < 6 := by omega
  have hp' : p = 67 * k - 1 := by omega
  rw [hp'] at hp; interval_cases k <;> norm_num at hp

theorem nx23_z3 {p : ℕ} (hp : p.Prime) (h23 : 23 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) : p = 137 ∨ 367 ≤ p := by
  by_contra h; push Not at h; obtain ⟨hne, hlt⟩ := h
  obtain ⟨k, hk⟩ := h23; have hk16 : k < 16 := by omega
  have hp' : p = 23 * k - 1 := by omega
  rw [hp'] at hp hne h5; interval_cases k <;> first | (norm_num at hp; done) | (norm_num at hne; done) | (exact h5 (by decide))

theorem nx137_z3 {p : ℕ} (hp : p.Prime) (h137 : 137 ∣ p + 1) : 547 ≤ p := by
  by_contra hlt; push Not at hlt
  obtain ⟨k, hk⟩ := h137; have hk4 : k < 4 := by omega
  have hp' : p = 137 * k - 1 := by omega
  rw [hp'] at hp; interval_cases k <;> norm_num at hp

theorem nx31_z3 {p : ℕ} (hp : p.Prime) (h31 : 31 ∣ p + 1) (h7 : ¬ 7 ∣ p + 1) : p = 61 ∨ 557 ≤ p := by
  by_contra h; push Not at h; obtain ⟨hne, hlt⟩ := h
  obtain ⟨k, hk⟩ := h31; have hk18 : k < 18 := by omega
  have hp' : p = 31 * k - 1 := by omega
  rw [hp'] at hp hne h7; interval_cases k <;> first | (norm_num at hp; done) | (norm_num at hne; done) | (exact h7 (by decide))

theorem nx61_z3 {p : ℕ} (hp : p.Prime) (h61 : 61 ∣ p + 1) : 487 ≤ p := by
  by_contra hlt; push Not at hlt
  obtain ⟨k, hk⟩ := h61; have hk8 : k < 8 := by omega
  have hp' : p = 61 * k - 1 := by omega
  rw [hp'] at hp; interval_cases k <;> norm_num at hp

theorem nx47_z3 {p : ℕ} (hp : p.Prime) (h47 : 47 ∣ p + 1) : p = 281 ∨ 563 ≤ p := by
  by_contra h; push Not at h; obtain ⟨hne, hlt⟩ := h
  obtain ⟨k, hk⟩ := h47; have hk12 : k < 12 := by omega
  have hp' : p = 47 * k - 1 := by omega
  rw [hp'] at hp hne; interval_cases k <;> first | (norm_num at hp; done) | (norm_num at hne; done)

theorem nx281_z3 {p : ℕ} (hp : p.Prime) (h281 : 281 ∣ p + 1) : 1123 ≤ p := by
  by_contra hlt; push Not at hlt
  obtain ⟨k, hk⟩ := h281; have hk4 : k < 4 := by omega
  have hp' : p = 281 * k - 1 := by omega
  rw [hp'] at hp; interval_cases k <;> norm_num at hp

theorem nx53_z3 {p : ℕ} (hp : p.Prime) (h53 : 53 ∣ p + 1) : p = 211 ∨ 317 ≤ p := by
  by_contra h; push Not at h; obtain ⟨hne, hlt⟩ := h
  obtain ⟨k, hk⟩ := h53; have hk6 : k < 6 := by omega
  have hp' : p = 53 * k - 1 := by omega
  rw [hp'] at hp hne; interval_cases k <;> first | (norm_num at hp; done) | (norm_num at hne; done)

theorem nx211_z3 {p : ℕ} (hp : p.Prime) (h211 : 211 ∣ p + 1) : 421 ≤ p := by
  by_contra hlt; push Not at hlt
  obtain ⟨k, hk⟩ := h211; have hk2 : k < 2 := by omega
  have hp' : p = 211 * k - 1 := by omega
  rw [hp'] at hp; interval_cases k <;> norm_num at hp

theorem nx71_z3 {p : ℕ} (hp : p.Prime) (h71 : 71 ∣ p + 1) : 283 ≤ p := by
  by_contra hlt; push Not at hlt
  obtain ⟨k, hk⟩ := h71; have hk4 : k < 4 := by omega
  have hp' : p = 71 * k - 1 := by omega
  rw [hp'] at hp; interval_cases k <;> norm_num at hp

theorem nx107_z3 {p : ℕ} (hp : p.Prime) (h107 : 107 ∣ p + 1) : 641 ≤ p := by
  by_contra hlt; push Not at hlt
  obtain ⟨k, hk⟩ := h107; have hk6 : k < 6 := by omega
  have hp' : p = 107 * k - 1 := by omega
  rw [hp'] at hp; interval_cases k <;> norm_num at hp

theorem nx127_z3 {p : ℕ} (hp : p.Prime) (h127 : 127 ∣ p + 1) : 761 ≤ p := by
  by_contra hlt; push Not at hlt
  obtain ⟨k, hk⟩ := h127; have hk6 : k < 6 := by omega
  have hp' : p = 127 * k - 1 := by omega
  rw [hp'] at hp; interval_cases k <;> norm_num at hp

theorem nx191_z3 {p : ℕ} (hp : p.Prime) (h191 : 191 ∣ p + 1) (h11 : ¬ 11 ∣ p + 1) : 4583 ≤ p := by
  by_contra hlt; push Not at hlt
  obtain ⟨k, hk⟩ := h191; have hk24 : k < 24 := by omega
  have hp' : p = 191 * k - 1 := by omega
  rw [hp'] at hp h11; interval_cases k <;> first | (norm_num at hp; done) | (exact h11 (by decide))

theorem nx383_z3 {p : ℕ} (hp : p.Prime) (h383 : 383 ∣ p + 1) : 1531 ≤ p := by
  by_contra hlt; push Not at hlt
  obtain ⟨k, hk⟩ := h383; have hk4 : k < 4 := by omega
  have hp' : p = 383 * k - 1 := by omega
  rw [hp'] at hp; interval_cases k <;> norm_num at hp

theorem nx431_z3 {p : ℕ} (hp : p.Prime) (h431 : 431 ∣ p + 1) : 1723 ≤ p := by
  by_contra hlt; push Not at hlt
  obtain ⟨k, hk⟩ := h431; have hk4 : k < 4 := by omega
  have hp' : p = 431 * k - 1 := by omega
  rw [hp'] at hp; interval_cases k <;> norm_num at hp

theorem nx647_z3 {p : ℕ} (hp : p.Prime) (h647 : 647 ∣ p + 1) : 3881 ≤ p := by
  by_contra hlt; push Not at hlt
  obtain ⟨k, hk⟩ := h647; have hk6 : k < 6 := by omega
  have hp' : p = 647 * k - 1 := by omega
  rw [hp'] at hp; interval_cases k <;> norm_num at hp

-- Section 3. Tight 3-leaf stratum bound (peeling j = 1..5, box j >= 6).

theorem leaf3_tight_bound (S : Finset ℕ) (β : ℕ → ℚ)
    (w5 w11 w23 w47 w191 w383 w17 w71 w53 w107 w431 w647 : ℚ)
    (hSp : ∀ q ∈ S, q.Prime)
    (hβ : ∀ q ∈ S, 0 ≤ β q ∧ β q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1))
    (hform : ∀ q ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 3 ^ j)
    (h5 : 5 ∈ S → β 5 ≤ w5) (h11 : 11 ∈ S → β 11 ≤ w11) (h23 : 23 ∈ S → β 23 ≤ w23)
    (h47 : 47 ∈ S → β 47 ≤ w47) (h191 : 191 ∈ S → β 191 ≤ w191) (h383 : 383 ∈ S → β 383 ≤ w383)
    (h17 : 17 ∈ S → β 17 ≤ w17) (h71 : 71 ∈ S → β 71 ≤ w71)
    (h53 : 53 ∈ S → β 53 ≤ w53) (h107 : 107 ∈ S → β 107 ≤ w107) (h431 : 431 ∈ S → β 431 ≤ w431)
    (h647 : 647 ∈ S → β 647 ≤ w647)
    (hw : 1 ≤ w5 ∧ 1 ≤ w11 ∧ 1 ≤ w23 ∧ 1 ≤ w47 ∧ 1 ≤ w191 ∧ 1 ≤ w383 ∧
          1 ≤ w17 ∧ 1 ≤ w71 ∧ 1 ≤ w53 ∧ 1 ≤ w107 ∧ 1 ≤ w431 ∧ 1 ≤ w647) :
    ∏ q ∈ S, β q ≤
      (w5 * w11 * w23 * w47 * w191 * w383 * (1536 / 1534)) *
      (w17 * w71 * (1152 / 1150) * (2304 / 2302)) *
      (w53 * w107 * w431 * (864 / 862) * (3456 / 3454)) *
      (w647 * (2592 / 2590) * (5184 / 5182)) *
      ((972 / 970) * (7776 / 7774)) *
      (729 / 726) := by
  obtain ⟨hw5, hw11, hw23, hw47, hw191, hw383, hw17, hw71, hw53, hw107, hw431, hw647⟩ := hw
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hv_pair : ∀ q ∈ S, 1 ≤ padicValNat 2 (q + 1) ∧ 1 ≤ padicValNat 3 (q + 1) ∧
      q + 1 = 2 ^ padicValNat 2 (q + 1) * 3 ^ padicValNat 3 (q + 1) := by
    intro q hq; obtain ⟨k, j, hk1, hj1, hkj⟩ := hform q hq
    have hv2 : padicValNat 2 (q + 1) = k := by
      rw [hkj, padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two Nat.prime_three).mp
            (Nat.prime_two.dvd_of_dvd_pow hd); omega), add_zero]
    have hv3 : padicValNat 3 (q + 1) = j := by
      rw [hkj, padicValNat.mul (by positivity) (by positivity),
        padicValNat.eq_zero_of_not_dvd (fun hd => by
          have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).mp
            (Nat.prime_three.dvd_of_dvd_pow hd); omega), zero_add, padicValNat.prime_pow]
    rw [hv2, hv3]; exact ⟨hk1, hj1, hkj⟩
  set S1 := S.filter (fun q => padicValNat 3 (q + 1) = 1)
  set R1 := S.filter (fun q => ¬ padicValNat 3 (q + 1) = 1)
  set S2 := R1.filter (fun q => padicValNat 3 (q + 1) = 2)
  set R2 := R1.filter (fun q => ¬ padicValNat 3 (q + 1) = 2)
  set S3 := R2.filter (fun q => padicValNat 3 (q + 1) = 3)
  set R3 := R2.filter (fun q => ¬ padicValNat 3 (q + 1) = 3)
  set S4 := R3.filter (fun q => padicValNat 3 (q + 1) = 4)
  set R4 := R3.filter (fun q => ¬ padicValNat 3 (q + 1) = 4)
  set S5 := R4.filter (fun q => padicValNat 3 (q + 1) = 5)
  set S6 := R4.filter (fun q => ¬ padicValNat 3 (q + 1) = 5)
  -- j = 1: peel k <= 9 ({5, 11, 23, 47, 191, 383}), tail k >= 10 (1536/1534)
  have hS1 : ∏ q ∈ S1, β q ≤ w5 * w11 * w23 * w47 * w191 * w383 * (1536 / 1534) := by
    set lo := S1.filter (fun q => padicValNat 2 (q + 1) ≤ 9)
    set hi := S1.filter (fun q => ¬ padicValNat 2 (q + 1) ≤ 9)
    have hsub : lo ⊆ {5, 11, 23, 47, 191, 383} := by
      intro q hq; have h1 := Finset.mem_filter.mp hq; have h2 := Finset.mem_filter.mp h1.1
      obtain ⟨hk1, _, hkj⟩ := hv_pair q h2.1; rw [h2.2, pow_one] at hkj
      set k := padicValNat 2 (q + 1); have hk9 : k ≤ 9 := h1.2
      have hqp := hSp q h2.1; have hq_val : q = 2 ^ k * 3 - 1 := by omega
      simp only [Finset.mem_insert, Finset.mem_singleton]; rw [hq_val] at hqp ⊢
      interval_cases k <;> first | (left; rfl) | (right; left; rfl) | (right; right; left; rfl) |
        (right; right; right; left; rfl) | (right; right; right; right; left; rfl) |
        (right; right; right; right; right; rfl) | (norm_num at hqp; done)
    let g1 : ℕ → ℚ := fun x =>
      if x = 5 then w5 else if x = 11 then w11 else if x = 23 then w23
      else if x = 47 then w47 else if x = 191 then w191 else w383
    have hlo : ∏ q ∈ lo, β q ≤ w5 * w11 * w23 * w47 * w191 * w383 := by
      have hle1 : ∏ q ∈ lo, β q ≤ ∏ q ∈ lo, g1 q := by
        refine Finset.prod_le_prod (fun q hq => (hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1) fun q hq => ?_
        have hqS := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
        have hqA := hsub hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hqA
        rcases hqA with rfl | rfl | rfl | rfl | rfl | rfl
        · simp only [g1, if_pos rfl]; exact h5 hqS
        · simp [g1]; exact h11 hqS
        · simp [g1]; exact h23 hqS
        · simp [g1]; exact h47 hqS
        · simp [g1]; exact h191 hqS
        · simp [g1]; exact h383 hqS
      have hle2 := prod_subset_one_le (f := g1) hsub
        (fun q hq => by
          have hqA := hsub hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hqA
          rcases hqA with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [g1]; linarith))
        (fun q hq => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [g1]; linarith))
      have h3 : ∏ q ∈ ({5, 11, 23, 47, 191, 383} : Finset ℕ), g1 q = w5 * w11 * w23 * w47 * w191 * w383 := by
        have hp : ∏ q ∈ ({5, 11, 23, 47, 191, 383} : Finset ℕ), g1 q =
            g1 5 * (g1 11 * (g1 23 * (g1 47 * (g1 191 * g1 383)))) := by simp
        rw [hp]; simp [g1]; ring
      linarith
    have hhi : ∏ q ∈ hi, β q ≤ 1536 / 1534 := by
      have h := leaf3_fixed_j_bound (k0 := 10) (j := 1) (by norm_num) (by norm_num) hi β
        (fun q hq => hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
        (fun q hq => by
          have h1 := Finset.mem_filter.mp hq; have h2 := Finset.mem_filter.mp h1.1
          obtain ⟨_, _, hkj⟩ := hv_pair q h2.1
          exact ⟨padicValNat 2 (q + 1), by omega, by rw [h2.2] at hkj; exact hkj⟩)
      exact h.trans (by norm_num)
    rw [← Finset.prod_filter_mul_prod_filter_not S1 (fun q => padicValNat 2 (q + 1) ≤ 9) β]
    have hnn : 0 ≤ w5 * w11 * w23 * w47 * w191 * w383 := by
      have a1 : 0 ≤ w5 := by linarith
      have a2 : 0 ≤ w11 := by linarith
      have a3 : 0 ≤ w23 := by linarith
      have a4 : 0 ≤ w47 := by linarith
      have a5 : 0 ≤ w191 := by linarith
      have a6 : 0 ≤ w383 := by linarith
      positivity
    exact mul_le_mul hlo hhi
      (Finset.prod_nonneg fun q hq => (hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1) hnn
  -- j = 2: peel k <= 8 ({17, 71, 1151}), tail k >= 9 (2304/2302)
  have hS2 : ∏ q ∈ S2, β q ≤ w17 * w71 * (1152 / 1150) * (2304 / 2302) := by
    set lo := S2.filter (fun q => padicValNat 2 (q + 1) ≤ 8)
    set hi := S2.filter (fun q => ¬ padicValNat 2 (q + 1) ≤ 8)
    have hsub : lo ⊆ {17, 71, 1151} := by
      intro q hq; have h1 := Finset.mem_filter.mp hq; have h2 := Finset.mem_filter.mp h1.1
      have h3 := Finset.mem_filter.mp h2.1
      obtain ⟨hk1, _, hkj⟩ := hv_pair q h3.1; rw [h2.2] at hkj
      set k := padicValNat 2 (q + 1); have hk8 : k ≤ 8 := h1.2
      have hqp := hSp q h3.1; have hq_val : q = 2 ^ k * 9 - 1 := by omega
      simp only [Finset.mem_insert, Finset.mem_singleton]; rw [hq_val] at hqp ⊢
      interval_cases k <;> first | (left; rfl) | (right; left; rfl) | (right; right; rfl) | (norm_num at hqp; done)
    let g2 : ℕ → ℚ := fun x => if x = 17 then w17 else if x = 71 then w71 else ((x : ℚ) + 1) / ((x : ℚ) - 1)
    have hlo : ∏ q ∈ lo, β q ≤ w17 * w71 * (1152 / 1150) := by
      have hle1 : ∏ q ∈ lo, β q ≤ ∏ q ∈ lo, g2 q := by
        refine Finset.prod_le_prod (fun q hq => (hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).1) fun q hq => ?_
        have hqS := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1
        have hqA := hsub hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hqA
        rcases hqA with rfl | rfl | rfl
        · simp [g2]; exact h17 hqS
        · simp [g2]; exact h71 hqS
        · simp only [g2, if_neg (by norm_num : (1151 : ℕ) ≠ 17), if_neg (by norm_num : (1151 : ℕ) ≠ 71)]
          exact (hβ 1151 hqS).2
      have hle2 := prod_subset_one_le (f := g2) hsub
        (fun q hq => by
          have hqA := hsub hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hqA
          rcases hqA with rfl | rfl | rfl <;> (simp [g2]; try linarith; try norm_num))
        (fun q hq => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl <;> (simp [g2]; try linarith; try norm_num))
      have h3 : ∏ q ∈ ({17, 71, 1151} : Finset ℕ), g2 q = w17 * w71 * (1152 / 1150) := by
        have hp : ∏ q ∈ ({17, 71, 1151} : Finset ℕ), g2 q = g2 17 * (g2 71 * g2 1151) := by simp
        rw [hp]; simp [g2]; norm_num; ring
      linarith
    have hhi : ∏ q ∈ hi, β q ≤ 2304 / 2302 := by
      have h := leaf3_fixed_j_bound (k0 := 9) (j := 2) (by norm_num) (by norm_num) hi β
        (fun q hq => hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1)
        (fun q hq => by
          have h1 := Finset.mem_filter.mp hq; have h2 := Finset.mem_filter.mp h1.1
          have h3 := Finset.mem_filter.mp h2.1
          obtain ⟨_, _, hkj⟩ := hv_pair q h3.1
          exact ⟨padicValNat 2 (q + 1), by omega, by rw [h2.2] at hkj; exact hkj⟩)
      exact h.trans (by norm_num)
    rw [← Finset.prod_filter_mul_prod_filter_not S2 (fun q => padicValNat 2 (q + 1) ≤ 8) β]
    have hnn : 0 ≤ w17 * w71 * (1152 / 1150) := by
      have a1 : 0 ≤ w17 := by linarith
      have a2 : 0 ≤ w71 := by linarith
      positivity
    exact mul_le_mul hlo hhi
      (Finset.prod_nonneg fun q hq => (hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).1) hnn
  -- j = 3: peel k <= 7 ({53, 107, 431, 863}), tail k >= 8 (3456/3454)
  have hS3 : ∏ q ∈ S3, β q ≤ w53 * w107 * w431 * (864 / 862) * (3456 / 3454) := by
    set lo := S3.filter (fun q => padicValNat 2 (q + 1) ≤ 7)
    set hi := S3.filter (fun q => ¬ padicValNat 2 (q + 1) ≤ 7)
    have hsub : lo ⊆ {53, 107, 431, 863} := by
      intro q hq; have h1 := Finset.mem_filter.mp hq; have h2 := Finset.mem_filter.mp h1.1
      have h3 := Finset.mem_filter.mp h2.1; have h4 := Finset.mem_filter.mp h3.1
      obtain ⟨hk1, _, hkj⟩ := hv_pair q h4.1; rw [h2.2] at hkj
      set k := padicValNat 2 (q + 1); have hk7 : k ≤ 7 := h1.2
      have hqp := hSp q h4.1; have hq_val : q = 2 ^ k * 27 - 1 := by omega
      simp only [Finset.mem_insert, Finset.mem_singleton]; rw [hq_val] at hqp ⊢
      interval_cases k <;> first | (left; rfl) | (right; left; rfl) | (right; right; left; rfl) |
        (right; right; right; rfl) | (norm_num at hqp; done)
    let g3 : ℕ → ℚ := fun x =>
      if x = 53 then w53 else if x = 107 then w107 else if x = 431 then w431 else ((x : ℚ) + 1) / ((x : ℚ) - 1)
    have hlo : ∏ q ∈ lo, β q ≤ w53 * w107 * w431 * (864 / 862) := by
      have hle1 : ∏ q ∈ lo, β q ≤ ∏ q ∈ lo, g3 q := by
        refine Finset.prod_le_prod (fun q hq => (hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).1).1) fun q hq => ?_
        have hqS := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).1
        have hqA := hsub hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hqA
        rcases hqA with rfl | rfl | rfl | rfl
        · simp [g3]; exact h53 hqS
        · simp [g3]; exact h107 hqS
        · simp [g3]; exact h431 hqS
        · simp only [g3, if_neg (by norm_num : (863 : ℕ) ≠ 53), if_neg (by norm_num : (863 : ℕ) ≠ 107), if_neg (by norm_num : (863 : ℕ) ≠ 431)]
          exact (hβ 863 hqS).2
      have hle2 := prod_subset_one_le (f := g3) hsub
        (fun q hq => by
          have hqA := hsub hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hqA
          rcases hqA with rfl | rfl | rfl | rfl <;> (simp [g3]; try linarith; try norm_num))
        (fun q hq => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl <;> (simp [g3]; try linarith; try norm_num))
      have h3 : ∏ q ∈ ({53, 107, 431, 863} : Finset ℕ), g3 q = w53 * w107 * w431 * (864 / 862) := by
        have hp : ∏ q ∈ ({53, 107, 431, 863} : Finset ℕ), g3 q = g3 53 * (g3 107 * (g3 431 * g3 863)) := by simp
        rw [hp]; simp [g3]; norm_num; ring
      linarith
    have hhi : ∏ q ∈ hi, β q ≤ 3456 / 3454 := by
      have h := leaf3_fixed_j_bound (k0 := 8) (j := 3) (by norm_num) (by norm_num) hi β
        (fun q hq => hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).1)
        (fun q hq => by
          have h1 := Finset.mem_filter.mp hq; have h2 := Finset.mem_filter.mp h1.1
          have h3 := Finset.mem_filter.mp h2.1; have h4 := Finset.mem_filter.mp h3.1
          obtain ⟨_, _, hkj⟩ := hv_pair q h4.1
          exact ⟨padicValNat 2 (q + 1), by omega, by rw [h2.2] at hkj; exact hkj⟩)
      exact h.trans (by norm_num)
    rw [← Finset.prod_filter_mul_prod_filter_not S3 (fun q => padicValNat 2 (q + 1) ≤ 7) β]
    have hnn : 0 ≤ w53 * w107 * w431 * (864 / 862) := by
      have a1 : 0 ≤ w53 := by linarith
      have a2 : 0 ≤ w107 := by linarith
      have a3 : 0 ≤ w431 := by linarith
      positivity
    exact mul_le_mul hlo hhi
      (Finset.prod_nonneg fun q hq => (hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).1).1) hnn
  -- j = 4: peel k <= 6 ({647, 2591}), tail k >= 7 (5184/5182)
  have hS4 : ∏ q ∈ S4, β q ≤ w647 * (2592 / 2590) * (5184 / 5182) := by
    set lo := S4.filter (fun q => padicValNat 2 (q + 1) ≤ 6)
    set hi := S4.filter (fun q => ¬ padicValNat 2 (q + 1) ≤ 6)
    have hsub : lo ⊆ {647, 2591} := by
      intro q hq; have h1 := Finset.mem_filter.mp hq; have h2 := Finset.mem_filter.mp h1.1
      have h3 := Finset.mem_filter.mp h2.1; have h4 := Finset.mem_filter.mp h3.1; have h5 := Finset.mem_filter.mp h4.1
      obtain ⟨hk1, _, hkj⟩ := hv_pair q h5.1; rw [h2.2] at hkj
      set k := padicValNat 2 (q + 1); have hk6 : k ≤ 6 := h1.2
      have hqp := hSp q h5.1; have hq_val : q = 2 ^ k * 81 - 1 := by omega
      simp only [Finset.mem_insert, Finset.mem_singleton]; rw [hq_val] at hqp ⊢
      interval_cases k <;> first | (left; rfl) | (right; rfl) | (norm_num at hqp; done)
    let g4 : ℕ → ℚ := fun x => if x = 647 then w647 else ((x : ℚ) + 1) / ((x : ℚ) - 1)
    have hlo : ∏ q ∈ lo, β q ≤ w647 * (2592 / 2590) := by
      have hle1 : ∏ q ∈ lo, β q ≤ ∏ q ∈ lo, g4 q := by
        refine Finset.prod_le_prod (fun q hq => (hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).1).1).1) fun q hq => ?_
        have hqS := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).1).1
        have hqA := hsub hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hqA
        rcases hqA with rfl | rfl
        · simp [g4]; exact h647 hqS
        · simp only [g4, if_neg (by norm_num : (2591 : ℕ) ≠ 647)]; exact (hβ 2591 hqS).2
      have hle2 := prod_subset_one_le (f := g4) hsub
        (fun q hq => by
          have hqA := hsub hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hqA
          rcases hqA with rfl | rfl <;> (simp [g4]; try linarith; try norm_num))
        (fun q hq => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl <;> (simp [g4]; try linarith; try norm_num))
      have h3 : ∏ q ∈ ({647, 2591} : Finset ℕ), g4 q = w647 * (2592 / 2590) := by
        rw [Finset.prod_pair (by norm_num)]; simp [g4]; norm_num
      linarith
    have hhi : ∏ q ∈ hi, β q ≤ 5184 / 5182 := by
      have h := leaf3_fixed_j_bound (k0 := 7) (j := 4) (by norm_num) (by norm_num) hi β
        (fun q hq => hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).1).1)
        (fun q hq => by
          have h1 := Finset.mem_filter.mp hq; have h2 := Finset.mem_filter.mp h1.1
          have h3 := Finset.mem_filter.mp h2.1; have h4 := Finset.mem_filter.mp h3.1; have h5 := Finset.mem_filter.mp h4.1
          obtain ⟨_, _, hkj⟩ := hv_pair q h5.1
          exact ⟨padicValNat 2 (q + 1), by omega, by rw [h2.2] at hkj; exact hkj⟩)
      exact h.trans (by norm_num)
    rw [← Finset.prod_filter_mul_prod_filter_not S4 (fun q => padicValNat 2 (q + 1) ≤ 6) β]
    exact mul_le_mul hlo hhi
      (Finset.prod_nonneg fun q hq => (hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).1).1).1)
      (by
        have a1 : 0 ≤ w647 := by linarith
        positivity)
  -- j = 5: peel k <= 5 ({971}), tail k >= 6 (7776/7774)
  have hS5 : ∏ q ∈ S5, β q ≤ (972 / 970) * (7776 / 7774) := by
    set lo := S5.filter (fun q => padicValNat 2 (q + 1) ≤ 5)
    set hi := S5.filter (fun q => ¬ padicValNat 2 (q + 1) ≤ 5)
    have hsub : lo ⊆ {971} := by
      intro q hq; have h1 := Finset.mem_filter.mp hq; have h2 := Finset.mem_filter.mp h1.1
      have h3 := Finset.mem_filter.mp h2.1; have h4 := Finset.mem_filter.mp h3.1
      have h5 := Finset.mem_filter.mp h4.1; have h6 := Finset.mem_filter.mp h5.1
      obtain ⟨hk1, _, hkj⟩ := hv_pair q h6.1; rw [h2.2] at hkj
      set k := padicValNat 2 (q + 1); have hk5 : k ≤ 5 := h1.2
      have hqp := hSp q h6.1; have hq_val : q = 2 ^ k * 243 - 1 := by omega
      simp only [Finset.mem_singleton]; rw [hq_val] at hqp ⊢
      interval_cases k <;> first | rfl | (norm_num at hqp; done)
    have hlo : ∏ q ∈ lo, β q ≤ 972 / 970 := by
      have hle1 : ∏ q ∈ lo, β q ≤ ∏ q ∈ lo, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
        Finset.prod_le_prod
          (fun q hq => (hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).1).1).1).1)
          (fun q hq => (hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).1).1).1).2)
      have hle2 := prod_subset_one_le (f := fun (q : ℕ) => ((q : ℚ) + 1) / ((q : ℚ) - 1)) hsub
        (fun q hq => by have hqA := Finset.mem_singleton.mp (hsub hq); subst hqA; norm_num)
        (fun q hq => by have hqA := Finset.mem_singleton.mp hq; subst hqA; norm_num)
      rw [Finset.prod_singleton] at hle2; exact hle1.trans (hle2.trans (by norm_num))
    have hhi : ∏ q ∈ hi, β q ≤ 7776 / 7774 := by
      have h := leaf3_fixed_j_bound (k0 := 6) (j := 5) (by norm_num) (by norm_num) hi β
        (fun q hq => hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).1).1).1)
        (fun q hq => by
          have h1 := Finset.mem_filter.mp hq; have h2 := Finset.mem_filter.mp h1.1
          have h3 := Finset.mem_filter.mp h2.1; have h4 := Finset.mem_filter.mp h3.1
          have h5 := Finset.mem_filter.mp h4.1; have h6 := Finset.mem_filter.mp h5.1
          obtain ⟨_, _, hkj⟩ := hv_pair q h6.1
          exact ⟨padicValNat 2 (q + 1), by omega, by rw [h2.2] at hkj; exact hkj⟩)
      exact h.trans (by norm_num)
    rw [← Finset.prod_filter_mul_prod_filter_not S5 (fun q => padicValNat 2 (q + 1) ≤ 5) β]
    exact mul_le_mul hlo hhi
      (Finset.prod_nonneg fun q hq => (hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).1).1).1).1)
      (by norm_num)
  -- j >= 6: box bound 729 / 726
  have hS6 : ∏ q ∈ S6, β q ≤ 729 / 726 := by
    have h := leaf3_box_bound (j0 := 6) (by norm_num) S6 β
      (fun q hq => hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).1).1)
      (fun q hq => by
        have h1 := Finset.mem_filter.mp hq; have h2 := Finset.mem_filter.mp h1.1
        have h3 := Finset.mem_filter.mp h2.1; have h4 := Finset.mem_filter.mp h3.1; have h5 := Finset.mem_filter.mp h4.1
        obtain ⟨hk1, hj1, hkj⟩ := hv_pair q h5.1
        exact ⟨padicValNat 2 (q + 1), padicValNat 3 (q + 1), hk1, by omega, hkj⟩)
    exact h.trans (by norm_num)
  -- Combine all 6 strata.
  have hR4 : ∏ q ∈ R4, β q ≤ ((972 / 970) * (7776 / 7774)) * (729 / 726) := by
    rw [← Finset.prod_filter_mul_prod_filter_not R4 (fun q => padicValNat 3 (q + 1) = 5) β]
    exact mul_le_mul hS5 hS6
      (Finset.prod_nonneg fun q hq => (hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).1).1).1)
      (by norm_num)
  have hR3 : ∏ q ∈ R3, β q ≤ (w647 * (2592 / 2590) * (5184 / 5182)) *
      (((972 / 970) * (7776 / 7774)) * (729 / 726)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not R3 (fun q => padicValNat 3 (q + 1) = 4) β]
    exact mul_le_mul hS4 hR4
      (Finset.prod_nonneg fun q hq => (hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).1).1)
      (by
        have a1 : 0 ≤ w647 := by linarith
        positivity)
  have hR2 : ∏ q ∈ R2, β q ≤ (w53 * w107 * w431 * (864 / 862) * (3456 / 3454)) *
      ((w647 * (2592 / 2590) * (5184 / 5182)) * (((972 / 970) * (7776 / 7774)) * (729 / 726))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not R2 (fun q => padicValNat 3 (q + 1) = 3) β]
    have hnn : 0 ≤ w53 * w107 * w431 * (864 / 862) * (3456 / 3454) := by
      have a1 : 0 ≤ w53 := by linarith
      have a2 : 0 ≤ w107 := by linarith
      have a3 : 0 ≤ w431 := by linarith
      positivity
    exact mul_le_mul hS3 hR3
      (Finset.prod_nonneg fun q hq => (hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1).1) hnn
  have hR1 : ∏ q ∈ R1, β q ≤ (w17 * w71 * (1152 / 1150) * (2304 / 2302)) *
      ((w53 * w107 * w431 * (864 / 862) * (3456 / 3454)) *
        ((w647 * (2592 / 2590) * (5184 / 5182)) * (((972 / 970) * (7776 / 7774)) * (729 / 726)))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not R1 (fun q => padicValNat 3 (q + 1) = 2) β]
    have hnn : 0 ≤ w17 * w71 * (1152 / 1150) * (2304 / 2302) := by
      have a1 : 0 ≤ w17 := by linarith
      have a2 : 0 ≤ w71 := by linarith
      positivity
    exact mul_le_mul hS2 hR2
      (Finset.prod_nonneg fun q hq => (hβ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1).1) hnn
  have hS : ∏ q ∈ S, β q ≤ (w5 * w11 * w23 * w47 * w191 * w383 * (1536 / 1534)) *
      ((w17 * w71 * (1152 / 1150) * (2304 / 2302)) *
        ((w53 * w107 * w431 * (864 / 862) * (3456 / 3454)) *
          ((w647 * (2592 / 2590) * (5184 / 5182)) * (((972 / 970) * (7776 / 7774)) * (729 / 726))))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not S (fun q => padicValNat 3 (q + 1) = 1) β]
    have hnn : 0 ≤ w5 * w11 * w23 * w47 * w191 * w383 * (1536 / 1534) := by
      have a1 : 0 ≤ w5 := by linarith
      have a2 : 0 ≤ w11 := by linarith
      have a3 : 0 ≤ w23 := by linarith
      have a4 : 0 ≤ w47 := by linarith
      have a5 : 0 ≤ w191 := by linarith
      have a6 : 0 ≤ w383 := by linarith
      positivity
    exact mul_le_mul hS1 hR1
      (Finset.prod_nonneg fun q hq => (hβ q (Finset.mem_filter.mp hq).1).1) hnn
  linarith

-- Section 4. Unified z = 3 tree-kill engine for any closed stripped subset F <= P.

set_option maxHeartbeats 1200000 in
open Classical in
theorem z3_tree_kill {m e : ℕ} {P F : Finset ℕ} {base_q : ℚ}
    (hm20 : 20 ≤ m) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hFP : F ⊆ P) (h3P : 3 ∉ P)
    (hFcl : ∀ q ∈ P \ F, ∀ c ∈ F, ¬ c ∣ q + 1)
    (h7F : 7 ∈ F)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hbase : (((1 + 3 ^ e) * ∏ p ∈ F, (p + 1) : ℕ) : ℚ) / ((3 ^ e * ∏ p ∈ F, p : ℕ) : ℚ) ≤ base_q)
    (hbase0 : 0 ≤ base_q)
    (ex5 ex11 ex17 ex23 ex31 ex47 ex53 ex71 : Prop)
    (h5 : ex5 → 5 ∉ P \ F) (h11 : ex11 → 11 ∉ P \ F) (h17 : ex17 → 17 ∉ P \ F)
    (h23 : ex23 → 23 ∉ P \ F) (h31 : ex31 → 31 ∉ P \ F) (h47 : ex47 → 47 ∉ P \ F)
    (h53 : ex53 → 53 ∉ P \ F) (h71 : ex71 → 71 ∉ P \ F)
    (w5 w11 w17 w23 w31 w47 w53 w71 : ℚ)
    (hw5 : w5 = if ex5 then 1 else (6 / 5) * ((20 / 19) * ((38 / 37) * ((74 / 73) * (1460 / 1458)))))
    (hw11 : w11 = if ex11 then 1 else (12 / 11) * ((44 / 43) * (258 / 256)))
    (hw17 : w17 = if ex17 then 1 else (18 / 17) * (102 / 100))
    (hw23 : w23 = if ex23 then 1 else (24 / 23) * ((138 / 137) * (548 / 546)))
    (hw31 : w31 = if ex31 then 1 else (32 / 31) * ((62 / 61) * (488 / 486)))
    (hw47 : w47 = if ex47 then 1 else (48 / 47) * ((282 / 281) * (1124 / 1122)))
    (hw53 : w53 = if ex53 then 1 else (54 / 53) * ((212 / 211) * (422 / 420)))
    (hw71 : w71 = if ex71 then 1 else (72 / 71) * (284 / 282))
    (hnum : (1 + 1 / (2 : ℚ) ^ 20) * base_q *
      (((w31 * ((128 / 127) * (762 / 760))) * (2048 / 2047)) *
        ((w5 * w11 * w23 * w47 * ((192 / 191) * (4584 / 4582)) * ((384 / 383) * (1532 / 1530)) * (1536 / 1534)) *
         (w17 * w71 * (1152 / 1150) * (2304 / 2302)) *
         (w53 * ((108 / 107) * (642 / 640)) * ((432 / 431) * (1724 / 1722)) * (864 / 862) * (3456 / 3454)) *
         (((648 / 647) * (3882 / 3880)) * (2592 / 2590) * (5184 / 5182)) *
         ((972 / 970) * (7776 / 7774)) *
         (729 / 726))) < 2) : False := by
  classical
  have hFp : ∀ p ∈ F, p.Prime := fun p hp => (hP p (hFP hp)).1
  have hP' : ∀ p ∈ P \ F, p.Prime ∧ p ≠ 2 := fun p hp => hP p (Finset.mem_sdiff.mp hp).1
  have hE' := strip_subset3 hFP E
  have hK0 : 0 < 3 ^ e * ∏ p ∈ F, p :=
    Nat.mul_pos (by positivity) (Finset.prod_pos fun p hp => (hFp p hp).pos)
  let b73 : ℚ := (74 / 73) * (1460 / 1458)
  let b37 : ℚ := (38 / 37) * b73
  let b19 : ℚ := (20 / 19) * b37
  let b5 : ℚ := (6 / 5) * b19
  let b43 : ℚ := (44 / 43) * (258 / 256)
  let b11 : ℚ := (12 / 11) * b43
  let b67 : ℚ := (68 / 67) * (402 / 400)
  let b17 : ℚ := (18 / 17) * (102 / 100)
  let b137 : ℚ := (138 / 137) * (548 / 546)
  let b23 : ℚ := (24 / 23) * b137
  let b61 : ℚ := (62 / 61) * (488 / 486)
  let b31 : ℚ := (32 / 31) * b61
  let b281 : ℚ := (282 / 281) * (1124 / 1122)
  let b47 : ℚ := (48 / 47) * b281
  let b211 : ℚ := (212 / 211) * (422 / 420)
  let b53 : ℚ := (54 / 53) * b211
  let b71 : ℚ := (72 / 71) * (284 / 282)
  let b107 : ℚ := (108 / 107) * (642 / 640)
  let b127 : ℚ := (128 / 127) * (762 / 760)
  let b191 : ℚ := (192 / 191) * (4584 / 4582)
  let b383 : ℚ := (384 / 383) * (1532 / 1530)
  let b431 : ℚ := (432 / 431) * (1724 / 1722)
  let b647 : ℚ := (648 / 647) * (3882 / 3880)
  let β : ℕ → ℚ := fun x =>
    if x = 5 then b5 else if x = 19 then b19 else if x = 37 then b37 else if x = 73 then b73
    else if x = 11 then b11 else if x = 43 then b43 else if x = 17 then b17 else if x = 67 then b67
    else if x = 23 then b23 else if x = 137 then b137 else if x = 31 then b31 else if x = 61 then b61
    else if x = 47 then b47 else if x = 281 then b281 else if x = 53 then b53 else if x = 211 then b211
    else if x = 71 then b71 else if x = 107 then b107 else if x = 127 then b127 else if x = 191 then b191
    else if x = 383 then b383 else if x = 431 then b431 else if x = 647 then b647
    else ((x : ℚ) + 1) / ((x : ℚ) - 1)
  have hBd : ∀ p ∈ P \ F, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e1 : p = 5; · subst e1; simp only [β]; norm_num [b5, b19, b37, b73]
    by_cases e2 : p = 19; · subst e2; simp only [β]; norm_num [b19, b37, b73]
    by_cases e3 : p = 37; · subst e3; simp only [β]; norm_num [b37, b73]
    by_cases e4 : p = 73; · subst e4; simp only [β]; norm_num [b73]
    by_cases e5 : p = 11; · subst e5; simp only [β]; norm_num [b11, b43]
    by_cases e6 : p = 43; · subst e6; simp only [β]; norm_num [b43]
    by_cases e7 : p = 17; · subst e7; simp only [β]; norm_num [b17]
    by_cases e8 : p = 67; · subst e8; simp only [β]; norm_num [b67]
    by_cases e9 : p = 23; · subst e9; simp only [β]; norm_num [b23, b137]
    by_cases e10 : p = 137; · subst e10; simp only [β]; norm_num [b137]
    by_cases e11 : p = 31; · subst e11; simp only [β]; norm_num [b31, b61]
    by_cases e12 : p = 61; · subst e12; simp only [β]; norm_num [b61]
    by_cases e13 : p = 47; · subst e13; simp only [β]; norm_num [b47, b281]
    by_cases e14 : p = 281; · subst e14; simp only [β]; norm_num [b281]
    by_cases e15 : p = 53; · subst e15; simp only [β]; norm_num [b53, b211]
    by_cases e16 : p = 211; · subst e16; simp only [β]; norm_num [b211]
    by_cases e17 : p = 71; · subst e17; simp only [β]; norm_num [b71]
    by_cases e18 : p = 107; · subst e18; simp only [β]; norm_num [b107]
    by_cases e19 : p = 127; · subst e19; simp only [β]; norm_num [b127]
    by_cases e20 : p = 191; · subst e20; simp only [β]; norm_num [b191]
    by_cases e21 : p = 383; · subst e21; simp only [β]; norm_num [b383]
    by_cases e22 : p = 431; · subst e22; simp only [β]; norm_num [b431]
    by_cases e23 : p = 647; · subst e23; simp only [β]; norm_num [b647]
    simp only [β, if_neg e1, if_neg e2, if_neg e3, if_neg e4, if_neg e5, if_neg e6, if_neg e7,
      if_neg e8, if_neg e9, if_neg e10, if_neg e11, if_neg e12, if_neg e13, if_neg e14, if_neg e15,
      if_neg e16, if_neg e17, if_neg e18, if_neg e19, if_neg e20, if_neg e21, if_neg e22, if_neg e23]
    exact ⟨one_add_le_B (hP' p hp).1.two_le, le_refl _⟩
  have h4β : ∀ p ∈ P \ F, ∀ c ∈ P \ F, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ insert 3 F → c' ∣ p + 1 → c ≤ c') →
      β c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * β p ≤ β c := by
    intro p hp c hc hd hmin hne
    have hpp := (hP' p hp).1; have hwp := (hBd p hp).2
    have hnodiv : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ≠ 3 → c' < c → ¬ c' ∣ p + 1 := by
      intro c' hc' h2' h3' hlt hcd
      by_cases hcf : c' ∈ F
      · exact hFcl p hp c' hcf hcd
      · have := hmin c' hc' h2' (by simp [h3', hcf]) hcd; omega
    have hcases : c = 5 ∨ c = 19 ∨ c = 37 ∨ c = 73 ∨ c = 11 ∨ c = 43 ∨ c = 17 ∨ c = 67 ∨
        c = 23 ∨ c = 137 ∨ c = 31 ∨ c = 61 ∨ c = 47 ∨ c = 281 ∨ c = 53 ∨ c = 211 ∨
        c = 71 ∨ c = 107 ∨ c = 127 ∨ c = 191 ∨ c = 383 ∨ c = 431 ∨ c = 647 := by
      by_contra hcon; push Not at hcon
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23⟩ := hcon
      exact hne (by simp only [β, if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_neg c5, if_neg c6,
        if_neg c7, if_neg c8, if_neg c9, if_neg c10, if_neg c11, if_neg c12, if_neg c13, if_neg c14,
        if_neg c15, if_neg c16, if_neg c17, if_neg c18, if_neg c19, if_neg c20, if_neg c21, if_neg c22, if_neg c23])
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show β 5 = b5 by simp [β]]
      rcases nx5_z3 hpp hd with rfl | hfar
      · rw [show β 19 = b19 by simp [β]]; norm_num [b5, b19, b37, b73]
      · exact far_step (c := 5) (N := 29) (by norm_num) hfar hwp (by norm_num [b5, b19, b37, b73])
    · rw [show β 19 = b19 by simp [β]]
      rcases nx19_z3 hpp hd with rfl | hfar
      · rw [show β 37 = b37 by simp [β]]; norm_num [b19, b37, b73]
      · exact far_step (c := 19) (N := 113) (by norm_num) hfar hwp (by norm_num [b19, b37, b73])
    · rw [show β 37 = b37 by simp [β]]
      rcases nx37_z3 hpp hd with rfl | hfar
      · rw [show β 73 = b73 by simp [β]]; norm_num [b37, b73]
      · exact far_step (c := 37) (N := 443) (by norm_num) hfar hwp (by norm_num [b37, b73])
    · rw [show β 73 = b73 by simp [β]]
      exact far_step (c := 73) (N := 1459) (by norm_num)
        (nx73_z3 hpp hd (hnodiv 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num))) hwp (by norm_num [b73])
    · rw [show β 11 = b11 by simp [β]]
      rcases nx11_z3 hpp hd (hnodiv 5 Nat.prime_five (by norm_num) (by norm_num) (by norm_num)) with rfl | hfar
      · rw [show β 43 = b43 by simp [β]]; norm_num [b11, b43]
      · exact far_step (c := 11) (N := 131) (by norm_num) hfar hwp (by norm_num [b11, b43])
    · rw [show β 43 = b43 by simp [β]]
      exact far_step (c := 43) (N := 257) (by norm_num) (nx43_z3 hpp hd) hwp (by norm_num [b43])
    · rw [show β 17 = b17 by simp [β]]
      rcases nx17_z3 hpp hd with rfl | hfar
      · rw [show β 67 = b67 by simp [β]]; norm_num [b17, b67]
      · exact far_step (c := 17) (N := 101) (by norm_num) hfar hwp (by norm_num [b17])
    · rw [show β 67 = b67 by simp [β]]
      exact far_step (c := 67) (N := 401) (by norm_num) (nx67_z3 hpp hd) hwp (by norm_num [b67])
    · rw [show β 23 = b23 by simp [β]]
      rcases nx23_z3 hpp hd (hnodiv 5 Nat.prime_five (by norm_num) (by norm_num) (by norm_num)) with rfl | hfar
      · rw [show β 137 = b137 by simp [β]]; norm_num [b23, b137]
      · exact far_step (c := 23) (N := 367) (by norm_num) hfar hwp (by norm_num [b23, b137])
    · rw [show β 137 = b137 by simp [β]]
      exact far_step (c := 137) (N := 547) (by norm_num) (nx137_z3 hpp hd) hwp (by norm_num [b137])
    · rw [show β 31 = b31 by simp [β]]
      rcases nx31_z3 hpp hd (hnodiv 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)) with rfl | hfar
      · rw [show β 61 = b61 by simp [β]]; norm_num [b31, b61]
      · exact far_step (c := 31) (N := 557) (by norm_num) hfar hwp (by norm_num [b31, b61])
    · rw [show β 61 = b61 by simp [β]]
      exact far_step (c := 61) (N := 487) (by norm_num) (nx61_z3 hpp hd) hwp (by norm_num [b61])
    · rw [show β 47 = b47 by simp [β]]
      rcases nx47_z3 hpp hd with rfl | hfar
      · rw [show β 281 = b281 by simp [β]]; norm_num [b47, b281]
      · exact far_step (c := 47) (N := 563) (by norm_num) hfar hwp (by norm_num [b47, b281])
    · rw [show β 281 = b281 by simp [β]]
      exact far_step (c := 281) (N := 1123) (by norm_num) (nx281_z3 hpp hd) hwp (by norm_num [b281])
    · rw [show β 53 = b53 by simp [β]]
      rcases nx53_z3 hpp hd with rfl | hfar
      · rw [show β 211 = b211 by simp [β]]; norm_num [b53, b211]
      · exact far_step (c := 53) (N := 317) (by norm_num) hfar hwp (by norm_num [b53, b211])
    · rw [show β 211 = b211 by simp [β]]
      exact far_step (c := 211) (N := 421) (by norm_num) (nx211_z3 hpp hd) hwp (by norm_num [b211])
    · rw [show β 71 = b71 by simp [β]]
      exact far_step (c := 71) (N := 283) (by norm_num) (nx71_z3 hpp hd) hwp (by norm_num [b71])
    · rw [show β 107 = b107 by simp [β]]
      exact far_step (c := 107) (N := 641) (by norm_num) (nx107_z3 hpp hd) hwp (by norm_num [b107])
    · rw [show β 127 = b127 by simp [β]]
      exact far_step (c := 127) (N := 761) (by norm_num) (nx127_z3 hpp hd) hwp (by norm_num [b127])
    · rw [show β 191 = b191 by simp [β]]
      exact far_step (c := 191) (N := 4583) (by norm_num)
        (nx191_z3 hpp hd (hnodiv 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num))) hwp (by norm_num [b191])
    · rw [show β 383 = b383 by simp [β]]
      exact far_step (c := 383) (N := 1531) (by norm_num) (nx383_z3 hpp hd) hwp (by norm_num [b383])
    · rw [show β 431 = b431 by simp [β]]
      exact far_step (c := 431) (N := 1723) (by norm_num) (nx431_z3 hpp hd) hwp (by norm_num [b431])
    · rw [show β 647 = b647 by simp [β]]
      exact far_step (c := 647) (N := 3881) (by norm_num) (nx647_z3 hpp hd) hwp (by norm_num [b647])
  obtain ⟨L, hLP', hLleaf, hmain⟩ := master_gen hP' (hK_strip3 hFp) hK0 hE' β hBd h4β
  have hleaf3 : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c = 3 := by
    intro q hq c hc h2 hd
    rcases Finset.mem_insert.mp (hLleaf q hq c hc h2 hd) with rfl | hcf
    · rfl
    · exact absurd hd (hFcl q (hLP' hq) c hcf)
  have hpos : ∀ x ∈ L, 0 < β x := fun x hx => lt_of_lt_of_le (by positivity) (hBd x (hLP' hx)).1
  have hw5_1 : 1 ≤ w5 := by rw [hw5]; split_ifs <;> norm_num
  have hw11_1 : 1 ≤ w11 := by rw [hw11]; split_ifs <;> norm_num
  have hw17_1 : 1 ≤ w17 := by rw [hw17]; split_ifs <;> norm_num
  have hw23_1 : 1 ≤ w23 := by rw [hw23]; split_ifs <;> norm_num
  have hw31_bd : 1 ≤ w31 ∧ w31 ≤ 32 / 30 := by rw [hw31]; split_ifs <;> norm_num
  have hw47_1 : 1 ≤ w47 := by rw [hw47]; split_ifs <;> norm_num
  have hw53_1 : 1 ≤ w53 := by rw [hw53]; split_ifs <;> norm_num
  have hw71_1 : 1 ≤ w71 := by rw [hw71]; split_ifs <;> norm_num
  let β' : ℕ → ℚ := fun x => if x = 3 ∨ x = 7 then 1 else if x = 31 then w31 else β x
  have hM : ∏ x ∈ L.filter (fun x => ¬ 3 ∣ x + 1), β x ≤ (w31 * b127) * (2048 / 2047) := by
    have hEq : ∏ x ∈ L.filter (fun x => ¬ 3 ∣ x + 1), β x =
        ∏ x ∈ L.filter (fun x => ¬ 3 ∣ x + 1), β' x := by
      refine Finset.prod_congr rfl fun x hx => ?_
      have hxPF := hLP' (Finset.mem_filter.mp hx).1
      have hne37 : ¬ (x = 3 ∨ x = 7) := by
        rintro (rfl | rfl)
        · exact h3P (Finset.mem_sdiff.mp hxPF).1
        · exact (Finset.mem_sdiff.mp hxPF).2 h7F
      by_cases hx31 : x = 31
      · subst hx31; have hn31 : ¬ ex31 := fun h => h31 h hxPF
        simp [β', β, hw31, hn31, b31, b61]
      · simp [β', hne37, hx31]
    rw [hEq]
    have h := mersenne_bound β' (L.filter (fun x => ¬ 3 ∣ x + 1))
      (fun x hx => (hP' x (hLP' (Finset.mem_filter.mp hx).1)).1)
      (fun x hx => by
        obtain ⟨hxL, hn3⟩ := Finset.mem_filter.mp hx
        exact two_pow_of_no_odd_prime (fun c hc h2 hd => hn3 (hleaf3 x hxL c hc h2 hd ▸ hd)))
      (fun x hx => by
        have hxL := (Finset.mem_filter.mp hx).1; have hxPF := hLP' hxL
        have hne37 : ¬ (x = 3 ∨ x = 7) := by
          rintro (rfl | rfl)
          · exact h3P (Finset.mem_sdiff.mp hxPF).1
          · exact (Finset.mem_sdiff.mp hxPF).2 h7F
        by_cases hx31 : x = 31
        · subst hx31; rw [show β' 31 = w31 by simp [β']]; exact ⟨by linarith, by linarith⟩
        · simp only [β', if_neg hne37, if_neg hx31]; exact ⟨hpos x hxL, (hBd x hxPF).2⟩)
      (by rw [show β' 3 = 1 by simp [β'], show β' 7 = 1 by simp [β'],
            show β' 31 = w31 by simp [β'], show β' 127 = b127 by simp [β', β]]
          exact ⟨le_refl _, le_refl _, hw31_bd.1, by norm_num [b127]⟩)
    rw [show β' 3 = 1 by simp [β'], show β' 7 = 1 by simp [β'],
      show β' 31 = w31 by simp [β'], show β' 127 = b127 by simp [β', β]] at h
    linarith
  set S := L.filter (fun x => 3 ∣ x + 1)
  have hSform : ∀ q ∈ S, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 3 ^ j := by
    intro q hq; obtain ⟨hqL, hq3⟩ := Finset.mem_filter.mp hq
    obtain ⟨k, j, hkj⟩ := two_pow_mul_pow_of_odd_primes_eq (M := q + 1) (z := 3) (by omega)
      (hleaf3 q hqL)
    have hk1 : 1 ≤ k := by
      by_contra h0; have hk0 : k = 0 := by omega
      have hodd : Odd q := (hP' q (hLP' hqL)).1.odd_of_ne_two (hP' q (hLP' hqL)).2
      have h3o : Odd (3 ^ j) := Odd.pow (by decide)
      rw [hk0, pow_zero, one_mul] at hkj; rw [← hkj] at h3o
      rcases hodd with ⟨u, hu⟩; rcases h3o with ⟨v, hv⟩; omega
    have hj1 : 1 ≤ j := by
      by_contra h0; have hj0 : j = 0 := by omega
      rw [hj0, pow_zero, mul_one] at hkj
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three Nat.prime_two).mp
        (Nat.prime_three.dvd_of_dvd_pow (hkj ▸ hq3)); omega
    exact ⟨k, j, hk1, hj1, hkj⟩
  have hZ := leaf3_tight_bound S β w5 w11 w23 w47 b191 b383 w17 w71 w53 b107 b431 b647
    (fun q hq => (hP' q (hLP' (Finset.mem_filter.mp hq).1)).1)
    (fun q hq => ⟨(hpos q (Finset.mem_filter.mp hq).1).le, (hBd q (hLP' (Finset.mem_filter.mp hq).1)).2⟩)
    hSform
    (fun hq => by have hn : ¬ ex5 := fun h => h5 h (hLP' (Finset.mem_filter.mp hq).1); simp [β, hw5, hn, b5, b19, b37, b73])
    (fun hq => by have hn : ¬ ex11 := fun h => h11 h (hLP' (Finset.mem_filter.mp hq).1); simp [β, hw11, hn, b11, b43])
    (fun hq => by have hn : ¬ ex23 := fun h => h23 h (hLP' (Finset.mem_filter.mp hq).1); simp [β, hw23, hn, b23, b137])
    (fun hq => by have hn : ¬ ex47 := fun h => h47 h (hLP' (Finset.mem_filter.mp hq).1); simp [β, hw47, hn, b47, b281])
    (fun _ => by simp [β]) (fun _ => by simp [β])
    (fun hq => by have hn : ¬ ex17 := fun h => h17 h (hLP' (Finset.mem_filter.mp hq).1); simp [β, hw17, hn, b17])
    (fun hq => by have hn : ¬ ex71 := fun h => h71 h (hLP' (Finset.mem_filter.mp hq).1); simp [β, hw71, hn, b71])
    (fun hq => by have hn : ¬ ex53 := fun h => h53 h (hLP' (Finset.mem_filter.mp hq).1); simp [β, hw53, hn, b53, b211])
    (fun _ => by simp [β]) (fun _ => by simp [β]) (fun _ => by simp [β])
    ⟨hw5_1, hw11_1, hw23_1, hw47_1, by norm_num [b191], by norm_num [b383],
     hw17_1, hw71_1, hw53_1, by norm_num [b107], by norm_num [b431], by norm_num [b647]⟩
  have hM_nn : 0 ≤ (w31 * b127) * (2048 / 2047) := by
    have a1 : 0 ≤ w31 := by linarith
    have a2 : 0 ≤ b127 := by norm_num [b127]
    positivity
  have hX : ∏ x ∈ L, β x ≤ ((w31 * b127) * (2048 / 2047)) *
      ((w5 * w11 * w23 * w47 * b191 * b383 * (1536 / 1534)) *
       (w17 * w71 * (1152 / 1150) * (2304 / 2302)) *
       (w53 * b107 * b431 * (864 / 862) * (3456 / 3454)) *
       (b647 * (2592 / 2590) * (5184 / 5182)) *
       ((972 / 970) * (7776 / 7774)) *
       (729 / 726)) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun x => 3 ∣ x + 1) β, mul_comm]
    exact mul_le_mul hM hZ (Finset.prod_nonneg fun q hq => (hpos q (Finset.mem_filter.mp hq).1).le) hM_nn
  have hprod_nn : 0 ≤ ∏ x ∈ L, β x := Finset.prod_nonneg fun x hx => (hpos x hx).le
  have hmain1 := hmain.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbase (by positivity)) hprod_nn)
  have hRnn : 0 ≤ ((w31 * b127) * (2048 / 2047)) *
      ((w5 * w11 * w23 * w47 * b191 * b383 * (1536 / 1534)) *
       (w17 * w71 * (1152 / 1150) * (2304 / 2302)) *
       (w53 * b107 * b431 * (864 / 862) * (3456 / 3454)) *
       (b647 * (2592 / 2590) * (5184 / 5182)) *
       ((972 / 970) * (7776 / 7774)) *
       (729 / 726)) := by
    have a1 : 0 ≤ w5 := by linarith
    have a2 : 0 ≤ w11 := by linarith
    have a3 : 0 ≤ w17 := by linarith
    have a4 : 0 ≤ w23 := by linarith
    have a5 : 0 ≤ w47 := by linarith
    have a6 : 0 ≤ w53 := by linarith
    have a7 : 0 ≤ w71 := by linarith
    have a8 : 0 ≤ b191 := by norm_num [b191]
    have a9 : 0 ≤ b383 := by norm_num [b383]
    have a10 : 0 ≤ b107 := by norm_num [b107]
    have a11 : 0 ≤ b431 := by norm_num [b431]
    have a12 : 0 ≤ b647 := by norm_num [b647]
    have c1 : 0 ≤ w5 * w11 * w23 * w47 * b191 * b383 * (1536 / 1534) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg a1 a2) a4) a5) a8) a9) (by norm_num)
    have c2 : 0 ≤ w17 * w71 * (1152 / 1150) * (2304 / 2302) :=
      mul_nonneg (mul_nonneg (mul_nonneg a3 a7) (by norm_num)) (by norm_num)
    have c3 : 0 ≤ w53 * b107 * b431 * (864 / 862) * (3456 / 3454) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg a6 a10) a11) (by norm_num)) (by norm_num)
    have c4 : 0 ≤ b647 * (2592 / 2590) * (5184 / 5182) :=
      mul_nonneg (mul_nonneg a12 (by norm_num)) (by norm_num)
    have c5 : 0 ≤ (972 / 970 : ℚ) * (7776 / 7774) := by norm_num
    exact mul_nonneg hM_nn (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg c1 c2) c3) c4) c5) (by norm_num))
  exact close_20 hm20 (hmain1.trans (mul_le_mul_of_nonneg_left hX (by positivity))) hbase0 hRnn hnum


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem kill_3_odd {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p) :
    ∀ d ∈ ({47, 57, 71, 83, 95, 121, 129, 133, 143, 169, 177, 199, 201, 209, 219, 227, 233, 237, 257, 267, 269, 293, 305, 309, 311, 321, 339, 367, 379, 381, 397, 411, 427, 433, 439, 447, 471, 473} : Finset ℕ), e % (2 * d) ≠ d := by
  let bigP : List ℕ := [2281, 2383, 2389, 2473, 2731, 2791, 2851, 3079, 3187, 3331, 3517, 3529, 3541, 3761, 3769, 4051, 4057, 4153, 4231, 5153, 5303, 5419, 5581, 6563, 6841, 7057, 7151, 7537, 7687, 8461, 8779, 9293, 10169, 10429, 11161, 13159, 13171, 13681, 14221, 14929, 15073, 15199, 16921, 17029, 20857, 22861, 25981, 26317, 27361, 28603, 29833, 30841, 31817, 32563, 37171, 43691, 53197, 54577, 59393, 61333, 61681]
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
theorem kill_2_gen {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p) :
    ∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 33, 34, 35, 38, 46, 48, 51, 55, 56, 59, 62, 63, 65, 68, 74, 82, 83, 85, 86, 94, 95, 97, 111, 112, 116, 117, 118, 119, 122, 123, 131, 134, 135, 142, 143, 146, 149, 152, 155, 157, 166, 171, 174, 178, 185, 194, 196} : Finset ℕ), m % (2 * d) ≠ d := by
  let bigP : List ℕ := [2281, 2383, 2389, 2473, 2731, 2791, 2851, 3079, 3187, 3331, 3517, 3529, 3541, 3761, 3769, 4051, 4057, 4153, 4231, 5153, 5303, 5419, 5581, 6563, 6841, 7057, 7151, 7537, 7687, 8461, 8779, 9293, 10169, 10429, 11161, 13159, 13171, 13681, 14221, 14929, 15073, 15199, 16921, 17029, 20857, 22861, 25981, 26317, 27361, 28603, 29833, 30841, 31817, 32563, 37171, 43691, 53197, 54577, 59393, 61333, 61681]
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
theorem kill_2_61 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p) (hextra : 61 ∣ 1 + 3 ^ e) :
    ∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 33, 34, 35, 38, 46, 48, 51, 55, 56, 59, 62, 63, 65, 68, 74, 82, 83, 85, 86, 94, 95, 97, 111, 112, 116, 117, 118, 119, 122, 123, 131, 134, 135, 137, 142, 143, 146, 149, 152, 155, 157, 166, 171, 173, 174, 178, 185, 194, 196} : Finset ℕ), m % (2 * d) ≠ d := by
  let bigP : List ℕ := [2281, 2383, 2389, 2473, 2731, 2791, 2851, 3079, 3187, 3331, 3517, 3529, 3541, 3761, 3769, 4051, 4057, 4153, 4231, 5153, 5303, 5419, 5581, 6563, 6841, 7057, 7151, 7537, 7687, 8461, 8779, 9293, 10169, 10429, 11161, 13159, 13171, 13681, 14221, 14929, 15073, 15199, 16921, 17029, 20857, 22861, 25981, 26317, 27361, 28603, 29833, 30841, 31817, 32563, 37171, 43691, 53197, 54577, 59393, 61333, 61681]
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
    (137, 61, [], [1097]), (142, 5, [], [569]), (143, 683, [], [2731]),
    (146, 7, [293], [293]), (149, 5, [1193, 199], [1193, 199]), (152, 11, [257, 43], [27361, 13681, 6841]),
    (155, 5, [11161, 5581, 2791, 349], [11161, 5581, 2791, 349]), (157, 5, [15073, 7537, 3769], [15073, 7537, 3769, 29]), (166, 5, [997, 499], [997, 499]),
    (171, 19, [], []), (173, 31, [4153], [61]), (174, 5, [349], [349]),
    (178, 5, [], [1069]), (185, 7, [1777], [1481, 13]), (194, 5, [], [389]),
    (196, 5, [7057, 3529], [7057, 3529, 353, 59])
  ]
  let checkCert : (ℕ × ℕ × List ℕ × List ℕ) → Bool := fun c =>
    let d := c.1; let q := c.2.1; let l1 := c.2.2.1; let l2 := c.2.2.2
    decide (d < 4096) && ((decide (2 ≤ q) && decide (q < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (q ≤ d) || (q % d != 0))) || bigP.contains q) && (q != 2) && (q != 3) &&
    (l1.foldl (fun (acc : Bool × ℕ) y =>
      (acc.1 && ((decide (2 ≤ y) && decide (y < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (y ≤ d) || (y % d != 0))) || bigP.contains y) && (y != 2) && (y != 3) &&
        (if acc.2 == 0 then
           ((61 % y == 0) ||
            (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 2 else 1)) % y) 1 + 1) % y == 0))
         else (acc.2 + 1) % y == 0), y)) (true, 0)).1 &&
    (l2.foldl (fun (acc : Bool × ℕ) y =>
      (acc.1 && ((decide (2 ≤ y) && decide (y < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (y ≤ d) || (y % d != 0))) || bigP.contains y) && (y != 2) && (y != 3) &&
        (if acc.2 == 0 then
           ((61 % y == 0) ||
            (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 2 else 1)) % y) 1 + 1) % y == 0))
         else (acc.2 + 1) % y == 0), y)) (true, 0)).1 &&
    (match l1.getLast?, l2.getLast? with
     | none, none =>
         (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 2 else 1)) % (q * q)) 1 + 1) % (q * q) == 0) ||
         ((61 % q == 0) && (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 2 else 1)) % q) 1 + 1) % q == 0))
     | some a, none =>
         ((a + 1) % q == 0) &&
         ((61 % q == 0) || (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 2 else 1)) % q) 1 + 1) % q == 0))
     | none, some b =>
         ((b + 1) % q == 0) &&
         ((61 % q == 0) || (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 2 else 1)) % q) 1 + 1) % q == 0))
     | some a, some b =>
         if a == b then (a + 1) % (q * q) == 0 else ((a + 1) % q == 0) && ((b + 1) % q == 0))
  have hAll : certs.all checkCert = true := by decide
  have hCov : ([10, 12, 14, 18, 20, 22, 24, 25, 26, 33, 34, 35, 38, 46, 48, 51, 55, 56, 59, 62, 63, 65, 68, 74, 82, 83, 85, 86, 94, 95, 97, 111, 112, 116, 117, 118, 119, 122, 123, 131, 134, 135, 137, 142, 143, 146, 149, 152, 155, 157, 166, 171, 173, 174, 178, 185, 194, 196] : List ℕ).all (fun d0 => certs.any (fun c => c.1 == d0)) = true := by decide
  intro d hd hmod
  have hdl : d ∈ ([10, 12, 14, 18, 20, 22, 24, 25, 26, 33, 34, 35, 38, 46, 48, 51, 55, 56, 59, 62, 63, 65, 68, 74, 82, 83, 85, 86, 94, 95, 97, 111, 112, 116, 117, 118, 119, 122, 123, 131, 134, 135, 137, 142, 143, 146, 149, 152, 155, 157, 166, 171, 173, 174, 178, 185, 194, 196] : List ℕ) := by simpa using hd
  have hcov := List.all_eq_true.mp hCov d hdl
  simp only [List.any_eq_true, beq_iff_eq] at hcov
  obtain ⟨⟨d0, q, l1, l2⟩, hmem, heq⟩ := hcov
  dsimp only at heq; subst heq
  have hok := List.all_eq_true.mp hAll (d0, q, l1, l2) hmem
  have hAB : (1 + 2 ^ d0) * 61 ∣ (2 ^ m + 1) * (1 + 3 ^ e) := mul_dvd_mul (by simpa [add_comm 1 (2 ^ d0)] using tpd hmod) hextra
  exact kill_of_z3_cert hbigP hP E hAB hok


set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem kill_2_547 {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p) (hextra : 547 ∣ 1 + 3 ^ e) :
    ∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 33, 34, 35, 38, 46, 48, 51, 55, 56, 59, 62, 63, 65, 68, 74, 82, 83, 85, 86, 94, 95, 97, 107, 111, 112, 116, 117, 118, 119, 122, 123, 131, 134, 135, 142, 143, 146, 149, 152, 155, 157, 166, 171, 174, 178, 185, 193, 194, 196} : Finset ℕ), m % (2 * d) ≠ d := by
  let bigP : List ℕ := [2281, 2383, 2389, 2473, 2731, 2791, 2851, 3079, 3187, 3331, 3517, 3529, 3541, 3761, 3769, 4051, 4057, 4153, 4231, 5153, 5303, 5419, 5581, 6563, 6841, 7057, 7151, 7537, 7687, 8461, 8779, 9293, 10169, 10429, 11161, 13159, 13171, 13681, 14221, 14929, 15073, 15199, 16921, 17029, 20857, 22861, 25981, 26317, 27361, 28603, 29833, 30841, 31817, 32563, 37171, 43691, 53197, 54577, 59393, 61333, 61681]
  have hbigP : ∀ p ∈ bigP, p.Prime := pratt_all_prime
  let certs : List (ℕ × ℕ × List ℕ × List ℕ) := [
    (10, 5, [], []), (12, 11, [241], [241]), (14, 5, [], [29]),
    (18, 5, [], [109]), (20, 5, [61681, 30841, 2203, 19], [61681, 30841, 2203, 29]), (22, 5, [397, 199], [397, 199]),
    (24, 7, [97], [97]), (25, 13, [4051, 1013], [4051, 1013]), (26, 5, [], [157, 79]),
    (33, 5, [683, 19], [20857, 10429]), (34, 137, [], [547]), (35, 11, [], [43]),
    (38, 5, [], [229]), (46, 13, [1013], [1013]), (48, 7, [193, 97], [193, 97]),
    (51, 11, [307], [43691]), (55, 11, [], []), (56, 43, [257], [5153, 859]),
    (59, 5, [37171, 9293, 1549], [37171, 9293, 1549]), (62, 5, [5581, 2791, 349], [5581, 2791, 349]), (63, 5, [19], [5419]),
    (65, 11, [], [131]), (68, 17, [], []), (74, 5, [149], [149]),
    (82, 5, [], [10169]), (83, 5, [499], [499]), (85, 11, [], [43691]),
    (86, 5, [], [173, 29]), (94, 5, [], [3761, 19]), (95, 7, [2281], [2281, 163, 41]),
    (97, 7, [1553], [31817, 5303, 13]), (107, 23, [643], [547, 137]), (111, 7, [3331], [3331]),
    (112, 5, [449], [449]), (116, 5, [59393, 19], [59393, 521, 29]), (117, 19, [], [2731, 683]),
    (118, 11, [3541], [1181, 197]), (119, 11, [43], [43691]), (122, 5, [], [1709]),
    (123, 5, [739], [739, 37, 19]), (131, 5, [1049], [1049]), (134, 5, [], [269]),
    (135, 7, [811], [331, 83]), (142, 5, [], [569]), (143, 683, [], [2731]),
    (146, 7, [293], [293]), (149, 5, [1193, 199], [1193, 199]), (152, 11, [257, 43], [27361, 13681, 6841]),
    (155, 5, [11161, 5581, 2791, 349], [11161, 5581, 2791, 349]), (157, 5, [15073, 7537, 3769], [15073, 7537, 3769, 29]), (166, 5, [997, 499], [997, 499]),
    (171, 19, [], []), (174, 5, [349], [349]), (178, 5, [], [1069]),
    (185, 7, [1777], [1481, 13]), (193, 547, [], [6563]), (194, 5, [], [389]),
    (196, 5, [7057, 3529], [7057, 3529, 353, 59])
  ]
  let checkCert : (ℕ × ℕ × List ℕ × List ℕ) → Bool := fun c =>
    let d := c.1; let q := c.2.1; let l1 := c.2.2.1; let l2 := c.2.2.2
    decide (d < 4096) && ((decide (2 ≤ q) && decide (q < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (q ≤ d) || (q % d != 0))) || bigP.contains q) && (q != 2) && (q != 3) &&
    (l1.foldl (fun (acc : Bool × ℕ) y =>
      (acc.1 && ((decide (2 ≤ y) && decide (y < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (y ≤ d) || (y % d != 0))) || bigP.contains y) && (y != 2) && (y != 3) &&
        (if acc.2 == 0 then
           ((547 % y == 0) ||
            (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 2 else 1)) % y) 1 + 1) % y == 0))
         else (acc.2 + 1) % y == 0), y)) (true, 0)).1 &&
    (l2.foldl (fun (acc : Bool × ℕ) y =>
      (acc.1 && ((decide (2 ≤ y) && decide (y < 2209) && ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun d => decide (y ≤ d) || (y % d != 0))) || bigP.contains y) && (y != 2) && (y != 3) &&
        (if acc.2 == 0 then
           ((547 % y == 0) ||
            (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 2 else 1)) % y) 1 + 1) % y == 0))
         else (acc.2 + 1) % y == 0), y)) (true, 0)).1 &&
    (match l1.getLast?, l2.getLast? with
     | none, none =>
         (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 2 else 1)) % (q * q)) 1 + 1) % (q * q) == 0) ||
         ((547 % q == 0) && (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 2 else 1)) % q) 1 + 1) % q == 0))
     | some a, none =>
         ((a + 1) % q == 0) &&
         ((547 % q == 0) || (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 2 else 1)) % q) 1 + 1) % q == 0))
     | none, some b =>
         ((b + 1) % q == 0) &&
         ((547 % q == 0) || (((List.range 12).foldr (fun i r => (r ^ 2 * (if (d / 2 ^ i) % 2 == 1 then 2 else 1)) % q) 1 + 1) % q == 0))
     | some a, some b =>
         if a == b then (a + 1) % (q * q) == 0 else ((a + 1) % q == 0) && ((b + 1) % q == 0))
  have hAll : certs.all checkCert = true := by decide
  have hCov : ([10, 12, 14, 18, 20, 22, 24, 25, 26, 33, 34, 35, 38, 46, 48, 51, 55, 56, 59, 62, 63, 65, 68, 74, 82, 83, 85, 86, 94, 95, 97, 107, 111, 112, 116, 117, 118, 119, 122, 123, 131, 134, 135, 142, 143, 146, 149, 152, 155, 157, 166, 171, 174, 178, 185, 193, 194, 196] : List ℕ).all (fun d0 => certs.any (fun c => c.1 == d0)) = true := by decide
  intro d hd hmod
  have hdl : d ∈ ([10, 12, 14, 18, 20, 22, 24, 25, 26, 33, 34, 35, 38, 46, 48, 51, 55, 56, 59, 62, 63, 65, 68, 74, 82, 83, 85, 86, 94, 95, 97, 107, 111, 112, 116, 117, 118, 119, 122, 123, 131, 134, 135, 142, 143, 146, 149, 152, 155, 157, 166, 171, 174, 178, 185, 193, 194, 196] : List ℕ) := by simpa using hd
  have hcov := List.all_eq_true.mp hCov d hdl
  simp only [List.any_eq_true, beq_iff_eq] at hcov
  obtain ⟨⟨d0, q, l1, l2⟩, hmem, heq⟩ := hcov
  dsimp only at heq; subst heq
  have hok := List.all_eq_true.mp hAll (d0, q, l1, l2) hmem
  have hAB : (1 + 2 ^ d0) * 547 ∣ (2 ^ m + 1) * (1 + 3 ^ e) := mul_dvd_mul (by simpa [add_comm 1 (2 ^ d0)] using tpd hmod) hextra
  exact kill_of_z3_cert hbigP hP E hAB hok


set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩
  refine ⟨max 19 (max A1 (max A2 A3)), ?_⟩
  intro n hn honly3 hcases _hD3 hodd _hge5 _hv2 hbud _hqex
  by_cases ha19 : padicValNat 2 n ≤ 19
  · exact ha19.trans (le_max_left _ _)
  have ha20 : 20 ≤ padicValNat 2 n := by omega
  set a := padicValNat 2 n
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  obtain ⟨hP, h3P, E⟩ := setup3 hn honly3
  have hPn : ∀ p ∈ P, p ∣ n := fun p hp =>
    Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1)
  have h2gen := kill_2_gen hP E
  rcases hcases with he5 | he7 | he11 | he13 | he19 | he41
  · -- e = 5 -> H1
    rw [he5] at E
    obtain ⟨S1, -, -, -, -, -, S7, -⟩ := facts hP (prime_dvd_prime_pow Nat.prime_three) E
    have h61 : 61 ∈ P := S7 61 (by norm_num) (by norm_num) (by decide) (by norm_num)
    have h31 : 31 ∈ P := S1 31 (by norm_num) (by norm_num) (by decide) 61 h61 (by norm_num)
    have h2_61 := kill_2_61 hP E (by norm_num : 61 ∣ 1 + 3 ^ 5)
    exact (h1 n hn honly3 (Or.inl ⟨he5, hPn 31 h31, hPn 61 h61, h2_61⟩) hbud).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · -- e = 7 -> H1
    rw [he7] at E
    obtain ⟨S1, -, -, -, -, -, S7, -⟩ := facts hP (prime_dvd_prime_pow Nat.prime_three) E
    have h547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (by decide) (by norm_num)
    have h137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (by decide) 547 h547 (by norm_num)
    have h23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (by decide) 137 h137 (by norm_num)
    have h2_547 := kill_2_547 hP E (by norm_num : 547 ∣ 1 + 3 ^ 7)
    exact (h1 n hn honly3 (Or.inr ⟨he7, hPn 23 h23, hPn 137 h137, hPn 547 h547, h2_547⟩) hbud).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  · -- e = 11 -> H2
    rw [he11] at E
    obtain ⟨S1, S2, S3, S4, -, -, S7, S8⟩ := facts hP (prime_dvd_prime_pow Nat.prime_three) E
    have h67 : 67 ∈ P := S7 67 (by norm_num) (by norm_num) (by decide) (by norm_num)
    have h661 : 661 ∈ P := S7 661 (by norm_num) (by norm_num) (by decide) (by norm_num)
    have h17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (by decide) 67 h67 (by norm_num)
    have h331 : 331 ∈ P := S1 331 (by norm_num) (by norm_num) (by decide) 661 h661 (by norm_num)
    have h83 : 83 ∈ P := S1 83 (by norm_num) (by norm_num) (by decide) 331 h331 (by norm_num)
    have h7 : 7 ∈ P := S1 7 (by norm_num) (by norm_num) (by decide) 83 h83 (by norm_num)
    set F : Finset ℕ := {7, 17, 67, 83, 331, 661}
    have hFP : F ⊆ P := by
      intro x hx; simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have hFcl : ∀ q ∈ P \ F, ∀ c ∈ F, ¬ c ∣ q + 1 := by
      intro q hq c hc hd
      have hqP := (Finset.mem_sdiff.mp hq).1; have hqF := (Finset.mem_sdiff.mp hq).2
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hqF (by have := S3 7 (by norm_num) (by norm_num) (by decide) q hqP 83 h83 hd (by norm_num); simp [F, this])
      · exact hqF (by have := S3 17 (by norm_num) (by norm_num) (by decide) q hqP 67 h67 hd (by norm_num); simp [F, this])
      · exact S8 67 (by norm_num) (by norm_num) (by decide) (by norm_num) q hqP hd
      · exact hqF (by have := S3 83 (by norm_num) (by norm_num) (by decide) q hqP 331 h331 hd (by norm_num); simp [F, this])
      · exact hqF (by have := S3 331 (by norm_num) (by norm_num) (by decide) q hqP 661 h661 hd (by norm_num); simp [F, this])
      · exact S8 661 (by norm_num) (by norm_num) (by decide) (by norm_num) q hqP hd
    have hbase : (((1 + 3 ^ 11) * ∏ p ∈ F, (p + 1) : ℕ) : ℚ) / ((3 ^ 11 * ∏ p ∈ F, p : ℕ) : ℚ) ≤ 12486 / 10000 := by
      simp [F]; norm_num
    have h17nF : 17 ∉ P \ F := fun h => (Finset.mem_sdiff.mp h).2 (by simp [F])
    have h5P : 5 ∈ P := by
      by_contra h5n
      exact z3_tree_kill ha20 hP hFP h3P hFcl (by simp [F]) E hbase (by norm_num)
        True False True False False False False False
        (fun _ h => h5n (Finset.mem_sdiff.mp h).1) False.elim (fun _ => h17nF) False.elim False.elim False.elim False.elim False.elim
        1 ((12 / 11) * ((44 / 43) * (258 / 256))) 1 ((24 / 23) * ((138 / 137) * (548 / 546)))
        ((32 / 31) * ((62 / 61) * (488 / 486))) ((48 / 47) * ((282 / 281) * (1124 / 1122)))
        ((54 / 53) * ((212 / 211) * (422 / 420))) ((72 / 71) * (284 / 282))
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by norm_num)
    have h11_23 : 11 ∣ n ∨ 23 ∣ n := by
      by_contra h; push Not at h; obtain ⟨h11n, h23n⟩ := h
      exact z3_tree_kill ha20 hP hFP h3P hFcl (by simp [F]) E hbase (by norm_num)
        False True True True False False False False
        False.elim (fun _ h => h11n (hPn 11 (Finset.mem_sdiff.mp h).1)) (fun _ => h17nF)
        (fun _ h => h23n (hPn 23 (Finset.mem_sdiff.mp h).1)) False.elim False.elim False.elim False.elim
        ((6 / 5) * ((20 / 19) * ((38 / 37) * ((74 / 73) * (1460 / 1458))))) 1 1 1
        ((32 / 31) * ((62 / 61) * (488 / 486))) ((48 / 47) * ((282 / 281) * (1124 / 1122)))
        ((54 / 53) * ((212 / 211) * (422 / 420))) ((72 / 71) * (284 / 282))
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by norm_num)
    have h11_31 : 11 ∣ n ∨ 31 ∣ n := by
      by_contra h; push Not at h; obtain ⟨h11n, h31n⟩ := h
      exact z3_tree_kill ha20 hP hFP h3P hFcl (by simp [F]) E hbase (by norm_num)
        False True True False True False False False
        False.elim (fun _ h => h11n (hPn 11 (Finset.mem_sdiff.mp h).1)) (fun _ => h17nF) False.elim
        (fun _ h => h31n (hPn 31 (Finset.mem_sdiff.mp h).1)) False.elim False.elim False.elim
        ((6 / 5) * ((20 / 19) * ((38 / 37) * ((74 / 73) * (1460 / 1458))))) 1 1
        ((24 / 23) * ((138 / 137) * (548 / 546))) 1 ((48 / 47) * ((282 / 281) * (1124 / 1122)))
        ((54 / 53) * ((212 / 211) * (422 / 420))) ((72 / 71) * (284 / 282))
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by norm_num)
    have h11_47_53 : 11 ∣ n ∨ 47 ∣ n ∨ 53 ∣ n := by
      by_contra h; push Not at h; obtain ⟨h11n, h47n, h53n⟩ := h
      exact z3_tree_kill ha20 hP hFP h3P hFcl (by simp [F]) E hbase (by norm_num)
        False True True False False True True False
        False.elim (fun _ h => h11n (hPn 11 (Finset.mem_sdiff.mp h).1)) (fun _ => h17nF) False.elim False.elim
        (fun _ h => h47n (hPn 47 (Finset.mem_sdiff.mp h).1)) (fun _ h => h53n (hPn 53 (Finset.mem_sdiff.mp h).1)) False.elim
        ((6 / 5) * ((20 / 19) * ((38 / 37) * ((74 / 73) * (1460 / 1458))))) 1 1
        ((24 / 23) * ((138 / 137) * (548 / 546))) ((32 / 31) * ((62 / 61) * (488 / 486))) 1 1
        ((72 / 71) * (284 / 282))
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by norm_num)
    have hd11 : ∀ d ∈ ({6, 15, 17} : Finset ℕ), a % (2 * d) ≠ d := by
      intro d hd hmod
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl
      · have h13 : 13 ∈ P := S2 13 (by norm_num) (by norm_num) (by decide) ((by norm_num : 13 ∣ 2 ^ 6 + 1).trans (tpd hmod))
        have := S3 7 (by norm_num) (by norm_num) (by decide) 13 h13 83 h83 (by norm_num) (by norm_num); omega
      · exact S4 331 (by norm_num) (by norm_num) (by decide) ((by norm_num : 331 ∣ 2 ^ 15 + 1).trans (tpd hmod)) 661 h661 (by norm_num)
      · have hq : 43691 ∈ P := S2 43691 (by norm_num) (by norm_num) (by decide) ((by norm_num : 43691 ∣ 2 ^ 17 + 1).trans (tpd hmod))
        have := S3 331 (by norm_num) (by norm_num) (by decide) 43691 hq 661 h661 (by norm_num) (by norm_num); omega
    have h7n : ∀ p ∈ ({5, 7, 17, 67, 83, 331, 661} : Finset ℕ), p ∣ n := by
      intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hPn _ (by assumption)
    exact (h2 n hn honly3 h2gen (Or.inl ⟨he11, h7n, h11_23, h11_31, h11_47_53, hd11⟩) hbud).trans
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  · -- e = 13 -> H2
    rw [he13] at E
    obtain ⟨S1, S2, S3, S4, -, -, S7, S8⟩ := facts hP (prime_dvd_prime_pow Nat.prime_three) E
    have h398581 : 398581 ∈ P := S7 398581 (by norm_num) (by norm_num) (by decide) (by norm_num)
    have h17 : 17 ∈ P := S1 17 (by norm_num) (by norm_num) (by decide) 398581 h398581 (by norm_num)
    have h19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (by decide) 398581 h398581 (by norm_num)
    have h617 : 617 ∈ P := S1 617 (by norm_num) (by norm_num) (by decide) 398581 h398581 (by norm_num)
    have h5 : 5 ∈ P := S1 5 Nat.prime_five (by norm_num) (by decide) 19 h19 (by norm_num)
    have h103 : 103 ∈ P := S1 103 (by norm_num) (by norm_num) (by decide) 617 h617 (by norm_num)
    have h13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (by decide) 103 h103 (by norm_num)
    have h7 : 7 ∈ P := S1 7 (by norm_num) (by norm_num) (by decide) 13 h13 (by norm_num)
    set F : Finset ℕ := {5, 7, 13, 17, 19, 103, 617, 398581}
    have hFP : F ⊆ P := by
      intro x hx; simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have hFcl : ∀ q ∈ P \ F, ∀ c ∈ F, ¬ c ∣ q + 1 := by
      intro q hq c hc hd
      have hqP := (Finset.mem_sdiff.mp hq).1; have hqF := (Finset.mem_sdiff.mp hq).2
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hqF (by have := S3 5 Nat.prime_five (by norm_num) (by decide) q hqP 19 h19 hd (by norm_num); simp [F, this])
      · exact hqF (by have := S3 7 (by norm_num) (by norm_num) (by decide) q hqP 13 h13 hd (by norm_num); simp [F, this])
      · exact hqF (by have := S3 13 (by norm_num) (by norm_num) (by decide) q hqP 103 h103 hd (by norm_num); simp [F, this])
      · exact hqF (by have := S3 17 (by norm_num) (by norm_num) (by decide) q hqP 398581 h398581 hd (by norm_num); simp [F, this])
      · exact hqF (by have := S3 19 (by norm_num) (by norm_num) (by decide) q hqP 398581 h398581 hd (by norm_num); simp [F, this])
      · exact hqF (by have := S3 103 (by norm_num) (by norm_num) (by decide) q hqP 617 h617 hd (by norm_num); simp [F, this])
      · exact hqF (by have := S3 617 (by norm_num) (by norm_num) (by decide) q hqP 398581 h398581 hd (by norm_num); simp [F, this])
      · exact S8 398581 (by norm_num) (by norm_num) (by decide) (by norm_num) q hqP hd
    have hbase : (((1 + 3 ^ 13) * ∏ p ∈ F, (p + 1) : ℕ) : ℚ) / ((3 ^ 13 * ∏ p ∈ F, p : ℕ) : ℚ) ≤ 16648 / 10000 := by
      simp [F]; norm_num
    have h5nF : 5 ∉ P \ F := fun h => (Finset.mem_sdiff.mp h).2 (by simp [F])
    have h17nF : 17 ∉ P \ F := fun h => (Finset.mem_sdiff.mp h).2 (by simp [F])
    have h11_23 : 11 ∣ n ∨ 23 ∣ n := by
      by_contra h; push Not at h; obtain ⟨h11n, h23n⟩ := h
      exact z3_tree_kill ha20 hP hFP h3P hFcl (by simp [F]) E hbase (by norm_num)
        True True True True False False False False
        (fun _ => h5nF) (fun _ h => h11n (hPn 11 (Finset.mem_sdiff.mp h).1)) (fun _ => h17nF)
        (fun _ h => h23n (hPn 23 (Finset.mem_sdiff.mp h).1)) False.elim False.elim False.elim False.elim
        1 1 1 1 ((32 / 31) * ((62 / 61) * (488 / 486))) ((48 / 47) * ((282 / 281) * (1124 / 1122)))
        ((54 / 53) * ((212 / 211) * (422 / 420))) ((72 / 71) * (284 / 282))
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by norm_num)
    have h11_31 : 11 ∣ n ∨ 31 ∣ n := by
      by_contra h; push Not at h; obtain ⟨h11n, h31n⟩ := h
      exact z3_tree_kill ha20 hP hFP h3P hFcl (by simp [F]) E hbase (by norm_num)
        True True True False True False False False
        (fun _ => h5nF) (fun _ h => h11n (hPn 11 (Finset.mem_sdiff.mp h).1)) (fun _ => h17nF) False.elim
        (fun _ h => h31n (hPn 31 (Finset.mem_sdiff.mp h).1)) False.elim False.elim False.elim
        1 1 1 ((24 / 23) * ((138 / 137) * (548 / 546))) 1 ((48 / 47) * ((282 / 281) * (1124 / 1122)))
        ((54 / 53) * ((212 / 211) * (422 / 420))) ((72 / 71) * (284 / 282))
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by norm_num)
    have h11_47_53 : 11 ∣ n ∨ 47 ∣ n ∨ 53 ∣ n := by
      by_contra h; push Not at h; obtain ⟨h11n, h47n, h53n⟩ := h
      exact z3_tree_kill ha20 hP hFP h3P hFcl (by simp [F]) E hbase (by norm_num)
        True True True False False True True False
        (fun _ => h5nF) (fun _ h => h11n (hPn 11 (Finset.mem_sdiff.mp h).1)) (fun _ => h17nF) False.elim False.elim
        (fun _ h => h47n (hPn 47 (Finset.mem_sdiff.mp h).1)) (fun _ h => h53n (hPn 53 (Finset.mem_sdiff.mp h).1)) False.elim
        1 1 1 ((24 / 23) * ((138 / 137) * (548 / 546))) ((32 / 31) * ((62 / 61) * (488 / 486))) 1 1
        ((72 / 71) * (284 / 282))
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by norm_num)
    have hd13 : ∀ d ∈ ({6, 9, 11, 21} : Finset ℕ), a % (2 * d) ≠ d := by
      intro d hd hmod
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl
      · exact S4 5 Nat.prime_five (by norm_num) (by decide) ((by norm_num : 5 ∣ 2 ^ 6 + 1).trans (tpd hmod)) 19 h19 (by norm_num)
      · exact S4 19 (by norm_num) (by norm_num) (by decide) ((by norm_num : 19 ∣ 2 ^ 9 + 1).trans (tpd hmod)) 398581 h398581 (by norm_num)
      · have hq : 683 ∈ P := S2 683 (by norm_num) (by norm_num) (by decide) ((by norm_num : 683 ∣ 2 ^ 11 + 1).trans (tpd hmod))
        have := S3 19 (by norm_num) (by norm_num) (by decide) 683 hq 398581 h398581 (by norm_num) (by norm_num); omega
      · have hq : 5419 ∈ P := S2 5419 (by norm_num) (by norm_num) (by decide) ((by norm_num : 5419 ∣ 2 ^ 21 + 1).trans (tpd hmod))
        have := S3 5 Nat.prime_five (by norm_num) (by decide) 5419 hq 19 h19 (by norm_num) (by norm_num); omega
    have h8n : ∀ p ∈ ({5, 7, 13, 17, 19, 103, 617, 398581} : Finset ℕ), p ∣ n := by
      intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hPn _ (by assumption)
    exact (h2 n hn honly3 h2gen (Or.inr (Or.inl ⟨he13, h8n, h11_23, h11_31, h11_47_53, hd13⟩)) hbud).trans
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  · -- e = 19 -> H2
    rw [he19] at E
    obtain ⟨S1, S2, S3, S4, -, -, S7, S8⟩ := facts hP (prime_dvd_prime_pow Nat.prime_three) E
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
    set F : Finset ℕ := {5, 7, 11, 13, 23, 31, 131, 389, 2851, 101917}
    have hFP : F ⊆ P := by
      intro x hx; simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    have hFcl : ∀ q ∈ P \ F, ∀ c ∈ F, ¬ c ∣ q + 1 := by
      intro q hq c hc hd
      have hqP := (Finset.mem_sdiff.mp hq).1; have hqF := (Finset.mem_sdiff.mp hq).2
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hqF (by have := S3 5 Nat.prime_five (by norm_num) (by decide) q hqP 389 h389 hd (by norm_num); simp [F, this])
      · exact hqF (by have := S3 7 (by norm_num) (by norm_num) (by decide) q hqP 13 h13 hd (by norm_num); simp [F, this])
      · exact hqF (by have := S3 11 (by norm_num) (by norm_num) (by decide) q hqP 131 h131 hd (by norm_num); simp [F, this])
      · exact hqF (by have := S3 13 (by norm_num) (by norm_num) (by decide) q hqP 389 h389 hd (by norm_num); simp [F, this])
      · exact hqF (by have := S3 23 (by norm_num) (by norm_num) (by decide) q hqP 2851 h2851 hd (by norm_num); simp [F, this])
      · exact hqF (by have := S3 31 (by norm_num) (by norm_num) (by decide) q hqP 2851 h2851 hd (by norm_num); simp [F, this])
      · exact hqF (by have := S3 131 (by norm_num) (by norm_num) (by decide) q hqP 101917 h101917 hd (by norm_num); simp [F, this])
      · exact hqF (by have := S3 389 (by norm_num) (by norm_num) (by decide) q hqP 101917 h101917 hd (by norm_num); simp [F, this])
      · exact S8 2851 (by norm_num) (by norm_num) (by decide) (by norm_num) q hqP hd
      · exact S8 101917 (by norm_num) (by norm_num) (by decide) (by norm_num) q hqP hd
    have hbase : (((1 + 3 ^ 19) * ∏ p ∈ F, (p + 1) : ℕ) : ℚ) / ((3 ^ 19 * ∏ p ∈ F, p : ℕ) : ℚ) ≤ 17539 / 10000 := by
      simp [F]; norm_num
    have h5nF : 5 ∉ P \ F := fun h => (Finset.mem_sdiff.mp h).2 (by simp [F])
    have h11nF : 11 ∉ P \ F := fun h => (Finset.mem_sdiff.mp h).2 (by simp [F])
    have h23nF : 23 ∉ P \ F := fun h => (Finset.mem_sdiff.mp h).2 (by simp [F])
    have h31nF : 31 ∉ P \ F := fun h => (Finset.mem_sdiff.mp h).2 (by simp [F])
    have h17P : 17 ∈ P := by
      by_contra h17n
      exact z3_tree_kill ha20 hP hFP h3P hFcl (by simp [F]) E hbase (by norm_num)
        True True True True True False False False
        (fun _ => h5nF) (fun _ => h11nF) (fun _ h => h17n (Finset.mem_sdiff.mp h).1)
        (fun _ => h23nF) (fun _ => h31nF) False.elim False.elim False.elim
        1 1 1 1 1 ((48 / 47) * ((282 / 281) * (1124 / 1122)))
        ((54 / 53) * ((212 / 211) * (422 / 420))) ((72 / 71) * (284 / 282))
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by norm_num)
    have h47_53_71 : 47 ∣ n ∨ 53 ∣ n ∨ 71 ∣ n := by
      by_contra h; push Not at h; obtain ⟨h47n, h53n, h71n⟩ := h
      exact z3_tree_kill ha20 hP hFP h3P hFcl (by simp [F]) E hbase (by norm_num)
        True True False True True True True True
        (fun _ => h5nF) (fun _ => h11nF) False.elim (fun _ => h23nF) (fun _ => h31nF)
        (fun _ h => h47n (hPn 47 (Finset.mem_sdiff.mp h).1))
        (fun _ h => h53n (hPn 53 (Finset.mem_sdiff.mp h).1))
        (fun _ h => h71n (hPn 71 (Finset.mem_sdiff.mp h).1))
        1 1 ((18 / 17) * (102 / 100)) 1 1 1 1 1
        (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by norm_num)
    have hd19 : ∀ d ∈ ({5, 6, 7, 9, 15, 17, 21} : Finset ℕ), a % (2 * d) ≠ d := by
      intro d hd hmod
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact S4 11 (by norm_num) (by norm_num) (by decide) ((by norm_num : 11 ∣ 2 ^ 5 + 1).trans (tpd hmod)) 131 h131 (by norm_num)
      · exact S4 5 Nat.prime_five (by norm_num) (by decide) ((by norm_num : 5 ∣ 2 ^ 6 + 1).trans (tpd hmod)) 389 h389 (by norm_num)
      · have hq : 43 ∈ P := S2 43 (by norm_num) (by norm_num) (by decide) ((by norm_num : 43 ∣ 2 ^ 7 + 1).trans (tpd hmod))
        have := S3 11 (by norm_num) (by norm_num) (by decide) 43 hq 131 h131 (by norm_num) (by norm_num); omega
      · have hq : 19 ∈ P := S2 19 (by norm_num) (by norm_num) (by decide) ((by norm_num : 19 ∣ 2 ^ 9 + 1).trans (tpd hmod))
        have := S3 5 Nat.prime_five (by norm_num) (by decide) 19 hq 389 h389 (by norm_num) (by norm_num); omega
      · exact S4 11 (by norm_num) (by norm_num) (by decide) ((by norm_num : 11 ∣ 2 ^ 15 + 1).trans (tpd hmod)) 131 h131 (by norm_num)
      · have hq : 43691 ∈ P := S2 43691 (by norm_num) (by norm_num) (by decide) ((by norm_num : 43691 ∣ 2 ^ 17 + 1).trans (tpd hmod))
        have := S3 11 (by norm_num) (by norm_num) (by decide) 43691 hq 131 h131 (by norm_num) (by norm_num); omega
      · have hq : 43 ∈ P := S2 43 (by norm_num) (by norm_num) (by decide) ((by norm_num : 43 ∣ 2 ^ 21 + 1).trans (tpd hmod))
        have := S3 11 (by norm_num) (by norm_num) (by decide) 43 hq 131 h131 (by norm_num) (by norm_num); omega
    have h11n : ∀ p ∈ ({5, 7, 11, 13, 17, 23, 31, 131, 389, 2851, 101917} : Finset ℕ), p ∣ n := by
      intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hPn _ (by assumption)
    exact (h2 n hn honly3 h2gen (Or.inr (Or.inr ⟨he19, h11n, h47_53_71, hd19⟩)) hbud).trans
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  · -- Odd e, 41 <= e -> H3
    have h3odd := kill_3_odd hP E
    exact (h3 n hn honly3 hodd he41 h3odd h2gen hbud).trans
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H1_R1
