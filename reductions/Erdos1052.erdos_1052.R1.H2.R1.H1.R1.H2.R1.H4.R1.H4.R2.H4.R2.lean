import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2
import Mathlib.NumberTheory.Multiplicity

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R2.H4.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R2.H4
-- Credit: @Nutcasey

/-!
# Exponent phases and sources of 17 in the branch without 5

Let `a = v₂(n)` and `e = v₁₇(n)`, with 17 the only repeated odd prime.
The two shifted powers force prime divisors into the simple-prime set.
Successor paths either supply 3 or 7 twice, contain a forbidden square,
or lead to the absent 5. These witnesses exclude 25 divisors of `a/4`
and 13 phases of `e`. In particular `256 ∣ e` and `17 ∤ a/4`.

Lifting the exponent gives exactly one copy of 17 from the binary seed.
The simple successors supply all `e - 1` other copies. If no simple
successor supplies two copies, at least 255 simple primes supply one.
Counting their dyadic costs together with those of the forced small primes
and using `a % 8 = 4` gives `e + 20 ≤ a`. The two remaining uniform-bound
hypotheses separate the single-copy and multiple-copy cases.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H4_R2

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one one_add_pow_dvd_of_odd_mul prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
  (simple_of_unique_repeated)

private def ordinary (n : ℕ) : Finset ℕ :=
  (n.primeFactors.erase 2).filter (fun p => ¬p ∈ ({17} : Finset ℕ))

private theorem ordinary_of_dvd {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (hp2 : p ≠ 2) (hp17 : p ≠ 17) (hd : p ∣ n) : p ∈ ordinary n :=
  mem_filter.mpr ⟨mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp,hd,hn⟩⟩,
    fun h => hp17 (mem_singleton.mp h)⟩

private theorem no_five {n : ℕ} (h5 : ¬ 5 ∣ n) : 5 ∉ ordinary n :=
  fun h => h5 (Nat.dvd_of_mem_primeFactors (mem_of_mem_erase (mem_filter.mp h).1))

private theorem base_balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hrep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) :
    2 ≤ n.factorization 17 ∧
    (∀ p ∈ ordinary n, p.Prime ∧ p ≠ 2) ∧
    (2 ^ n.factorization 2 + 1) * (1 + 17 ^ n.factorization 17) *
      (∏ p ∈ ordinary n, (p + 1)) =
      2 ^ (n.factorization 2 + 1) * 17 ^ n.factorization 17 * ∏ p ∈ ordinary n, p := by
  obtain ⟨h17, hs⟩ := simple_of_unique_repeated hn.2.ne' hrep
  refine ⟨(show Nat.Prime 17 by norm_num).pow_dvd_iff_le_factorization hn.2.ne'
    |>.mp ((hrep 17).mpr rfl).2.2, ?_⟩
  exact kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨by norm_num,h17,hn.2.ne'⟩)
    (by decide) hs

private theorem binary17_exact {a : ℕ} (ha : a % 8 = 4) (h17 : ¬17 ∣ a / 4) :
    (2 ^ a + 1).factorization 17 = 1 := by
  let : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  have ha' : a = 4 * (a / 4) := by omega
  have hodd : Odd (a / 4) := Nat.odd_iff.mpr (by omega)
  have hLTE := padicValNat.pow_add_pow (p := 17) (x := 16) (y := 1)
    (by decide) (by decide) (by decide) hodd
  rw [Nat.factorization_def _ (show Nat.Prime 17 by norm_num)]
  have hs : 16 ^ (a / 4) = 2 ^ a := by
    calc
      _ = (2 ^ 4) ^ (a / 4) := rfl
      _ = 2 ^ (4 * (a / 4)) := (pow_mul 2 4 (a / 4)).symm
      _ = 2 ^ a := congrArg (fun k : ℕ => 2 ^ k) ha'.symm
  rw [hs, one_pow, padicValNat.eq_zero_of_not_dvd h17] at hLTE
  exact hLTE.trans (by simp)

private theorem source17_ledger {a e : ℕ} {P : Finset ℕ}
    (h17 : 17 ∉ P) (hP : ∀ p ∈ P, p.Prime) (he : 0 < e)
    (hbinary : (2 ^ a + 1).factorization 17 = 1)
    (E : (2 ^ a + 1) * (1 + 17 ^ e) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 17 ^ e * ∏ p ∈ P, p) :
    e = 1 + ∑ p ∈ P, (p + 1).factorization 17 := by
  have h17p : Nat.Prime 17 := by norm_num
  have hcore : (1 + 17 ^ e).factorization 17 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    have hp : 17 ∣ 17 ^ e := dvd_pow_self _ he.ne'
    omega
  have hprod : (∏ p ∈ P, p).factorization 17 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    obtain ⟨q,hq,hd⟩ := h17p.prime.dvd_finsetProd_iff _ |>.mp h
    exact h17 ((Nat.prime_dvd_prime_iff_eq h17p (hP q hq)).mp hd ▸ hq)
  have hp0 : (∏ p ∈ P, p) ≠ 0 := (prod_pos fun p hp => (hP p hp).pos).ne'
  have hq0 : (∏ p ∈ P, (p + 1)) ≠ 0 := (prod_pos fun p _ => by omega).ne'
  have htwo : (2 ^ (a + 1)).factorization 17 = 0 := by
    rw [Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne (by decide : 17 ≠ 2)]
  have hseventeen : (17 ^ e).factorization 17 = e := by
    rw [h17p.factorization_pow, Finsupp.single_eq_same]
  have hv := congrArg (fun x : ℕ => x.factorization 17) E
  rw [Nat.factorization_mul (by positivity) hq0, Nat.factorization_mul (by positivity) hp0,
    Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_mul (by positivity : 2 ^ a + 1 ≠ 0) (by positivity),
    Nat.factorization_mul (by positivity : 2 ^ (a + 1) ≠ 0) (by positivity),
    Finsupp.add_apply, Finsupp.add_apply, hbinary, hcore, hprod, htwo, hseventeen,
    Nat.factorization_prod_apply (fun p _ => by omega)] at hv
  omega



private theorem numericSeed {b d q : ℕ} (h : (b : ZMod q) ^ d + 1 = 0) :
    q ∣ 1 + b ^ d := by
  apply (ZMod.natCast_eq_zero_iff _ q).mp
  push_cast
  simpa only [add_comm] using h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem modularRestrictions {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 17 ^ e) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 17 ^ e * ∏ p ∈ P, p)
    (ha : a % 8 = 4) (h5 : 5 ∉ P) (h11 : 11 ∈ P) (h13 : 13 ∈ P) :
    (∀ d ∈ [3, 5, 7, 11, 13, 17, 19, 29, 31, 41, 47, 49, 53, 59, 61, 67, 71, 79, 83, 97, 103, 107, 109, 113, 127], ¬d ∣ a / 4) ∧
    (∀ d ∈ [64, 128, 1280, 2560, 3072, 3328, 4096, 5120, 5632, 5888, 6656, 7168, 8192], e % (2 * d) ≠ d) := by
  obtain ⟨hnext, hbin, hunique, _, _, hsq, hcore, _⟩ :=
    facts hP (prime_dvd_prime_pow (show Nat.Prime 17 by norm_num)) E
  have no3 {q : ℕ} (hne : q ≠ 11) (hd : 3 ∣ q + 1) : q ∉ P := fun hq =>
    hne (hunique 3 (by norm_num) (by decide) (by decide) q hq 11 h11 hd (by decide))
  have no7 {q : ℕ} (hne : q ≠ 13) (hd : 7 ∣ q + 1) : q ∉ P := fun hq =>
    hne (hunique 7 (by norm_num) (by decide) (by decide) q hq 13 h13 hd (by decide))
  have noSquare {q r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hr17 : r ≠ 17)
      (hd : r * r ∣ q + 1) : q ∉ P := fun hq =>
    hsq r hr hr2 (fun h => hr17 (mem_singleton.mp h)) q hq hd
  have noPredecessor {q r : ℕ} (hr : r.Prime) (hr2 : r ≠ 2) (hr17 : r ≠ 17)
      (hd : r ∣ q + 1) (hout : r ∉ P) : q ∉ P := fun hq =>
    hout (hnext r hr hr2 (fun h => hr17 (mem_singleton.mp h)) q hq hd)
  have banBinary {d q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq17 : q ≠ 17)
      (ht : q ∣ 1 + 2 ^ (4 * d)) (hout : q ∉ P) (hp : a % (2 * (4 * d)) = 4 * d) : False :=
    hout (hbin q hq hq2 (fun h => hq17 (mem_singleton.mp h))
      (by simpa only [add_comm] using ht.trans (one_add_pow_dvd_of_odd_mul (z := 2) hp)))
  have banRepeated {d q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq17 : q ≠ 17)
      (ht : q ∣ 1 + 17 ^ d) (hout : q ∉ P) (hp : e % (2 * d) = d) : False :=
    hout (hcore q hq hq2 (fun h => hq17 (mem_singleton.mp h))
      (ht.trans (one_add_pow_dvd_of_odd_mul (z := 17) hp)))
  constructor
  · intro d hd hdiv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact banBinary (d := 3) (q := 241) (by norm_num) (by decide) (by decide)
        (numericSeed (by reduce_mod_char)) (noSquare (q := 241) (r := 11) (by norm_num) (by decide) (by decide) (by decide)) (by omega)
    · exact banBinary (d := 5) (q := 61681) (by norm_num) (by decide) (by decide)
        (numericSeed (by reduce_mod_char)) (noPredecessor (q := 61681) (r := 30841) (by norm_num) (by decide) (by decide) (by decide) (no7 (q := 30841) (by decide) (by decide))) (by omega)
    · exact banBinary (d := 7) (q := 15790321) (by norm_num) (by decide) (by decide)
        (numericSeed (by reduce_mod_char)) (noPredecessor (q := 15790321) (r := 1361) (by norm_num) (by decide) (by decide) (by decide) (no3 (q := 1361) (by decide) (by decide))) (by omega)
    · exact banBinary (d := 11) (q := 353) (by norm_num) (by decide) (by decide)
        (numericSeed (by reduce_mod_char)) (no3 (q := 353) (by decide) (by decide)) (by omega)
    · exact banBinary (d := 13) (q := 858001) (by norm_num) (by decide) (by decide)
        (numericSeed (by reduce_mod_char)) (noPredecessor (q := 858001) (r := 19) (by norm_num) (by decide) (by decide) (by decide) (noPredecessor (q := 19) (r := 5) (by norm_num) (by decide) (by decide) (by decide) h5)) (by omega)
    · exact banBinary (d := 17) (q := 354689) (by norm_num) (by decide) (by decide)
        (numericSeed (by reduce_mod_char)) (no3 (q := 354689) (by decide) (by decide)) (by omega)
    · exact banBinary (d := 19) (q := 1217) (by norm_num) (by decide) (by decide)
        (numericSeed (by reduce_mod_char)) (no3 (q := 1217) (by decide) (by decide)) (by omega)
    · exact banBinary (d := 29) (q := 59393) (by norm_num) (by decide) (by decide)
        (numericSeed (by reduce_mod_char)) (no3 (q := 59393) (by decide) (by decide)) (by omega)
    · exact banBinary (d := 31) (q := 290657) (by norm_num) (by decide) (by decide)
        (numericSeed (by reduce_mod_char)) (no3 (q := 290657) (by decide) (by decide)) (by omega)
    · exact banBinary (d := 41) (q := 13121) (by norm_num) (by decide) (by decide)
        (numericSeed (by reduce_mod_char)) (no3 (q := 13121) (by decide) (by decide)) (by omega)
    · exact banBinary (d := 47) (q := 1198107457) (by norm_num) (by decide) (by decide)
        (numericSeed (by reduce_mod_char)) (noPredecessor (q := 1198107457) (r := 599053729) (by norm_num) (by decide) (by decide) (by decide) (noPredecessor (q := 599053729) (r := 5) (by norm_num) (by decide) (by decide) (by decide) h5)) (by omega)
    · exact banBinary (d := 49) (q := 7057) (by norm_num) (by decide) (by decide)
        (numericSeed (by reduce_mod_char)) (noPredecessor (q := 7057) (r := 3529) (by norm_num) (by decide) (by decide) (by decide) (noPredecessor (q := 3529) (r := 5) (by norm_num) (by decide) (by decide) (by decide) h5)) (by omega)
    · exact banBinary (d := 53) (q := 1692645313) (by norm_num) (by decide) (by decide)
        (numericSeed (by reduce_mod_char)) (noPredecessor (q := 1692645313) (r := 846322657) (by norm_num) (by decide) (by decide) (by decide) (noPredecessor (q := 846322657) (r := 423161329) (by norm_num) (by decide) (by decide) (by decide) (noPredecessor (q := 423161329) (r := 5) (by norm_num) (by decide) (by decide) (by decide) h5))) (by omega)
    · exact banBinary (d := 59) (q := 1889) (by norm_num) (by decide) (by decide)
        (numericSeed (by reduce_mod_char)) (no3 (q := 1889) (by decide) (by decide)) (by omega)
    · exact banBinary (d := 61) (q := 977) (by norm_num) (by decide) (by decide)
        (numericSeed (by reduce_mod_char)) (no3 (q := 977) (by decide) (by decide)) (by omega)
    · exact banBinary (d := 67) (q := 75041) (by norm_num) (by decide) (by decide)
        (numericSeed (by reduce_mod_char)) (no3 (q := 75041) (by decide) (by decide)) (by omega)
    · exact banBinary (d := 71) (q := 2273) (by norm_num) (by decide) (by decide)
        (numericSeed (by reduce_mod_char)) (no3 (q := 2273) (by decide) (by decide)) (by omega)
    · exact banBinary (d := 79) (q := 504337) (by norm_num) (by decide) (by decide)
        (numericSeed (by reduce_mod_char)) (noPredecessor (q := 504337) (r := 252169) (by norm_num) (by decide) (by decide) (by decide) (noPredecessor (q := 252169) (r := 5) (by norm_num) (by decide) (by decide) (by decide) h5)) (by omega)
    · exact banBinary (d := 83) (q := 11953) (by norm_num) (by decide) (by decide)
        (numericSeed (by reduce_mod_char)) (noPredecessor (q := 11953) (r := 139) (by norm_num) (by decide) (by decide) (by decide) (noPredecessor (q := 139) (r := 5) (by norm_num) (by decide) (by decide) (by decide) h5)) (by omega)
    · exact banBinary (d := 97) (q := 25507121) (by norm_num) (by decide) (by decide)
        (numericSeed (by reduce_mod_char)) (no3 (q := 25507121) (by decide) (by decide)) (by omega)
    · exact banBinary (d := 103) (q := 454849) (by norm_num) (by decide) (by decide)
        (numericSeed (by reduce_mod_char)) (noSquare (q := 454849) (r := 5) (by norm_num) (by decide) (by decide) (by decide)) (by omega)
    · exact banBinary (d := 107) (q := 4209809) (by norm_num) (by decide) (by decide)
        (numericSeed (by reduce_mod_char)) (no3 (q := 4209809) (by decide) (by decide)) (by omega)
    · exact banBinary (d := 109) (q := 598193) (by norm_num) (by decide) (by decide)
        (numericSeed (by reduce_mod_char)) (no3 (q := 598193) (by decide) (by decide)) (by omega)
    · exact banBinary (d := 113) (q := 9041) (by norm_num) (by decide) (by decide)
        (numericSeed (by reduce_mod_char)) (no3 (q := 9041) (by decide) (by decide)) (by omega)
    · exact banBinary (d := 127) (q := 3108961) (by norm_num) (by decide) (by decide)
        (numericSeed (by reduce_mod_char)) (noPredecessor (q := 3108961) (r := 37) (by norm_num) (by decide) (by decide) (by decide) (noPredecessor (q := 37) (r := 19) (by norm_num) (by decide) (by decide) (by decide) (noPredecessor (q := 19) (r := 5) (by norm_num) (by decide) (by decide) (by decide) h5))) (by omega)
  · intro d hd hphase
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact banRepeated (d := 64) (q := 769) (by norm_num) (by decide) (by decide)
        (numericSeed (by reduce_mod_char)) (noPredecessor (q := 769) (r := 5) (by norm_num) (by decide) (by decide) (by decide) h5) hphase
    · exact banRepeated (d := 128) (q := 3329) (by norm_num) (by decide) (by decide)
        (numericSeed (by reduce_mod_char)) (no3 (q := 3329) (by decide) (by decide)) hphase
    · exact banRepeated (d := 1280) (q := 23041) (by norm_num) (by decide) (by decide)
        (numericSeed (by reduce_mod_char)) (noPredecessor (q := 23041) (r := 41) (by norm_num) (by decide) (by decide) (by decide) (no3 (q := 41) (by decide) (by decide))) hphase
    · exact banRepeated (d := 2560) (q := 15361) (by norm_num) (by decide) (by decide)
        (numericSeed (by reduce_mod_char)) (noPredecessor (q := 15361) (r := 7681) (by norm_num) (by decide) (by decide) (by decide) (noPredecessor (q := 7681) (r := 23) (by norm_num) (by decide) (by decide) (by decide) (no3 (q := 23) (by decide) (by decide)))) hphase
    · exact banRepeated (d := 3072) (q := 12289) (by norm_num) (by decide) (by decide)
        (numericSeed (by reduce_mod_char)) (noPredecessor (q := 12289) (r := 5) (by norm_num) (by decide) (by decide) (by decide) h5) hphase
    · exact banRepeated (d := 3328) (q := 39937) (by norm_num) (by decide) (by decide)
        (numericSeed (by reduce_mod_char)) (noPredecessor (q := 39937) (r := 19) (by norm_num) (by decide) (by decide) (by decide) (noPredecessor (q := 19) (r := 5) (by norm_num) (by decide) (by decide) (by decide) h5)) hphase
    · exact banRepeated (d := 4096) (q := 4169729) (by norm_num) (by decide) (by decide)
        (numericSeed (by reduce_mod_char)) (no3 (q := 4169729) (by decide) (by decide)) hphase
    · exact banRepeated (d := 5120) (q := 778241) (by norm_num) (by decide) (by decide)
        (numericSeed (by reduce_mod_char)) (no3 (q := 778241) (by decide) (by decide)) hphase
    · exact banRepeated (d := 5632) (q := 101377) (by norm_num) (by decide) (by decide)
        (numericSeed (by reduce_mod_char)) (noPredecessor (q := 101377) (r := 173) (by norm_num) (by decide) (by decide) (by decide) (no3 (q := 173) (by decide) (by decide))) hphase
    · exact banRepeated (d := 5888) (q := 176641) (by norm_num) (by decide) (by decide)
        (numericSeed (by reduce_mod_char)) (noPredecessor (q := 176641) (r := 88321) (by norm_num) (by decide) (by decide) (by decide) (noPredecessor (q := 88321) (r := 79) (by norm_num) (by decide) (by decide) (by decide) (noPredecessor (q := 79) (r := 5) (by norm_num) (by decide) (by decide) (by decide) h5))) hphase
    · exact banRepeated (d := 6656) (q := 1051649) (by norm_num) (by decide) (by decide)
        (numericSeed (by reduce_mod_char)) (no3 (q := 1051649) (by decide) (by decide)) hphase
    · exact banRepeated (d := 7168) (q := 329729) (by norm_num) (by decide) (by decide)
        (numericSeed (by reduce_mod_char)) (no3 (q := 329729) (by decide) (by decide)) hphase
    · exact banRepeated (d := 8192) (q := 65537) (by norm_num) (by decide) (by decide)
        (numericSeed (by reduce_mod_char)) (no3 (q := 65537) (by decide) (by decide)) hphase

private theorem phase256 {e : ℕ} (he : e % 64 = 0)
    (h64 : e % (2 * 64) ≠ 64) (h128 : e % (2 * 128) ≠ 128) : e % 256 = 0 := by
  omega

private theorem single_copy_count {P : Finset ℕ}
    (hsingle : ∀ p ∈ P, ¬17 ^ 2 ∣ p + 1) :
    (∑ p ∈ P, (p + 1).factorization 17) = (P.filter (fun p => 17 ∣ p + 1)).card := by
  have hp17 : Nat.Prime 17 := by norm_num
  have hpoint : ∀ p ∈ P, (p + 1).factorization 17 = if 17 ∣ p + 1 then 1 else 0 := by
    intro p hp
    split_ifs with h
    · have h1 := (hp17.dvd_iff_one_le_factorization (by omega : p + 1 ≠ 0)).mp h
      have h2 : ¬2 ≤ (p + 1).factorization 17 :=
        fun h2 => hsingle p hp ((hp17.pow_dvd_iff_le_factorization (by omega)).mpr h2)
      omega
    · exact Nat.factorization_eq_zero_of_not_dvd h
  rw [sum_congr rfl hpoint, ← Finset.sum_filter]
  simp

private theorem single_copy_gap {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 17 ^ e) * (∏ p ∈ P, (p + 1)) =
      2 ^ (a + 1) * 17 ^ e * ∏ p ∈ P, p)
    (ha : a % 8 = 4) (he : e % 256 = 0)
    (hsmall : ({3, 7, 11, 13, 31} : Finset ℕ) ⊆ P)
    (hpairs : (43 ∈ P ∧ 61 ∈ P) ∨ (43 ∈ P ∧ 67 ∈ P) ∨ (61 ∈ P ∧ 67 ∈ P))
    (hledger : e = 1 + ∑ p ∈ P, (p + 1).factorization 17)
    (hsingle : ∀ p ∈ P, ¬17 ^ 2 ∣ p + 1) : e + 20 ≤ a := by
  let w (p : ℕ) := (p + 1).factorization 2 - if 17 ∣ p + 1 then 1 else 0
  have hodd (p : ℕ) (hp : p ∈ P) : Odd p := (hP p hp).1.odd_of_ne_two (hP p hp).2
  have htwo (p : ℕ) (hp : p ∈ P) : 1 ≤ (p + 1).factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp ((hodd p hp).add_odd odd_one).two_dvd
  have hsplit : (∑ p ∈ P, (p + 1).factorization 2) =
      (P.filter (fun p => 17 ∣ p + 1)).card + ∑ p ∈ P, w p := by
    calc
      _ = ∑ p ∈ P, ((if 17 ∣ p + 1 then 1 else 0) + w p) := by
        refine sum_congr rfl fun p hp => ?_
        dsimp [w]
        split <;> have h := htwo p hp <;> omega
      _ = _ := by rw [sum_add_distrib, ← Finset.sum_filter]; simp
  have weight_floor {p k : ℕ} (h : 2 ^ (k + if 17 ∣ p + 1 then 1 else 0) ∣ p + 1) :
      k ≤ w p := by
    have hval := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : p + 1 ≠ 0)).mp h
    dsimp [w]
    omega
  have h3 := weight_floor (p := 3) (k := 2) (by decide)
  have h7 := weight_floor (p := 7) (k := 3) (by decide)
  have h11 := weight_floor (p := 11) (k := 2) (by decide)
  have h13 := weight_floor (p := 13) (k := 1) (by decide)
  have h31 := weight_floor (p := 31) (k := 5) (by decide)
  have h43 := weight_floor (p := 43) (k := 2) (by decide)
  have h61 := weight_floor (p := 61) (k := 1) (by decide)
  have h67 := weight_floor (p := 67) (k := 1) (by decide)
  have hW : 15 ≤ ∑ p ∈ P, w p := by
    rcases hpairs with ⟨hp,hq⟩ | ⟨hp,hq⟩ | ⟨hp,hq⟩
    · have hsub : ({43,61,3,7,11,13,31} : Finset ℕ) ⊆ P :=
        insert_subset hp (insert_subset hq hsmall)
      refine le_trans ?_ (sum_le_sum_of_subset hsub : ∑ p ∈ _, w p ≤ ∑ p ∈ P, w p)
      norm_num [Finset.sum_insert, Finset.sum_singleton]
      omega
    · have hsub : ({43,67,3,7,11,13,31} : Finset ℕ) ⊆ P :=
        insert_subset hp (insert_subset hq hsmall)
      refine le_trans ?_ (sum_le_sum_of_subset hsub : ∑ p ∈ _, w p ≤ ∑ p ∈ P, w p)
      norm_num [Finset.sum_insert, Finset.sum_singleton]
      omega
    · have hsub : ({61,67,3,7,11,13,31} : Finset ℕ) ⊆ P :=
        insert_subset hp (insert_subset hq hsmall)
      refine le_trans ?_ (sum_le_sum_of_subset hsub : ∑ p ∈ _, w p ≤ ∑ p ∈ P, w p)
      norm_num [Finset.sum_insert, Finset.sum_singleton]
      omega
  have hp0 : (∏ p ∈ P, p) ≠ 0 := (prod_pos fun p hp => (hP p hp).1.pos).ne'
  have hq0 : (∏ p ∈ P, (p + 1)) ≠ 0 := (prod_pos fun p _ => by omega).ne'
  have hprod : (∏ p ∈ P, p).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    obtain ⟨p,hp,hd⟩ := Nat.prime_two.prime.dvd_finsetProd_iff _ |>.mp h
    exact (hodd p hp).not_two_dvd_nat hd
  have h17odd : Odd (17 ^ e) := (by decide : Odd 17).pow
  have hc17 : (17 ^ e).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd h17odd.not_two_dvd_nat
  have hcorepos : 1 ≤ (1 + 17 ^ e).factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp
       (odd_one.add_odd h17odd).two_dvd
  have hv := congrArg (fun x : ℕ => x.factorization 2) E
  rw [Nat.factorization_mul (by positivity) hq0, Nat.factorization_mul (by positivity) hp0,
    Finsupp.add_apply, Finsupp.add_apply,
    Nat.factorization_mul (by positivity : 2 ^ a + 1 ≠ 0) (by positivity),
    Nat.factorization_mul (by positivity : 2 ^ (a + 1) ≠ 0) (by positivity),
    Finsupp.add_apply, Finsupp.add_apply, hprod, hc17, Nat.prime_two.factorization_pow,
    Finsupp.single_eq_same, Nat.factorization_prod_apply (fun p _ => by omega),
    hsplit] at hv
  rw [single_copy_count hsingle] at hledger
  omega

/-- Uniform bound when the simple successors contribute at most one copy of 17 each. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    let a := n.factorization 2
    let e := n.factorization 17
    let P := (n.primeFactors.erase 2).filter (fun p => p ≠ 17)
    a % 8 = 4 → ¬ 5 ∣ n →
    (∀ q ∈ ({3, 7, 11, 13, 31} : Finset ℕ), q ∣ n) →
    ((43 ∣ n ∧ 61 ∣ n) ∨ (43 ∣ n ∧ 67 ∣ n) ∨ (61 ∣ n ∧ 67 ∣ n)) →
    e % 256 = 0 → 256 ≤ e →
    (∀ d ∈ [3, 5, 7, 11, 13, 17, 19, 29, 31, 41, 47, 49, 53, 59, 61, 67, 71, 79, 83, 97, 103, 107, 109, 113, 127], ¬d ∣ a / 4) →
    (∀ d ∈ [64, 128, 1280, 2560, 3072, 3328, 4096, 5120, 5632, 5888, 6656, 7168, 8192], e % (2 * d) ≠ d) →
    e = 1 + (∑ p ∈ P, (p + 1).factorization 17) →
    (∀ p ∈ P, ¬ 17 ^ 2 ∣ p + 1) →
    255 ≤ (P.filter (fun p => 17 ∣ p + 1)).card → e + 20 ≤ a →
    padicValNat 2 n ≤ A

/-- Uniform bound when a simple successor supplies at least two copies of 17. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    let a := n.factorization 2
    let e := n.factorization 17
    let P := (n.primeFactors.erase 2).filter (fun p => p ≠ 17)
    a % 8 = 4 → ¬ 5 ∣ n →
    (∀ q ∈ ({3, 7, 11, 13, 31} : Finset ℕ), q ∣ n) →
    ((43 ∣ n ∧ 61 ∣ n) ∨ (43 ∣ n ∧ 67 ∣ n) ∨ (61 ∣ n ∧ 67 ∣ n)) →
    e % 256 = 0 → 256 ≤ e →
    (∀ d ∈ [3, 5, 7, 11, 13, 17, 19, 29, 31, 41, 47, 49, 53, 59, 61, 67, 71, 79, 83, 97, 103, 107, 109, 113, 127], ¬d ∣ a / 4) →
    (∀ d ∈ [64, 128, 1280, 2560, 3072, 3328, 4096, 5120, 5632, 5888, 6656, 7168, 8192], e % (2 * d) ≠ d) →
    e = 1 + (∑ p ∈ P, (p + 1).factorization 17) →
    (∃ p ∈ P, 17 ^ 2 ∣ p + 1) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2.H4 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, fun n hn hrep h64 hphase h5 hforced hpairs => ?_⟩
  let a := n.factorization 2
  let e := n.factorization 17
  let P := ordinary n
  have ha : a % 8 = 4 := by simpa only [a, Nat.factorization_def _ Nat.prime_two] using hphase
  obtain ⟨he, hP, E⟩ := base_balance hn hrep
  have hsmall : ({3, 7, 11, 13, 31} : Finset ℕ) ⊆ P := by
    intro q hq
    have hd := hforced q hq
    simp only [mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl <;>
      exact ordinary_of_dvd hn.2.ne' (by norm_num) (by decide) (by decide) hd
  have posPair : (43 ∈ P ∧ 61 ∈ P) ∨ (43 ∈ P ∧ 67 ∈ P) ∨ (61 ∈ P ∧ 67 ∈ P) := by
    have p43 : 43 ∣ n → 43 ∈ P := ordinary_of_dvd hn.2.ne' (by norm_num) (by decide) (by decide)
    have p61 : 61 ∣ n → 61 ∈ P := ordinary_of_dvd hn.2.ne' (by norm_num) (by decide) (by decide)
    have p67 : 67 ∣ n → 67 ∈ P := ordinary_of_dvd hn.2.ne' (by norm_num) (by decide) (by decide)
    rcases hpairs with ⟨h43,h61⟩ | ⟨h43,h67⟩ | ⟨h61,h67⟩
    · exact Or.inl ⟨p43 h43,p61 h61⟩
    · exact Or.inr (Or.inl ⟨p43 h43,p67 h67⟩)
    · exact Or.inr (Or.inr ⟨p61 h61,p67 h67⟩)
  obtain ⟨binary, repeated⟩ := modularRestrictions hP E ha (no_five h5)
    (hsmall (by decide : 11 ∈ ({3, 7, 11, 13, 31} : Finset ℕ)))
    (hsmall (by decide : 13 ∈ ({3, 7, 11, 13, 31} : Finset ℕ)))
  have h256 : e % 256 = 0 := phase256 h64 (repeated 64 (by decide)) (repeated 128 (by decide))
  have he' : 256 ≤ e := by change 2 ≤ e at he; omega
  have h17 : 17 ∉ P := fun h => (mem_filter.mp h).2 (by simp)
  have ledger := source17_ledger h17 (fun p hp => (hP p hp).1)
    (by change 2 ≤ e at he; exact lt_of_lt_of_le (by decide : 0 < 2) he)
    (binary17_exact ha (binary 17 (by decide))) E
  have hsame : P = (n.primeFactors.erase 2).filter (fun p => p ≠ 17) := by
    ext p
    simp [P, ordinary]
  by_cases hsingle : ∀ p ∈ P, ¬ 17 ^ 2 ∣ p + 1
  · have hgap := single_copy_gap hP E ha h256 hsmall posPair ledger hsingle
    have hcount : 255 ≤ (P.filter (fun p => 17 ∣ p + 1)).card := by
      rw [single_copy_count hsingle] at ledger
      omega
    rw [hsame] at ledger hsingle hcount
    exact (hA n hn hrep ha h5 hforced hpairs h256 he' binary repeated ledger
      hsingle hcount hgap).trans (le_max_left _ _)
  · have hdouble : ∃ p ∈ P, 17 ^ 2 ∣ p + 1 := by push Not at hsingle; exact hsingle
    rw [hsame] at ledger hdouble
    exact (hB n hn hrep ha h5 hforced hpairs h256 he' binary repeated ledger hdouble).trans
      (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H4_R2
