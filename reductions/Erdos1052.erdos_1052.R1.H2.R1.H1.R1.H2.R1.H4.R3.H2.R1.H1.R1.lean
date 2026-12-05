import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R1

/-!
# Reduction of step H1 of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H2.R1` (one repeated odd prime z, 7 ≤ z < 2100, 5 | n, a = 2 mod 4)

As in the parent: 5 | n supplies the unique simple prime whose `p + 1` carries the factor 3, so no
second simple prime is 2 mod 3.  If an odd prime q divides a = padicValNat 2 n then, as a = 2 mod 4,
a = 2q * odd and 2^(2q) + 1 divides 2^a + 1; every odd prime factor of it other than z is a simple
prime of n.  For each of the 91 primes q < 1000 listed in H1/H2, an explicit prime c ≥ 2100
(so c ≠ z), c = 2 mod 3, divides 2^(2q) + 1; it would be a second simple prime 2 mod 3 supplying the
factor 3, a contradiction.  So none of these q divides a.  H1 (z = 7) and H2 (z ≠ 7) are the leaf
with these 91 exclusions added.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H2.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R3.H2.R1.H1
-- Credit: @usjpin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private theorem exclude {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (h7 : 7 ≤ z) (hzlt : z < 2100)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) (hf : 5 ∣ n)
    {d c : ℕ} (hc : c.Prime) (hlt : 2100 ≤ c)
    (h3c : c % 3 = 2) (hseed : c ∣ 2^d+1) :
    padicValNat 2 n % (2*d) ≠ d := by
  obtain ⟨hzn, hsimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  obtain ⟨hP, E⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩)
    (by omega) hsimple
  obtain ⟨_, mem, unique, clash, _, nosq, _, zclash⟩ := facts hP (prime_dvd_prime_pow hz) E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
  have inside {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (hd : p ∣ n) (hpz : p ≠ z) : p ∈ P := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr
      ⟨hp, hd, hn.2.ne'⟩⟩, by simpa using hpz⟩
  have h3 : 3 ∉ ({z} : Finset ℕ) := by simp; omega
  have h5 (h : 5 ∣ n) : 5 ∈ P := inside (by norm_num) (by decide) h (by omega)
  rw [← Nat.factorization_def n Nat.prime_two]
  intro he
  let m := n.factorization 2
  change m % (2*d) = d at he
  have hm : m = d * (2*(m/(2*d))+1) := by
    have H := Nat.mod_add_div m (2*d)
    rw [he] at H
    calc m = d + (2*d)*(m/(2*d)) := H.symm
         _ = _ := by ring
  have hodd : Odd (2*(m/(2*d))+1) := ⟨_, rfl⟩
  have hdiv := hodd.nat_add_dvd_pow_add_pow (2^d) 1
  simp only [one_pow, ← pow_mul] at hdiv
  have hcseed : c ∣ 2^m+1 := by
    conv_rhs => rw [hm]
    exact hseed.trans hdiv
  have hcm := mem c hc (by omega) (by simp; omega) hcseed
  have eq := unique 3 (by norm_num) (by decide) h3 c hcm 5 (h5 hf) (by omega) (by decide)
  omega

set_option maxHeartbeats 3000000 in
private theorem seeded {n z : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (h7 : 7 ≤ z) (hlt : z < 2100)
    (hs : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) (hf : 5 ∣ n)
    (ha : padicValNat 2 n % 4 = 2) :
    ∀ q ∈ ({43, 59, 61, 67, 103, 109, 127, 139, 163, 179, 181, 191, 193, 211, 223, 227, 233, 241, 251, 263, 269, 277, 281, 293, 307, 311, 313, 331, 337, 347, 349, 389, 397, 401, 409, 419, 421, 431, 449, 461, 467, 487, 491, 499, 503, 509, 521, 523, 541, 547, 563, 569, 571, 577, 599, 613, 617, 619, 631, 641, 647, 659, 673, 677, 691, 709, 727, 733, 739, 743, 761, 773, 787, 809, 811, 827, 839, 853, 859, 881, 883, 911, 919, 929, 937, 941, 947, 967, 971, 991, 997} : Finset ℕ), ¬ q ∣ padicValNat 2 n := by
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 86) (c := 500177) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 118) (c := 157649) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 122) (c := 3456749) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 134) (c := 15152453) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 206) (c := 41201) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 218) (c := 5669) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 254) (c := 18797) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 278) (c := 1408349) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 326) (c := 7807049) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 358) (c := 31815461) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 362) (c := 9413) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 382) (c := 3821) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 386) (c := 3089) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 422) (c := 95110361) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 446) (c := 11597) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 454) (c := 83132849) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 466) (c := 3108221) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 482) (c := 15594629) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 502) (c := 5021) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 526) (c := 731141) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 538) (c := 2153) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 554) (c := 98002601) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 562) (c := 91568909) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 586) (c := 5861) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 614) (c := 93329) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 622) (c := 6221) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 626) (c := 42569) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 662) (c := 589181) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 674) (c := 5393) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 694) (c := 2777) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 698) (c := 763613) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 778) (c := 17117) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 794) (c := 11117) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 802) (c := 3209) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 818) (c := 1856861) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 838) (c := 53633) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 842) (c := 31142213) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 862) (c := 91373) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 898) (c := 3593) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 922) (c := 14753) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 934) (c := 13453337) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 974) (c := 7793) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 982) (c := 3929) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 998) (c := 43913) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 1006) (c := 10061) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 1018) (c := 4073) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 1042) (c := 16673) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 1046) (c := 8369) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 1082) (c := 1281089) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 1094) (c := 67887077) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 1126) (c := 51797) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 1138) (c := 257189) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 1142) (c := 94600997) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 1154) (c := 2309) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 1198) (c := 4793) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 1226) (c := 17458241) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 1234) (c := 86381) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 1238) (c := 2477) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 1262) (c := 328121) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 1282) (c := 62248793) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 1294) (c := 9679121) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 1318) (c := 5273) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 1346) (c := 2693) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 1354) (c := 5417) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 1382) (c := 11057) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 1418) (c := 2837) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 1454) (c := 2909) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 1466) (c := 627449) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 1478) (c := 2957) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 1486) (c := 260683037) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 1522) (c := 1567661) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 1546) (c := 961613) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 1574) (c := 14121929) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 1618) (c := 6473) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 1622) (c := 5336381) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 1654) (c := 36389) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 1678) (c := 5564249) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 1706) (c := 3413) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 1718) (c := 18970157) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 1762) (c := 292493) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 1766) (c := 3533) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 1822) (c := 29153) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 1838) (c := 3677) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 1858) (c := 7433) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 1874) (c := 802073) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 1882) (c := 3383837) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 1894) (c := 189401) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 1934) (c := 328781) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 1942) (c := 19421) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 1982) (c := 27749) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)
  · rintro ⟨k, hk⟩
    exact exclude hn hz h7 hlt hs hf (d := 1994) (c := 3989) (by norm_num) (by decide) (by decide) (by decide +kernel) (by omega)

/-- Open part 1: the leaf with the 91 seeded exclusions q ∤ a, and z = 7. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 7 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    padicValNat 2 n % 6 ≠ 3 → (z ≠ 11 → padicValNat 2 n % 10 ≠ 5) →
    (z ≠ 11 → z ≠ 43 → padicValNat 2 n % 14 ≠ 7) → (z % 3 = 1 → padicValNat 2 n % 6 ≠ 5) →
    padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    (z ≠ 17 → padicValNat 2 n % 8 ≠ 4) → (z ≠ 11 → z ≠ 43 → z ≠ 257 → padicValNat 2 n % 16 ≠ 8) →
    (z ≠ 743 → padicValNat 2 n % 4096 ≠ 2048) →
    (∀ r ∈ ({4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    5 ∣ n → (¬ 3 ∣ 1 + z ^ n.factorization z) →
    padicValNat 2 n % 4 = 2 →
    (∀ d ∈ ({46, 62, 82, 94, 146, 194} : Finset ℕ), padicValNat 2 n % (2*d) ≠ d) →
    (∀ q ∈ ({43, 59, 61, 67, 103, 109, 127, 139, 163, 179, 181, 191, 193, 211, 223, 227, 233, 241, 251, 263, 269, 277, 281, 293, 307, 311, 313, 331, 337, 347, 349, 389, 397, 401, 409, 419, 421, 431, 449, 461, 467, 487, 491, 499, 503, 509, 521, 523, 541, 547, 563, 569, 571, 577, 599, 613, 617, 619, 631, 641, 647, 659, 673, 677, 691, 709, 727, 733, 739, 743, 761, 773, 787, 809, 811, 827, 839, 853, 859, 881, 883, 911, 919, 929, 937, 941, 947, 967, 971, 991, 997} : Finset ℕ), ¬ q ∣ padicValNat 2 n) →
    z = 7 →
    padicValNat 2 n ≤ A

/-- Open part 2: the leaf with the 91 seeded exclusions q ∤ a, and z ≠ 7. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 7 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    padicValNat 2 n % 6 ≠ 3 → (z ≠ 11 → padicValNat 2 n % 10 ≠ 5) →
    (z ≠ 11 → z ≠ 43 → padicValNat 2 n % 14 ≠ 7) → (z % 3 = 1 → padicValNat 2 n % 6 ≠ 5) →
    padicValNat 2 n % 20 ≠ 10 → (z ≠ 29 → padicValNat 2 n % 28 ≠ 14) →
    (z ≠ 17 → padicValNat 2 n % 8 ≠ 4) → (z ≠ 11 → z ≠ 43 → z ≠ 257 → padicValNat 2 n % 16 ≠ 8) →
    (z ≠ 743 → padicValNat 2 n % 4096 ≠ 2048) →
    (∀ r ∈ ({4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    5 ∣ n → (¬ 3 ∣ 1 + z ^ n.factorization z) →
    padicValNat 2 n % 4 = 2 →
    (∀ d ∈ ({46, 62, 82, 94, 146, 194} : Finset ℕ), padicValNat 2 n % (2*d) ≠ d) →
    (∀ q ∈ ({43, 59, 61, 67, 103, 109, 127, 139, 163, 179, 181, 191, 193, 211, 223, 227, 233, 241, 251, 263, 269, 277, 281, 293, 307, 311, 313, 331, 337, 347, 349, 389, 397, 401, 409, 419, 421, 431, 449, 461, 467, 487, 491, 499, 503, 509, 521, 523, 541, 547, 563, 569, 571, 577, 599, 613, 617, 619, 631, 641, 647, 659, 673, 677, 691, 709, 727, 733, 739, 743, 761, 773, 787, 809, 811, 827, 839, 853, 859, 881, 883, 911, 919, 929, 937, 941, 947, 967, 971, 991, 997} : Finset ℕ), ¬ q ∣ padicValNat 2 n) →
    z ≠ 7 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn z hz h7 hlt hs hzo hz7 h6 h10 h14 h65 h20 h28 h8 h16 h4096 hlevels hf h3 h42 hD
  have hX := seeded hn hz h7 hlt hs hf h42
  by_cases h7' : z = 7
  · exact le_trans (hA n hn z hz h7 hlt hs hzo hz7 h6 h10 h14 h65 h20 h28 h8 h16 h4096 hlevels hf h3 h42 hD hX h7') (le_max_left A B)
  · exact le_trans (hB n hn z hz h7 hlt hs hzo hz7 h6 h10 h14 h65 h20 h28 h8 h16 h4096 hlevels hf h3 h42 hD hX h7') (le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H2_R1_H1_R1
