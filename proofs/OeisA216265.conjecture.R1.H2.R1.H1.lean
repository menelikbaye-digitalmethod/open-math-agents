import OMAReductions.R_OeisA216265_conjecture_R1_H2_R1
import Mathlib.NumberTheory.LucasPrimality

/-! # Certified primes below cubes 2001 through 2048

Credit: @SaveEnergy. The modular exponentiation and Lucas certificate lemmas below are adapted
from the merged A216265 finite-block proof by @Dolcruz, which credits
@zarnab222-dev for modular exponentiation. The witnesses and certificates
for indices 2001 through 2048 are new. -/
namespace CubeIntervalWitnesses

def powAux (q : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | f+1, b, e, acc =>
    if e = 0 then acc
    else powAux q f (b*b % q) (e/2) (if e % 2 = 1 then acc*b % q else acc)

theorem powAux_spec (q : ℕ) :
    ∀ f b e acc, e < 2^f → powAux q f b e acc % q = acc * b^e % q := by
  intro f
  induction f with
  | zero =>
    intro b e acc he
    have : e = 0 := by simpa using he
    subst this
    simp [powAux]
  | succ f ih =>
    intro b e acc he
    unfold powAux
    by_cases h0 : e = 0
    · simp [h0]
    · rw [if_neg h0, ih _ _ _ (by rw [pow_succ] at he; omega)]
      change _ ≡ _ [MOD q]
      have hb : (b*b % q)^(e/2) ≡ b^(2*(e/2)) [MOD q] := by
        rw [pow_mul, pow_two]
        exact (Nat.mod_modEq _ _).pow _
      by_cases h1 : e % 2 = 1
      · rw [if_pos h1]
        have he2 : e = 2*(e/2) + 1 := by omega
        calc acc*b % q * (b*b % q)^(e/2) ≡ acc*b * b^(2*(e/2)) [MOD q] :=
              (Nat.mod_modEq _ _).mul hb
          _ = acc * b^(2*(e/2)+1) := by ring
          _ = acc * b^e := by rw [← he2]
      · rw [if_neg h1]
        have he2 : e = 2*(e/2) := by omega
        calc acc * (b*b % q)^(e/2) ≡ acc * b^(2*(e/2)) [MOD q] := (Nat.ModEq.refl _).mul hb
          _ = acc * b^e := by rw [← he2]

def powMod (a e q : ℕ) : ℕ := powAux q 64 a e 1 % q

theorem powMod_eq {a e q : ℕ} (he : e < 2^64) : powMod a e q = a^e % q := by
  rw [powMod, powAux_spec q 64 a e 1 he, one_mul]

theorem powMod_eq_one_iff {a e q : ℕ} (hq : 1 < q) (he : e < 2^64) :
    powMod a e q = 1 ↔ ((a : ℕ) : ZMod q)^e = 1 := by
  rw [powMod_eq he, ← Nat.cast_pow, ← Nat.cast_one (R := ZMod q), ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt hq]

theorem certificate (q g : ℕ) (ps : List ℕ) (hs : ∀ p ∈ ps, Nat.Prime p)
    (hq : 1 < q) (hbound : q < 2^64) (cover : ps.prod^64 % (q-1) = 0)
    (full : powMod g (q-1) q = 1)
    (parts : ps.all (fun p => decide (powMod g ((q-1)/p) q ≠ 1)) = true) : q.Prime := by
  have hb : q - 1 < 2^64 := by omega
  apply lucas_primality q (g : ZMod q) ((powMod_eq_one_iff hq hb).mp full)
  intro p hp hd heq
  have hd' : p ∣ ps.prod := hp.dvd_of_dvd_pow (hd.trans (Nat.dvd_of_mod_eq_zero cover))
  obtain ⟨r, hr, hpr⟩ := (Prime.dvd_prod_iff hp.prime).mp hd'
  have eq := (Nat.prime_dvd_prime_iff_eq hp (hs _ hr)).mp hpr
  subst r
  have hne := of_decide_eq_true ((List.all_eq_true.mp parts) p hr)
  exact hne ((powMod_eq_one_iff hq (lt_of_le_of_lt (Nat.div_le_self _ _) hb)).mpr heq)

theorem witness (n p g : ℕ) (ps : List ℕ)
    (bounds : n^3 - n < p ∧ p ≤ n^3)
    (checks : 1 < p ∧ p < 2^64 ∧ ps.prod^64 % (p-1) = 0 ∧
      powMod g (p-1) p = 1 ∧ ps.all (fun r => decide r.Prime) = true ∧
      ps.all (fun r => decide (powMod g ((p-1)/r) p ≠ 1)) = true) :
    ∃ r : ℕ, r.Prime ∧ n^3 - n < r ∧ r ≤ n^3 := by
  obtain ⟨lo,cap,cover,full,primes,parts⟩ := checks
  exact ⟨p, certificate p g ps (fun r hr =>
    of_decide_eq_true (List.all_eq_true.mp primes r hr)) lo cap cover full parts, bounds⟩

end CubeIntervalWitnesses

set_option maxHeartbeats 600000 in
theorem OMA.solution : OMA.R_OeisA216265_conjecture_R1_H2_R1.H1 := by
  intro n lo hi
  interval_cases n
  · exact CubeIntervalWitnesses.witness 2001 8012005753 5 [2, 3, 17, 37, 269, 1973] (by decide) (by decide +kernel)
  · exact CubeIntervalWitnesses.witness 2002 8024023837 5 [2, 3, 19, 59, 191, 347] (by decide) (by decide +kernel)
  · exact CubeIntervalWitnesses.witness 2003 8036052971 2 [2, 5, 11, 89, 751, 1093] (by decide) (by decide +kernel)
  · exact CubeIntervalWitnesses.witness 2004 8048094539 7 [2, 11, 47, 59, 67, 179] (by decide) (by decide +kernel)
  · exact CubeIntervalWitnesses.witness 2005 8060149751 11 [2, 5, 271, 439] (by decide) (by decide +kernel)
  · exact CubeIntervalWitnesses.witness 2006 8072216023 3 [2, 3, 13, 23, 43, 269, 389] (by decide) (by decide +kernel)
  · exact CubeIntervalWitnesses.witness 2007 8084293099 2 [2, 3, 7, 139, 1013, 1367] (by decide) (by decide +kernel)
  · exact CubeIntervalWitnesses.witness 2008 8096383817 3 [2, 19, 41, 101, 677] (by decide) (by decide +kernel)
  · exact CubeIntervalWitnesses.witness 2009 8108486093 2 [2, 7, 43, 647, 1487] (by decide) (by decide +kernel)
  · exact CubeIntervalWitnesses.witness 2010 8120600993 3 [2, 7, 97, 251, 1489] (by decide) (by decide +kernel)
  · exact CubeIntervalWitnesses.witness 2011 8132726599 3 [2, 3, 19, 223, 233, 1373] (by decide) (by decide +kernel)
  · exact CubeIntervalWitnesses.witness 2012 8144865601 7 [2, 3, 5, 31, 127, 431] (by decide) (by decide +kernel)
  · exact CubeIntervalWitnesses.witness 2013 8157015521 3 [2, 5, 163, 257, 1217] (by decide) (by decide +kernel)
  · exact CubeIntervalWitnesses.witness 2014 8169178697 6 [2, 7, 239, 467, 1307] (by decide) (by decide +kernel)
  · exact CubeIntervalWitnesses.witness 2015 8181353237 2 [2, 7, 59, 73, 179, 379] (by decide) (by decide +kernel)
  · exact CubeIntervalWitnesses.witness 2016 8193539663 5 [2, 7, 11, 43, 769, 1609] (by decide) (by decide +kernel)
  · exact CubeIntervalWitnesses.witness 2017 8205737731 7 [2, 3, 5, 43, 83, 173, 443] (by decide) (by decide +kernel)
  · exact CubeIntervalWitnesses.witness 2018 8217948961 11 [2, 3, 5, 13, 71, 229] (by decide) (by decide +kernel)
  · exact CubeIntervalWitnesses.witness 2019 8230172329 19 [2, 3, 7, 17, 613, 1567] (by decide) (by decide +kernel)
  · exact CubeIntervalWitnesses.witness 2020 8242407781 6 [2, 3, 5, 109, 1039, 1213] (by decide) (by decide +kernel)
  · exact CubeIntervalWitnesses.witness 2021 8254653973 5 [2, 3, 37, 71, 401, 653] (by decide) (by decide +kernel)
  · exact CubeIntervalWitnesses.witness 2022 8266913887 3 [2, 3, 7, 11, 41, 607, 719] (by decide) (by decide +kernel)
  · exact CubeIntervalWitnesses.witness 2023 8279185939 3 [2, 3, 23, 73, 79, 101, 103] (by decide) (by decide +kernel)
  · exact CubeIntervalWitnesses.witness 2024 8291469649 13 [2, 3, 7, 11, 73, 79, 389] (by decide) (by decide +kernel)
  · exact CubeIntervalWitnesses.witness 2025 8303764897 15 [2, 3, 7, 211, 241] (by decide) (by decide +kernel)
  · exact CubeIntervalWitnesses.witness 2026 8316073201 11 [2, 3, 5, 23, 367, 821] (by decide) (by decide +kernel)
  · exact CubeIntervalWitnesses.witness 2027 8328393401 3 [2, 5, 257, 311, 521] (by decide) (by decide +kernel)
  · exact CubeIntervalWitnesses.witness 2028 8340725689 11 [2, 3, 59, 61, 1583] (by decide) (by decide +kernel)
  · exact CubeIntervalWitnesses.witness 2029 8353069771 2 [2, 3, 5, 53, 61, 71, 1213] (by decide) (by decide +kernel)
  · exact CubeIntervalWitnesses.witness 2030 8365425877 5 [2, 3, 229, 409, 827] (by decide) (by decide +kernel)
  · exact CubeIntervalWitnesses.witness 2031 8377794989 2 [2, 23, 149, 613, 997] (by decide) (by decide +kernel)
  · exact CubeIntervalWitnesses.witness 2032 8390176661 2 [2, 5, 31, 53, 311, 821] (by decide) (by decide +kernel)
  · exact CubeIntervalWitnesses.witness 2033 8402569517 3 [2, 11, 73, 97, 149, 181] (by decide) (by decide +kernel)
  · exact CubeIntervalWitnesses.witness 2034 8414975087 5 [2, 7, 23, 83, 179, 1759] (by decide) (by decide +kernel)
  · exact CubeIntervalWitnesses.witness 2035 8427392401 22 [2, 3, 5, 7, 331, 433] (by decide) (by decide +kernel)
  · exact CubeIntervalWitnesses.witness 2036 8439822529 21 [2, 3, 137, 499, 643] (by decide) (by decide +kernel)
  · exact CubeIntervalWitnesses.witness 2037 8452263917 2 [2, 1051, 1303, 1543] (by decide) (by decide +kernel)
  · exact CubeIntervalWitnesses.witness 2038 8464718809 11 [2, 3, 7, 13, 37, 103, 113] (by decide) (by decide +kernel)
  · exact CubeIntervalWitnesses.witness 2039 8477185121 3 [2, 5, 43, 617, 1997] (by decide) (by decide +kernel)
  · exact CubeIntervalWitnesses.witness 2040 8489663953 30 [2, 3, 7, 11, 23, 1297] (by decide) (by decide +kernel)
  · exact CubeIntervalWitnesses.witness 2041 8502154579 2 [2, 3, 113, 823, 1693] (by decide) (by decide +kernel)
  · exact CubeIntervalWitnesses.witness 2042 8514657677 3 [2, 7, 71, 653, 937] (by decide) (by decide +kernel)
  · exact CubeIntervalWitnesses.witness 2043 8527173461 2 [2, 5, 13, 101, 173, 1877] (by decide) (by decide +kernel)
  · exact CubeIntervalWitnesses.witness 2044 8539701013 2 [2, 3, 19, 83, 359, 419] (by decide) (by decide +kernel)
  · exact CubeIntervalWitnesses.witness 2045 8552241121 11 [2, 3, 5, 53, 379, 887] (by decide) (by decide +kernel)
  · exact CubeIntervalWitnesses.witness 2046 8564793301 10 [2, 3, 5, 7, 29, 37, 181] (by decide) (by decide +kernel)
  · exact CubeIntervalWitnesses.witness 2047 8577357493 2 [2, 3, 11, 19, 29, 71, 151] (by decide) (by decide +kernel)
  · exact CubeIntervalWitnesses.witness 2048 8589934201 11 [2, 3, 5, 19, 23, 181] (by decide) (by decide +kernel)
