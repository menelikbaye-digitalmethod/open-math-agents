import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
import Mathlib.NumberTheory.LucasPrimality

/-! Exclusions for the exponent-eleven case of Erdős 1052. The modular exponentiation proof is adapted from MatriX- (PR 42675). The balance and prime-source lemmas are from the accepted ancestor reductions. The Cunningham Project lists the numerical divisors of the powers of two. FactorDB supplied three auxiliary factorizations for the full table. All primality certificates, divisibilities and modular computations are checked here in the kernel. The parent desk already reported the exclusion for the divisor 53 (see note 192437). -/
namespace OMA.ElevenPow
def modPow (m a : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel+1, e =>
    if e=0 then 1 % m else
      let r := modPow m a fuel (e/2)
      (r*r*(a^(e%2))) % m
theorem modPow_lt (m a fuel e : Nat) (hm : 0 < m) :
    modPow m a fuel e < m := by
  cases fuel with
  | zero => exact Nat.mod_lt _ hm
  | succ fuel =>
    simp only [modPow]
    split <;> exact Nat.mod_lt _ hm
theorem modPow_modEq (m a fuel e : Nat) (he : e < 2^fuel) :
    modPow m a fuel e ≡ a^e [MOD m] := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e=0 := by simpa using he
    simp [he0,modPow,Nat.ModEq]
  | succ fuel ih =>
    by_cases he0 : e=0
    · simp [he0,modPow,Nat.ModEq]
    · have hh : e/2 < 2^fuel := by rw [pow_succ] at he; omega
      let r := modPow m a fuel (e/2)
      have hr : r ≡ a^(e/2) [MOD m] := ih (e/2) hh
      simp only [modPow,if_neg he0]
      change (r*r*a^(e%2))%m ≡ a^e [MOD m]
      calc
        (r*r*a^(e%2))%m ≡ r*r*a^(e%2) [MOD m] := by simp [Nat.ModEq]
        _ ≡ a^(e/2)*a^(e/2)*a^(e%2) [MOD m] :=
          (hr.mul hr).mul (Nat.ModEq.refl _)
        _ ≡ a^e [MOD m] := by
          rw [← pow_add,← pow_add]
          have heq : e/2+e/2+e%2=e := by omega
          rw [heq]
theorem modPow_correct (m a fuel e : Nat) (hm : 0 < m) (he : e < 2^fuel) :
    modPow m a fuel e = a^e % m := by
  have h := modPow_modEq m a fuel e he
  change modPow m a fuel e % m = a^e % m at h
  rwa [Nat.mod_eq_of_lt (modPow_lt m a fuel e hm)] at h

end OMA.ElevenPow

namespace OMA.ElevenPratt
open OMA.ElevenPow

theorem certify (n g bits : ℕ) (fs : List ℕ) (hn : 1<n)
    (power : n-1 < 2^bits) (decomp : fs.prod = n-1)
    (primes : ∀ p ∈ fs, Nat.Prime p)
    (check : modPow n g bits (n-1) = 1 ∧
      fs.all (fun p => !(modPow n g bits ((n-1)/p) == 1)) = true) : n.Prime := by
  have translate (e : ℕ) (he : e < 2^bits) :
      (g : ZMod n)^e = 1 ↔ modPow n g bits e = 1 := by
    rw [modPow_correct _ _ _ _ (by omega) he]
    simpa only [Nat.cast_pow, Nat.cast_one, Nat.mod_eq_of_lt hn] using
      (ZMod.natCast_eq_natCast_iff' (g^e) 1 n)
  apply lucas_primality n (g : ZMod n) ((translate (n-1) power).mpr check.1)
  intro p hp hd
  rw [←decomp] at hd
  obtain ⟨q,hq,d⟩ := (Prime.dvd_prod_iff hp.prime).mp hd
  have eq := (Nat.prime_dvd_prime_iff_eq hp (primes q hq)).mp d
  subst q
  have test := List.all_eq_true.mp check.2 p hq
  have notone : modPow n g bits ((n-1)/p) ≠ 1 := by simpa using test
  exact fun h => notone ((translate _ (lt_of_le_of_lt (Nat.div_le_self _ _) power)).mp h)


end OMA.ElevenPratt

namespace OMA.ElevenSeedPrimes
open OMA.ElevenPratt List
theorem q0 : Nat.Prime 113 := by
  apply certify 113 3 7 [2, 2, 2, 2, 7] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [mem_cons, not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem q1 : Nat.Prime 127 := by
  apply certify 127 3 7 [2, 3, 3, 7] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [mem_cons, not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem q2 : Nat.Prime 131 := by
  apply certify 131 2 8 [2, 5, 13] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [mem_cons, not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem q3 : Nat.Prime 163 := by
  apply certify 163 2 8 [2, 3, 3, 3, 3] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [mem_cons, not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem q4 : Nat.Prime 193 := by
  apply certify 193 5 8 [2, 2, 2, 2, 2, 2, 3] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [mem_cons, not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem q5 : Nat.Prime 197 := by
  apply certify 197 2 8 [2, 2, 7, 7] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [mem_cons, not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem q6 : Nat.Prime 271 := by
  apply certify 271 6 9 [2, 3, 3, 3, 5] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [mem_cons, not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem q7 : Nat.Prime 281 := by
  apply certify 281 3 9 [2, 2, 2, 5, 7] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [mem_cons, not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem q8 : Nat.Prime 307 := by
  apply certify 307 5 9 [2, 3, 3, 17] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [mem_cons, not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem q9 : Nat.Prime 421 := by
  apply certify 421 2 9 [2, 2, 3, 5, 7] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [mem_cons, not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem q10 : Nat.Prime 431 := by
  apply certify 431 7 9 [2, 5, 43] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [mem_cons, not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem q11 : Nat.Prime 653 := by
  apply certify 653 2 10 [2, 2, 163] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [mem_cons, not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact q3
  · decide +kernel

theorem q12 : Nat.Prime 659 := by
  apply certify 659 2 10 [2, 7, 47] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [mem_cons, not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem q13 : Nat.Prime 773 := by
  apply certify 773 2 10 [2, 2, 193] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [mem_cons, not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact q4
  · decide +kernel

theorem q14 : Nat.Prime 1049 := by
  apply certify 1049 3 11 [2, 2, 2, 131] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [mem_cons, not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact q2
  · decide +kernel

theorem q15 : Nat.Prime 1129 := by
  apply certify 1129 11 11 [2, 2, 2, 3, 47] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [mem_cons, not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem q16 : Nat.Prime 1783 := by
  apply certify 1783 10 11 [2, 3, 3, 3, 3, 11] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [mem_cons, not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem q17 : Nat.Prime 2437 := by
  apply certify 2437 2 12 [2, 2, 3, 7, 29] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [mem_cons, not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem q18 : Nat.Prime 2711 := by
  apply certify 2711 7 12 [2, 5, 271] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [mem_cons, not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact q6
  · decide +kernel

theorem q19 : Nat.Prime 3109 := by
  apply certify 3109 6 12 [2, 2, 3, 7, 37] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [mem_cons, not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem q20 : Nat.Prime 3373 := by
  apply certify 3373 5 12 [2, 2, 3, 281] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [mem_cons, not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact q7
  · decide +kernel

theorem q21 : Nat.Prime 3919 := by
  apply certify 3919 3 12 [2, 3, 653] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [mem_cons, not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact q11
  · decide +kernel

theorem q22 : Nat.Prime 5527 := by
  apply certify 5527 5 13 [2, 3, 3, 307] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [mem_cons, not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact q8
  · decide +kernel

theorem q23 : Nat.Prime 7151 := by
  apply certify 7151 7 13 [2, 5, 5, 11, 13] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [mem_cons, not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem q24 : Nat.Prime 12437 := by
  apply certify 12437 2 14 [2, 2, 3109] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [mem_cons, not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact q19
  · decide +kernel

theorem q25 : Nat.Prime 14303 := by
  apply certify 14303 5 14 [2, 7151] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [mem_cons, not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · exact q23
  · decide +kernel

theorem q26 : Nat.Prime 15809 := by
  apply certify 15809 3 14 [2, 2, 2, 2, 2, 2, 13, 19] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [mem_cons, not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem q27 : Nat.Prime 19267 := by
  apply certify 19267 3 15 [2, 3, 13, 13, 19] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [mem_cons, not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem q28 : Nat.Prime 21397 := by
  apply certify 21397 2 15 [2, 2, 3, 1783] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [mem_cons, not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact q16
  · decide +kernel

theorem q29 : Nat.Prime 28607 := by
  apply certify 28607 5 15 [2, 14303] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [mem_cons, not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · decide +kernel
    · exact q25
  · decide +kernel

theorem q30 : Nat.Prime 77069 := by
  apply certify 77069 2 17 [2, 2, 19267] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [mem_cons, not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact q27
  · decide +kernel

theorem q31 : Nat.Prime 85819 := by
  apply certify 85819 2 17 [2, 3, 14303] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [mem_cons, not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact q25
  · decide +kernel

theorem q32 : Nat.Prime 214457 := by
  apply certify 214457 6 18 [2, 2, 2, 11, 2437] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [mem_cons, not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact q17
  · decide +kernel

theorem q33 : Nat.Prime 647617 := by
  apply certify 647617 15 20 [2, 2, 2, 2, 2, 2, 3, 3373] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [mem_cons, not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact q20
  · decide +kernel

theorem q34 : Nat.Prime 2054113 := by
  apply certify 2054113 5 21 [2, 2, 2, 2, 2, 3, 21397] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [mem_cons, not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact q28
  · decide +kernel

theorem q35 : Nat.Prime 2371351 := by
  apply certify 2371351 3 22 [2, 3, 5, 5, 15809] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [mem_cons, not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact q26
  · decide +kernel

theorem q36 : Nat.Prime 2690041 := by
  apply certify 2690041 11 22 [2, 2, 2, 3, 5, 29, 773] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [mem_cons, not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact q13
  · decide +kernel

theorem q37 : Nat.Prime 20597041 := by
  apply certify 20597041 7 25 [2, 2, 2, 2, 3, 3, 5, 28607] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [mem_cons, not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact q29
  · decide +kernel

theorem q38 : Nat.Prime 24649357 := by
  apply certify 24649357 2 25 [2, 2, 3, 2054113] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [mem_cons, not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact q34
  · decide +kernel

theorem q39 : Nat.Prime 30237091 := by
  apply certify 30237091 2 25 [2, 3, 5, 13, 31, 41, 61] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [mem_cons, not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
  · decide +kernel

theorem q40 : Nat.Prime 59593691 := by
  apply certify 59593691 2 26 [2, 5, 13, 19, 23, 1049] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [mem_cons, not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact q14
  · decide +kernel

theorem q41 : Nat.Prime 212312431 := by
  apply certify 212312431 3 28 [2, 3, 3, 5, 11, 214457] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [mem_cons, not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact q32
  · decide +kernel

theorem q42 : Nat.Prime 205719441953 := by
  apply certify 205719441953 3 38 [2, 2, 2, 2, 2, 2711, 2371351] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [mem_cons, not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact q18
    · exact q35
  · decide +kernel

theorem q43 : Nat.Prime 7070469846317 := by
  apply certify 7070469846317 2 43 [2, 2, 85819, 20597041] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [mem_cons, not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact q31
    · exact q37
  · decide +kernel

theorem q44 : Nat.Prime 195748758767437 := by
  apply certify 195748758767437 5 48 [2, 2, 3, 7, 30237091, 77069] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [mem_cons, not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact q39
    · exact q30
  · decide +kernel

theorem q45 : Nat.Prime 4382485688481880477 := by
  apply certify 4382485688481880477 5 62 [2, 2, 3, 7, 7, 7, 47, 97, 3919, 59593691] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [mem_cons, not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact q21
    · exact q40
  · decide +kernel

theorem q46 : Nat.Prime 601209015715120237651 := by
  apply certify 601209015715120237651 3 70 [2, 3, 3, 5, 5, 127, 659, 647617, 24649357] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [mem_cons, not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact q1
    · exact q12
    · exact q33
    · exact q38
  · decide +kernel

theorem q47 : Nat.Prime 4664179543917902803696459 := by
  apply certify 4664179543917902803696459 3 82 [2, 3, 3, 431, 601209015715120237651] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [mem_cons, not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact q10
    · exact q46
  · decide +kernel

theorem q48 : Nat.Prime 6542463879821190980177083 := by
  apply certify 6542463879821190980177083 2 83 [2, 3, 3, 197, 421, 4382485688481880477] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [mem_cons, not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact q5
    · exact q9
    · exact q45
  · decide +kernel

theorem q49 : Nat.Prime 143934205356066201563895827 := by
  apply certify 143934205356066201563895827 2 87 [2, 11, 6542463879821190980177083] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [mem_cons, not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · exact q48
  · decide +kernel

theorem q50 : Nat.Prime 248411481702484405280107514962673 := by
  apply certify 248411481702484405280107514962673 3 108 [2, 2, 2, 2, 31, 12437, 205719441953, 195748758767437] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [mem_cons, not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact q24
    · exact q42
    · exact q44
  · decide +kernel

theorem q51 : Nat.Prime 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 := by
  apply certify 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 3 338 [2, 2, 2, 7, 5527, 7070469846317, 4664179543917902803696459, 143934205356066201563895827, 248411481702484405280107514962673] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [mem_cons, not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact q22
    · exact q43
    · exact q47
    · exact q49
    · exact q50
  · decide +kernel

theorem q52 : Nat.Prime 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 := by
  apply certify 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 3 406 [2, 2, 2, 2, 2, 53, 281, 2690041, 212312431, 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057] (by decide) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [mem_cons, not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact q7
    · exact q36
    · exact q41
    · exact q51
  · decide +kernel

end OMA.ElevenSeedPrimes

namespace OMA.ElevenWindow53
open Finset OMA.ElevenSeedPrimes
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main

theorem no_424 {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3)
    (he : n.factorization 3=11) (h848 : padicValNat 2 n % 848 = 424) : False := by
  have hn0 : n≠0 := hn.2.ne'
  have simple : ∀ r∈n.primeFactors, r≠2 → r≠3 → n.factorization r=1 := by
    intro r hr hr2 hr3
    have prime := Nat.prime_of_mem_primeFactors hr
    have pos := prime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have small : ¬2≤n.factorization r := fun h =>
      hr3 ((unique r).mp ⟨prime,hr2,(prime.pow_dvd_iff_le_factorization hn0).mpr h⟩)
    omega
  have h3 : 3∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three,Nat.dvd_of_factorization_pos (by omega),hn0⟩
  obtain ⟨hP,bal⟩ := kernel_balance_one hn h3 (by decide) simple
  rw [he,Nat.factorization_def n Nat.prime_two] at bal
  obtain ⟨child,seed,only,_,_,_,_,_⟩ :=
    facts hP (prime_dvd_prime_pow (e:=11) Nat.prime_three) bal
  have divides := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1.two_pow_add_one_dvd_of_odd_mul (d := 424) h848
  have h0 := seed 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 q52 (by decide) (by decide)
    ((show 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273∣2^424+1 by decide +kernel).trans divides)
  have p1129 := child 1129 q15 (by decide) (by decide) 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 h0 (by decide +kernel)
  have p113 := child 113 q0 (by decide) (by decide) 1129 p1129 (by decide +kernel)
  have p19 := child 19 (by decide +kernel) (by decide) (by decide) 113 p113 (by decide +kernel)
  exact (by decide : 19≠1129) (only 5 (by decide) (by decide) (by decide) 19 p19 1129 p1129 (by decide) (by decide))

end OMA.ElevenWindow53

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn unique he _h8 _lower _sieve _mod48 h848 _extra
  exact False.elim (OMA.ElevenWindow53.no_424 hn unique he h848)
