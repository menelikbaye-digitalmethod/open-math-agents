import OMAReductions.R_oeis_a067523_R1
import Mathlib

/-! Table of prime witnesses for digit sums 2 to 200, each certified by a Lucas (Pratt) certificate checked in the kernel. The modular exponentiation and certify lemmas follow the merged Erdos1052 helper. -/
namespace OMA.Aux_oeis_a067523_R1_H1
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
theorem prime_199 : Nat.Prime 199 := by
  apply certify 199 3 8 [2, 3, 3, 11] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_389 : Nat.Prime 389 := by
  apply certify 389 2 9 [2, 2, 97] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_499 : Nat.Prime 499 := by
  apply certify 499 7 9 [2, 3, 83] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_599 : Nat.Prime 599 := by
  apply certify 599 7 10 [2, 13, 23] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_997 : Nat.Prime 997 := by
  apply certify 997 7 10 [2, 2, 3, 83] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_1889 : Nat.Prime 1889 := by
  apply certify 1889 3 11 [2, 2, 2, 2, 2, 59] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_1999 : Nat.Prime 1999 := by
  apply certify 1999 3 11 [2, 3, 3, 3, 37] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_107 : Nat.Prime 107 := by
  apply certify 107 2 7 [2, 53] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, by norm_num]
  · decide +kernel
theorem prime_1499 : Nat.Prime 1499 := by
  apply certify 1499 2 11 [2, 7, 107] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_107]
  · decide +kernel
theorem prime_2999 : Nat.Prime 2999 := by
  apply certify 2999 17 12 [2, 1499] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, prime_1499]
  · decide +kernel
theorem prime_4999 : Nat.Prime 4999 := by
  apply certify 4999 3 13 [2, 3, 7, 7, 17] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_431 : Nat.Prime 431 := by
  apply certify 431 7 9 [2, 5, 43] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_3449 : Nat.Prime 3449 := by
  apply certify 3449 3 12 [2, 2, 2, 431] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_431]
  · decide +kernel
theorem prime_6899 : Nat.Prime 6899 := by
  apply certify 6899 2 13 [2, 3449] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, prime_3449]
  · decide +kernel
theorem prime_17989 : Nat.Prime 17989 := by
  apply certify 17989 2 15 [2, 2, 3, 1499] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_1499]
  · decide +kernel
theorem prime_409 : Nat.Prime 409 := by
  apply certify 409 21 9 [2, 2, 2, 3, 17] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_8999 : Nat.Prime 8999 := by
  apply certify 8999 7 14 [2, 11, 409] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_409]
  · decide +kernel
theorem prime_29989 : Nat.Prime 29989 := by
  apply certify 29989 2 15 [2, 2, 3, 3, 7, 7, 17] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_769 : Nat.Prime 769 := by
  apply certify 769 11 10 [2, 2, 2, 2, 2, 2, 2, 2, 3] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_39989 : Nat.Prime 39989 := by
  apply certify 39989 2 16 [2, 2, 13, 769] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_769]
  · decide +kernel
theorem prime_641 : Nat.Prime 641 := by
  apply certify 641 3 10 [2, 2, 2, 2, 2, 2, 2, 5] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_49999 : Nat.Prime 49999 := by
  apply certify 49999 3 16 [2, 3, 13, 641] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_641]
  · decide +kernel
theorem prime_1171 : Nat.Prime 1171 := by
  apply certify 1171 2 11 [2, 3, 3, 5, 13] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_88997 : Nat.Prime 88997 := by
  apply certify 88997 2 17 [2, 2, 19, 1171] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_1171]
  · decide +kernel
theorem prime_79999 : Nat.Prime 79999 := by
  apply certify 79999 3 17 [2, 3, 67, 199] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_199]
  · decide +kernel
theorem prime_3571 : Nat.Prime 3571 := by
  apply certify 3571 2 12 [2, 3, 5, 7, 17] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_99989 : Nat.Prime 99989 := by
  apply certify 99989 2 17 [2, 2, 7, 3571] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_3571]
  · decide +kernel
theorem prime_239 : Nat.Prime 239 := by
  apply certify 239 7 8 [2, 7, 17] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_479 : Nat.Prime 479 := by
  apply certify 479 13 9 [2, 239] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, prime_239]
  · decide +kernel
theorem prime_38321 : Nat.Prime 38321 := by
  apply certify 38321 3 16 [2, 2, 2, 2, 5, 479] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_479]
  · decide +kernel
theorem prime_689779 : Nat.Prime 689779 := by
  apply certify 689779 2 20 [2, 3, 3, 38321] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_38321]
  · decide +kernel
theorem prime_191 : Nat.Prime 191 := by
  apply certify 191 19 8 [2, 5, 19] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_789977 : Nat.Prime 789977 := by
  apply certify 789977 3 20 [2, 2, 2, 11, 47, 191] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_191]
  · decide +kernel
theorem prime_3613 : Nat.Prime 3613 := by
  apply certify 3613 2 12 [2, 2, 3, 7, 43] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_888799 : Nat.Prime 888799 := by
  apply certify 888799 3 20 [2, 3, 41, 3613] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_3613]
  · decide +kernel
theorem prime_419 : Nat.Prime 419 := by
  apply certify 419 2 9 [2, 11, 19] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_149 : Nat.Prime 149 := by
  apply certify 149 2 8 [2, 2, 37] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_998897 : Nat.Prime 998897 := by
  apply certify 998897 3 20 [2, 2, 2, 2, 149, 419] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_149, prime_419]
  · decide +kernel
theorem prime_998989 : Nat.Prime 998989 := by
  apply certify 998989 2 20 [2, 2, 3, 17, 59, 83] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_1787 : Nat.Prime 1787 := by
  apply certify 1787 2 11 [2, 19, 47] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_277 : Nat.Prime 277 := by
  apply certify 277 5 9 [2, 2, 3, 23] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_989999 : Nat.Prime 989999 := by
  apply certify 989999 19 20 [2, 277, 1787] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, prime_277, prime_1787]
  · decide +kernel
theorem prime_10459 : Nat.Prime 10459 := by
  apply certify 10459 2 14 [2, 3, 3, 7, 83] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_9977887 : Nat.Prime 9977887 := by
  apply certify 9977887 3 24 [2, 3, 3, 53, 10459] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_10459]
  · decide +kernel
theorem prime_761 : Nat.Prime 761 := by
  apply certify 761 6 10 [2, 2, 2, 5, 19] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_103 : Nat.Prime 103 := by
  apply certify 103 5 7 [2, 3, 17] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_4389449 : Nat.Prime 4389449 := by
  apply certify 4389449 3 23 [2, 2, 2, 7, 103, 761] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_103, prime_761]
  · decide +kernel
theorem prime_8778899 : Nat.Prime 8778899 := by
  apply certify 8778899 2 24 [2, 4389449] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, prime_4389449]
  · decide +kernel
theorem prime_383 : Nat.Prime 383 := by
  apply certify 383 5 9 [2, 191] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, prime_191]
  · decide +kernel
theorem prime_67409 : Nat.Prime 67409 := by
  apply certify 67409 3 17 [2, 2, 2, 2, 11, 383] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_383]
  · decide +kernel
theorem prime_8897989 : Nat.Prime 8897989 := by
  apply certify 8897989 2 24 [2, 2, 3, 11, 67409] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_67409]
  · decide +kernel
theorem prime_127 : Nat.Prime 127 := by
  apply certify 127 3 7 [2, 3, 3, 7] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_509 : Nat.Prime 509 := by
  apply certify 509 2 9 [2, 2, 127] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_127]
  · decide +kernel
theorem prime_1019 : Nat.Prime 1019 := by
  apply certify 1019 2 10 [2, 509] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, prime_509]
  · decide +kernel
theorem prime_1223 : Nat.Prime 1223 := by
  apply certify 1223 5 11 [2, 13, 47] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_4984949 : Nat.Prime 4984949 := by
  apply certify 4984949 2 23 [2, 2, 1019, 1223] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_1019, prime_1223]
  · decide +kernel
theorem prime_9969899 : Nat.Prime 9969899 := by
  apply certify 9969899 2 24 [2, 4984949] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, prime_4984949]
  · decide +kernel
theorem prime_113 : Nat.Prime 113 := by
  apply certify 113 3 7 [2, 2, 2, 2, 7] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_227 : Nat.Prime 227 := by
  apply certify 227 2 8 [2, 113] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, prime_113]
  · decide +kernel
theorem prime_11351 : Nat.Prime 11351 := by
  apply certify 11351 7 14 [2, 5, 5, 227] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_227]
  · decide +kernel
theorem prime_1498333 : Nat.Prime 1498333 := by
  apply certify 1498333 2 21 [2, 2, 3, 11, 11351] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_11351]
  · decide +kernel
theorem prime_8989999 : Nat.Prime 8989999 := by
  apply certify 8989999 6 24 [2, 3, 1498333] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_1498333]
  · decide +kernel
theorem prime_571 : Nat.Prime 571 := by
  apply certify 571 3 10 [2, 3, 5, 19] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_197 : Nat.Prime 197 := by
  apply certify 197 2 8 [2, 2, 7, 7] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_8669 : Nat.Prime 8669 := by
  apply certify 8669 2 14 [2, 2, 11, 197] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_197]
  · decide +kernel
theorem prime_9899999 : Nat.Prime 9899999 := by
  apply certify 9899999 7 24 [2, 571, 8669] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, prime_571, prime_8669]
  · decide +kernel
theorem prime_3881 : Nat.Prime 3881 := by
  apply certify 3881 13 12 [2, 2, 2, 5, 97] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_68879989 : Nat.Prime 68879989 := by
  apply certify 68879989 6 27 [2, 2, 3, 3, 17, 29, 3881] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_3881]
  · decide +kernel
theorem prime_463 : Nat.Prime 463 := by
  apply certify 463 3 9 [2, 3, 7, 11] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_79888799 : Nat.Prime 79888799 := by
  apply certify 79888799 7 27 [2, 11, 11, 23, 31, 463] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_463]
  · decide +kernel
theorem prime_139 : Nat.Prime 139 := by
  apply certify 139 2 8 [2, 3, 23] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_68111 : Nat.Prime 68111 := by
  apply certify 68111 7 17 [2, 5, 7, 7, 139] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_139]
  · decide +kernel
theorem prime_136223 : Nat.Prime 136223 := by
  apply certify 136223 5 18 [2, 68111] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, prime_68111]
  · decide +kernel
theorem prime_98897899 : Nat.Prime 98897899 := by
  apply certify 98897899 2 27 [2, 3, 11, 11, 136223] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_136223]
  · decide +kernel
theorem prime_3719 : Nat.Prime 3719 := by
  apply certify 3719 7 12 [2, 11, 13, 13] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_78998999 : Nat.Prime 78998999 := by
  apply certify 78998999 7 27 [2, 13, 19, 43, 3719] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_3719]
  · decide +kernel
theorem prime_1822367 : Nat.Prime 1822367 := by
  apply certify 1822367 5 21 [2, 7, 13, 17, 19, 31] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_14578937 : Nat.Prime 14578937 := by
  apply certify 14578937 3 24 [2, 2, 2, 1822367] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_1822367]
  · decide +kernel
theorem prime_699788977 : Nat.Prime 699788977 := by
  apply certify 699788977 5 30 [2, 2, 2, 2, 3, 14578937] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_14578937]
  · decide +kernel
theorem prime_1667 : Nat.Prime 1667 := by
  apply certify 1667 2 11 [2, 7, 7, 17] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_4540909 : Nat.Prime 4540909 := by
  apply certify 4540909 6 23 [2, 2, 3, 227, 1667] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_227, prime_1667]
  · decide +kernel
theorem prime_99899999 : Nat.Prime 99899999 := by
  apply certify 99899999 11 27 [2, 11, 4540909] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_4540909]
  · decide +kernel
theorem prime_179 : Nat.Prime 179 := by
  apply certify 179 2 8 [2, 89] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, by norm_num]
  · decide +kernel
theorem prime_308597 : Nat.Prime 308597 := by
  apply certify 308597 2 19 [2, 2, 179, 431] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_179, prime_431]
  · decide +kernel
theorem prime_699897997 : Nat.Prime 699897997 := by
  apply certify 699897997 2 30 [2, 2, 3, 3, 3, 3, 7, 308597] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_308597]
  · decide +kernel
theorem prime_1747 : Nat.Prime 1747 := by
  apply certify 1747 2 11 [2, 3, 3, 97] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_379 : Nat.Prime 379 := by
  apply certify 379 2 9 [2, 3, 3, 3, 7] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_55617493 : Nat.Prime 55617493 := by
  apply certify 55617493 2 26 [2, 2, 3, 7, 379, 1747] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_379, prime_1747]
  · decide +kernel
theorem prime_889879889 : Nat.Prime 889879889 := by
  apply certify 889879889 3 30 [2, 2, 2, 2, 55617493] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_55617493]
  · decide +kernel
theorem prime_101 : Nat.Prime 101 := by
  apply certify 101 2 7 [2, 2, 5, 5] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_988899889 : Nat.Prime 988899889 := by
  apply certify 988899889 7 30 [2, 2, 2, 2, 3, 37, 37, 101, 149] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_101, prime_149]
  · decide +kernel
theorem prime_71209 : Nat.Prime 71209 := by
  apply certify 71209 7 17 [2, 2, 2, 3, 3, 23, 43] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_631 : Nat.Prime 631 := by
  apply certify 631 3 10 [2, 3, 3, 5, 7] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_6311 : Nat.Prime 6311 := by
  apply certify 6311 7 13 [2, 5, 631] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_631]
  · decide +kernel
theorem prime_898799999 : Nat.Prime 898799999 := by
  apply certify 898799999 11 30 [2, 6311, 71209] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, prime_6311, prime_71209]
  · decide +kernel
theorem prime_13721 : Nat.Prime 13721 := by
  apply certify 13721 3 14 [2, 2, 2, 5, 7, 7, 7] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_11525641 : Nat.Prime 11525641 := by
  apply certify 11525641 22 24 [2, 2, 2, 3, 5, 7, 13721] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_13721]
  · decide +kernel
theorem prime_898999999 : Nat.Prime 898999999 := by
  apply certify 898999999 3 30 [2, 3, 13, 11525641] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_11525641]
  · decide +kernel
theorem prime_500501 : Nat.Prime 500501 := by
  apply certify 500501 14 19 [2, 2, 5, 5, 5, 7, 11, 13] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_499499999 : Nat.Prime 499499999 := by
  apply certify 499499999 11 29 [2, 499, 500501] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, prime_499, prime_500501]
  · decide +kernel
theorem prime_998999999 : Nat.Prime 998999999 := by
  apply certify 998999999 7 30 [2, 499499999] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, prime_499499999]
  · decide +kernel
theorem prime_6113 : Nat.Prime 6113 := by
  apply certify 6113 3 13 [2, 2, 2, 2, 2, 191] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_191]
  · decide +kernel
theorem prime_12227 : Nat.Prime 12227 := by
  apply certify 12227 2 14 [2, 6113] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, prime_6113]
  · decide +kernel
theorem prime_171179 : Nat.Prime 171179 := by
  apply certify 171179 2 18 [2, 7, 12227] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_12227]
  · decide +kernel
theorem prime_342359 : Nat.Prime 342359 := by
  apply certify 342359 19 19 [2, 171179] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, prime_171179]
  · decide +kernel
theorem prime_4108309 : Nat.Prime 4108309 := by
  apply certify 4108309 2 22 [2, 2, 3, 342359] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_342359]
  · decide +kernel
theorem prime_8799997879 : Nat.Prime 8799997879 := by
  apply certify 8799997879 6 34 [2, 3, 3, 7, 17, 4108309] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_4108309]
  · decide +kernel
theorem prime_3659 : Nat.Prime 3659 := by
  apply certify 3659 2 12 [2, 31, 59] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_3221 : Nat.Prime 3221 := by
  apply certify 3221 10 12 [2, 2, 5, 7, 23] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_193261 : Nat.Prime 193261 := by
  apply certify 193261 2 18 [2, 2, 3, 5, 3221] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_3221]
  · decide +kernel
theorem prime_9899987987 : Nat.Prime 9899987987 := by
  apply certify 9899987987 2 34 [2, 7, 3659, 193261] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_3659, prime_193261]
  · decide +kernel
theorem prime_449 : Nat.Prime 449 := by
  apply certify 449 3 9 [2, 2, 2, 2, 2, 2, 7] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_107761 : Nat.Prime 107761 := by
  apply certify 107761 14 17 [2, 2, 2, 2, 3, 5, 449] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_449]
  · decide +kernel
theorem prime_45044099 : Nat.Prime 45044099 := by
  apply certify 45044099 2 26 [2, 11, 19, 107761] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_107761]
  · decide +kernel
theorem prime_9999789979 : Nat.Prime 9999789979 := by
  apply certify 9999789979 2 34 [2, 3, 37, 45044099] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_45044099]
  · decide +kernel
theorem prime_312499903 : Nat.Prime 312499903 := by
  apply certify 312499903 7 29 [2, 3, 11, 13, 31, 31, 379] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_379]
  · decide +kernel
theorem prime_4999998449 : Nat.Prime 4999998449 := by
  apply certify 4999998449 3 33 [2, 2, 2, 2, 312499903] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_312499903]
  · decide +kernel
theorem prime_9999996899 : Nat.Prime 9999996899 := by
  apply certify 9999996899 2 34 [2, 4999998449] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, prime_4999998449]
  · decide +kernel
theorem prime_10837 : Nat.Prime 10837 := by
  apply certify 10837 2 14 [2, 2, 3, 3, 7, 43] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_27049153 : Nat.Prime 27049153 := by
  apply certify 27049153 5 25 [2, 2, 2, 2, 2, 2, 3, 13, 10837] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_10837]
  · decide +kernel
theorem prime_9899989999 : Nat.Prime 9899989999 := by
  apply certify 9899989999 3 34 [2, 3, 61, 27049153] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_27049153]
  · decide +kernel
theorem prime_131 : Nat.Prime 131 := by
  apply certify 131 2 8 [2, 5, 13] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_787 : Nat.Prime 787 := by
  apply certify 787 2 10 [2, 3, 131] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_131]
  · decide +kernel
theorem prime_14292851 : Nat.Prime 14292851 := by
  apply certify 14292851 2 24 [2, 5, 5, 11, 13, 1999] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_1999]
  · decide +kernel
theorem prime_89987789897 : Nat.Prime 89987789897 := by
  apply certify 89987789897 3 37 [2, 2, 2, 787, 14292851] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_787, prime_14292851]
  · decide +kernel
theorem prime_167 : Nat.Prime 167 := by
  apply certify 167 5 8 [2, 83] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, by norm_num]
  · decide +kernel
theorem prime_2339 : Nat.Prime 2339 := by
  apply certify 2339 2 12 [2, 7, 167] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_167]
  · decide +kernel
theorem prime_4679 : Nat.Prime 4679 := by
  apply certify 4679 11 13 [2, 2339] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, prime_2339]
  · decide +kernel
theorem prime_954517 : Nat.Prime 954517 := by
  apply certify 954517 2 20 [2, 2, 3, 17, 4679] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_4679]
  · decide +kernel
theorem prime_5727103 : Nat.Prime 5727103 := by
  apply certify 5727103 5 23 [2, 3, 954517] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_954517]
  · decide +kernel
theorem prime_79789998997 : Nat.Prime 79789998997 := by
  apply certify 79789998997 6 37 [2, 2, 3, 3, 3, 3, 43, 5727103] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_5727103]
  · decide +kernel
theorem prime_470933 : Nat.Prime 470933 := by
  apply certify 470933 2 19 [2, 2, 7, 11, 11, 139] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_139]
  · decide +kernel
theorem prime_119616983 : Nat.Prime 119616983 := by
  apply certify 119616983 5 27 [2, 127, 470933] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, prime_127, prime_470933]
  · decide +kernel
theorem prime_99999797789 : Nat.Prime 99999797789 := by
  apply certify 99999797789 2 37 [2, 2, 11, 19, 119616983] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_119616983]
  · decide +kernel
theorem prime_53923 : Nat.Prime 53923 := by
  apply certify 53923 5 16 [2, 3, 11, 19, 43] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_16363 : Nat.Prime 16363 := by
  apply certify 16363 2 14 [2, 3, 3, 3, 3, 101] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_101]
  · decide +kernel
theorem prime_89998888999 : Nat.Prime 89998888999 := by
  apply certify 89998888999 3 37 [2, 3, 17, 16363, 53923] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_16363, prime_53923]
  · decide +kernel
theorem prime_15601 : Nat.Prime 15601 := by
  apply certify 15601 23 14 [2, 2, 2, 2, 3, 5, 5, 13] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_271 : Nat.Prime 271 := by
  apply certify 271 6 9 [2, 3, 3, 3, 5] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_2711 : Nat.Prime 2711 := by
  apply certify 2711 7 12 [2, 5, 271] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_271]
  · decide +kernel
theorem prime_16267 : Nat.Prime 16267 := by
  apply certify 16267 3 14 [2, 3, 2711] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_2711]
  · decide +kernel
theorem prime_99989897999 : Nat.Prime 99989897999 := by
  apply certify 99989897999 19 37 [2, 197, 15601, 16267] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, prime_197, prime_15601, prime_16267]
  · decide +kernel
theorem prime_2851 : Nat.Prime 2851 := by
  apply certify 2851 2 12 [2, 3, 5, 5, 19] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_1031 : Nat.Prime 1031 := by
  apply certify 1031 14 11 [2, 5, 103] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_103]
  · decide +kernel
theorem prime_12373 : Nat.Prime 12373 := by
  apply certify 12373 2 14 [2, 2, 3, 1031] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_1031]
  · decide +kernel
theorem prime_141101693 : Nat.Prime 141101693 := by
  apply certify 141101693 2 28 [2, 2, 2851, 12373] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_2851, prime_12373]
  · decide +kernel
theorem prime_282203387 : Nat.Prime 282203387 := by
  apply certify 282203387 2 29 [2, 141101693] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, prime_141101693]
  · decide +kernel
theorem prime_99899998999 : Nat.Prime 99899998999 := by
  apply certify 99899998999 3 37 [2, 3, 59, 282203387] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_282203387]
  · decide +kernel
theorem prime_3109 : Nat.Prime 3109 := by
  apply certify 3109 6 12 [2, 2, 3, 7, 37] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_634237 : Nat.Prime 634237 := by
  apply certify 634237 2 20 [2, 2, 3, 17, 3109] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_3109]
  · decide +kernel
theorem prime_281 : Nat.Prime 281 := by
  apply certify 281 3 9 [2, 2, 2, 5, 7] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_563 : Nat.Prime 563 := by
  apply certify 563 2 10 [2, 281] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, prime_281]
  · decide +kernel
theorem prime_11261 : Nat.Prime 11261 := by
  apply certify 11261 2 14 [2, 2, 5, 563] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_563]
  · decide +kernel
theorem prime_99989999999 : Nat.Prime 99989999999 := by
  apply certify 99989999999 7 37 [2, 7, 11261, 634237] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_11261, prime_634237]
  · decide +kernel
theorem prime_617 : Nat.Prime 617 := by
  apply certify 617 3 10 [2, 2, 2, 7, 11] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_1093 : Nat.Prime 1093 := by
  apply certify 1093 5 11 [2, 2, 3, 7, 13] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_43721 : Nat.Prime 43721 := by
  apply certify 43721 3 16 [2, 2, 2, 5, 1093] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_1093]
  · decide +kernel
theorem prime_1294841137 : Nat.Prime 1294841137 := by
  apply certify 1294841137 5 31 [2, 2, 2, 2, 3, 617, 43721] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_617, prime_43721]
  · decide +kernel
theorem prime_7769046823 : Nat.Prime 7769046823 := by
  apply certify 7769046823 3 33 [2, 3, 1294841137] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_1294841137]
  · decide +kernel
theorem prime_978899899699 : Nat.Prime 978899899699 := by
  apply certify 978899899699 7 40 [2, 3, 3, 7, 7769046823] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_7769046823]
  · decide +kernel
theorem prime_233 : Nat.Prime 233 := by
  apply certify 233 3 8 [2, 2, 2, 29] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_369539 : Nat.Prime 369539 := by
  apply certify 369539 2 19 [2, 13, 61, 233] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_233]
  · decide +kernel
theorem prime_521 : Nat.Prime 521 := by
  apply certify 521 3 10 [2, 2, 2, 5, 13] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_999999879887 : Nat.Prime 999999879887 := by
  apply certify 999999879887 5 40 [2, 7, 7, 53, 521, 369539] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_521, prime_369539]
  · decide +kernel
theorem prime_4561 : Nat.Prime 4561 := by
  apply certify 4561 11 13 [2, 2, 2, 2, 3, 5, 19] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_3092359 : Nat.Prime 3092359 := by
  apply certify 3092359 6 22 [2, 3, 113, 4561] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_113, prime_4561]
  · decide +kernel
theorem prime_7691 : Nat.Prime 7691 := by
  apply certify 7691 2 13 [2, 5, 769] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_769]
  · decide +kernel
theorem prime_998899988899 : Nat.Prime 998899988899 := by
  apply certify 998899988899 2 40 [2, 3, 7, 7691, 3092359] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_7691, prime_3092359]
  · decide +kernel
theorem prime_15373 : Nat.Prime 15373 := by
  apply certify 15373 2 14 [2, 2, 3, 3, 7, 61] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_1061 : Nat.Prime 1061 := by
  apply certify 1061 2 11 [2, 2, 5, 53] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_4597 : Nat.Prime 4597 := by
  apply certify 4597 5 13 [2, 2, 3, 383] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_383]
  · decide +kernel
theorem prime_27583 : Nat.Prime 27583 := by
  apply certify 27583 3 15 [2, 3, 4597] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_4597]
  · decide +kernel
theorem prime_899798999999 : Nat.Prime 899798999999 := by
  apply certify 899798999999 7 40 [2, 1061, 15373, 27583] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, prime_1061, prime_15373, prime_27583]
  · decide +kernel
theorem prime_9432707 : Nat.Prime 9432707 := by
  apply certify 9432707 2 24 [2, 37, 41, 3109] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_3109]
  · decide +kernel
theorem prime_17669 : Nat.Prime 17669 := by
  apply certify 17669 2 15 [2, 2, 7, 631] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_631]
  · decide +kernel
theorem prime_999998999899 : Nat.Prime 999998999899 := by
  apply certify 999998999899 3 40 [2, 3, 17669, 9432707] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_17669, prime_9432707]
  · decide +kernel
theorem prime_9901 : Nat.Prime 9901 := by
  apply certify 9901 2 14 [2, 2, 3, 3, 5, 5, 11] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_999998999999 : Nat.Prime 999998999999 := by
  apply certify 999998999999 17 40 [2, 31, 101, 127, 127, 9901] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_101, prime_127, prime_127, prime_9901]
  · decide +kernel
theorem prime_2753 : Nat.Prime 2753 := by
  apply certify 2753 3 12 [2, 2, 2, 2, 2, 2, 43] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_5507 : Nat.Prime 5507 := by
  apply certify 5507 2 13 [2, 2753] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, prime_2753]
  · decide +kernel
theorem prime_109 : Nat.Prime 109 := by
  apply certify 109 6 7 [2, 2, 3, 3, 3] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_4957 : Nat.Prime 4957 := by
  apply certify 4957 2 13 [2, 2, 3, 7, 59] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_138797 : Nat.Prime 138797 := by
  apply certify 138797 2 18 [2, 2, 7, 4957] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_4957]
  · decide +kernel
theorem prime_8997987989989 : Nat.Prime 8997987989989 := by
  apply certify 8997987989989 2 44 [2, 2, 3, 3, 3, 109, 5507, 138797] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_109, prime_5507, prime_138797]
  · decide +kernel
theorem prime_293 : Nat.Prime 293 := by
  apply certify 293 2 9 [2, 2, 73] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_9769 : Nat.Prime 9769 := by
  apply certify 9769 13 14 [2, 2, 2, 3, 11, 37] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_23929 : Nat.Prime 23929 := by
  apply certify 23929 7 15 [2, 2, 2, 3, 997] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_997]
  · decide +kernel
theorem prime_9999887989979 : Nat.Prime 9999887989979 := by
  apply certify 9999887989979 2 44 [2, 73, 293, 9769, 23929] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_293, prime_9769, prime_23929]
  · decide +kernel
theorem prime_1051 : Nat.Prime 1051 := by
  apply certify 1051 7 11 [2, 3, 5, 5, 7] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_421 : Nat.Prime 421 := by
  apply certify 421 2 9 [2, 2, 3, 5, 7] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_929 : Nat.Prime 929 := by
  apply certify 929 3 10 [2, 2, 2, 2, 2, 29] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_7433 : Nat.Prime 7433 := by
  apply certify 7433 3 13 [2, 2, 2, 929] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_929]
  · decide +kernel
theorem prime_14867 : Nat.Prime 14867 := by
  apply certify 14867 2 14 [2, 7433] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, prime_7433]
  · decide +kernel
theorem prime_713526799 : Nat.Prime 713526799 := by
  apply certify 713526799 3 30 [2, 3, 19, 421, 14867] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_421, prime_14867]
  · decide +kernel
theorem prime_8998999988989 : Nat.Prime 8998999988989 := by
  apply certify 8998999988989 10 44 [2, 2, 3, 1051, 713526799] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_1051, prime_713526799]
  · decide +kernel
theorem prime_6337 : Nat.Prime 6337 := by
  apply certify 6337 10 13 [2, 2, 2, 2, 2, 2, 3, 3, 11] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_221261 : Nat.Prime 221261 := by
  apply certify 221261 2 18 [2, 2, 5, 13, 23, 37] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_1783 : Nat.Prime 1783 := by
  apply certify 1783 10 11 [2, 3, 3, 3, 3, 11] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_789016727 : Nat.Prime 789016727 := by
  apply certify 789016727 5 30 [2, 1783, 221261] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, prime_1783, prime_221261]
  · decide +kernel
theorem prime_9999997997999 : Nat.Prime 9999997997999 := by
  apply certify 9999997997999 7 44 [2, 6337, 789016727] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, prime_6337, prime_789016727]
  · decide +kernel
theorem prime_137 : Nat.Prime 137 := by
  apply certify 137 3 8 [2, 2, 2, 17] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_14249 : Nat.Prime 14249 := by
  apply certify 14249 3 14 [2, 2, 2, 13, 137] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_137]
  · decide +kernel
theorem prime_28499 : Nat.Prime 28499 := by
  apply certify 28499 2 15 [2, 14249] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, prime_14249]
  · decide +kernel
theorem prime_56999 : Nat.Prime 56999 := by
  apply certify 56999 13 16 [2, 28499] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, prime_28499]
  · decide +kernel
theorem prime_797987 : Nat.Prime 797987 := by
  apply certify 797987 2 20 [2, 7, 56999] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_56999]
  · decide +kernel
theorem prime_433 : Nat.Prime 433 := by
  apply certify 433 5 9 [2, 2, 2, 2, 3, 3, 3] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_9998899999999 : Nat.Prime 9998899999999 := by
  apply certify 9998899999999 3 44 [2, 3, 7, 13, 53, 433, 797987] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_433, prime_797987]
  · decide +kernel
theorem prime_22993 : Nat.Prime 22993 := by
  apply certify 22993 5 15 [2, 2, 2, 2, 3, 479] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_479]
  · decide +kernel
theorem prime_229 : Nat.Prime 229 := by
  apply certify 229 6 8 [2, 2, 3, 19] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_9619 : Nat.Prime 9619 := by
  apply certify 9619 2 14 [2, 3, 7, 229] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_229]
  · decide +kernel
theorem prime_22224897497497 : Nat.Prime 22224897497497 := by
  apply certify 22224897497497 5 45 [2, 2, 2, 3, 53, 79, 9619, 22993] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_9619, prime_22993]
  · decide +kernel
theorem prime_88899589989989 : Nat.Prime 88899589989989 := by
  apply certify 88899589989989 2 47 [2, 2, 22224897497497] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_22224897497497]
  · decide +kernel
theorem prime_4673 : Nat.Prime 4673 := by
  apply certify 4673 3 13 [2, 2, 2, 2, 2, 2, 73] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_1910651 : Nat.Prime 1910651 := by
  apply certify 1910651 2 21 [2, 5, 5, 7, 53, 103] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_103]
  · decide +kernel
theorem prime_1374984706943 : Nat.Prime 1374984706943 := by
  apply certify 1374984706943 5 41 [2, 7, 11, 4673, 1910651] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_4673, prime_1910651]
  · decide +kernel
theorem prime_98998898899897 : Nat.Prime 98998898899897 := by
  apply certify 98998898899897 5 47 [2, 2, 2, 3, 3, 1374984706943] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_1374984706943]
  · decide +kernel
theorem prime_263 : Nat.Prime 263 := by
  apply certify 263 5 9 [2, 131] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, prime_131]
  · decide +kernel
theorem prime_239857 : Nat.Prime 239857 := by
  apply certify 239857 10 18 [2, 2, 2, 2, 3, 19, 263] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_263]
  · decide +kernel
theorem prime_46376591 : Nat.Prime 46376591 := by
  apply certify 46376591 14 26 [2, 5, 13, 53, 53, 127] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_127]
  · decide +kernel
theorem prime_88989999899897 : Nat.Prime 88989999899897 := by
  apply certify 88989999899897 3 47 [2, 2, 2, 239857, 46376591] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_239857, prime_46376591]
  · decide +kernel
theorem prime_15511 : Nat.Prime 15511 := by
  apply certify 15511 3 14 [2, 3, 5, 11, 47] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_19078531 : Nat.Prime 19078531 := by
  apply certify 19078531 2 25 [2, 3, 5, 41, 15511] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_15511]
  · decide +kernel
theorem prime_24802090301 : Nat.Prime 24802090301 := by
  apply certify 24802090301 2 35 [2, 2, 5, 5, 13, 19078531] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_19078531]
  · decide +kernel
theorem prime_88989899999989 : Nat.Prime 88989899999989 := by
  apply certify 88989899999989 6 47 [2, 2, 3, 13, 23, 24802090301] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_24802090301]
  · decide +kernel
theorem prime_457 : Nat.Prime 457 := by
  apply certify 457 13 9 [2, 2, 2, 3, 19] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_21937 : Nat.Prime 21937 := by
  apply certify 21937 7 15 [2, 2, 2, 2, 3, 457] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_457]
  · decide +kernel
theorem prime_2341 : Nat.Prime 2341 := by
  apply certify 2341 7 12 [2, 2, 3, 3, 5, 13] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_569 : Nat.Prime 569 := by
  apply certify 569 3 10 [2, 2, 2, 71] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_2256457127 : Nat.Prime 2256457127 := by
  apply certify 2256457127 5 32 [2, 7, 11, 11, 569, 2341] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_569, prime_2341]
  · decide +kernel
theorem prime_98999799989999 : Nat.Prime 98999799989999 := by
  apply certify 98999799989999 19 47 [2, 21937, 2256457127] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, prime_21937, prime_2256457127]
  · decide +kernel
theorem prime_11087137 : Nat.Prime 11087137 := by
  apply certify 11087137 7 24 [2, 2, 2, 2, 2, 3, 3, 137, 281] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_137, prime_281]
  · decide +kernel
theorem prime_93109776527 : Nat.Prime 93109776527 := by
  apply certify 93109776527 5 37 [2, 13, 17, 19, 11087137] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_11087137]
  · decide +kernel
theorem prime_99999899989999 : Nat.Prime 99999899989999 := by
  apply certify 99999899989999 7 47 [2, 3, 179, 93109776527] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_179, prime_93109776527]
  · decide +kernel
theorem prime_733 : Nat.Prime 733 := by
  apply certify 733 6 10 [2, 2, 3, 61] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_763787 : Nat.Prime 763787 := by
  apply certify 763787 2 20 [2, 521, 733] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, prime_521, prime_733]
  · decide +kernel
theorem prime_1237 : Nat.Prime 1237 := by
  apply certify 1237 2 11 [2, 2, 3, 103] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_103]
  · decide +kernel
theorem prime_283 : Nat.Prime 283 := by
  apply certify 283 3 9 [2, 3, 47] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_99999999899999 : Nat.Prime 99999999899999 := by
  apply certify 99999999899999 11 47 [2, 11, 17, 283, 1237, 763787] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_283, prime_1237, prime_763787]
  · decide +kernel
theorem prime_443 : Nat.Prime 443 := by
  apply certify 443 2 9 [2, 13, 17] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_1759 : Nat.Prime 1759 := by
  apply certify 1759 6 11 [2, 3, 293] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_293]
  · decide +kernel
theorem prime_31663 : Nat.Prime 31663 := by
  apply certify 31663 3 15 [2, 3, 3, 1759] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_1759]
  · decide +kernel
theorem prime_2062211191 : Nat.Prime 2062211191 := by
  apply certify 2062211191 3 31 [2, 3, 5, 13, 167, 31663] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_167, prime_31663]
  · decide +kernel
theorem prime_5481357345679 : Nat.Prime 5481357345679 := by
  apply certify 5481357345679 6 43 [2, 3, 443, 2062211191] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_443, prime_2062211191]
  · decide +kernel
theorem prime_887979889999999 : Nat.Prime 887979889999999 := by
  apply certify 887979889999999 3 50 [2, 3, 3, 3, 3, 5481357345679] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_5481357345679]
  · decide +kernel
theorem prime_659 : Nat.Prime 659 := by
  apply certify 659 2 10 [2, 7, 47] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_461 : Nat.Prime 461 := by
  apply certify 461 2 9 [2, 2, 5, 23] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_7291177 : Nat.Prime 7291177 := by
  apply certify 7291177 5 23 [2, 2, 2, 3, 461, 659] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_461, prime_659]
  · decide +kernel
theorem prime_16921 : Nat.Prime 16921 := by
  apply certify 16921 17 15 [2, 2, 2, 3, 3, 5, 47] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_899889999887999 : Nat.Prime 899889999887999 := by
  apply certify 899889999887999 7 50 [2, 7, 521, 16921, 7291177] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_521, prime_16921, prime_7291177]
  · decide +kernel
theorem prime_62417 : Nat.Prime 62417 := by
  apply certify 62417 3 16 [2, 2, 2, 2, 47, 83] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_1498009 : Nat.Prime 1498009 := by
  apply certify 1498009 11 21 [2, 2, 2, 3, 62417] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_62417]
  · decide +kernel
theorem prime_1801 : Nat.Prime 1801 := by
  apply certify 1801 11 11 [2, 2, 2, 3, 3, 5, 5] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_1264303 : Nat.Prime 1264303 := by
  apply certify 1264303 5 21 [2, 3, 3, 3, 13, 1801] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_1801]
  · decide +kernel
theorem prime_7575749090909 : Nat.Prime 7575749090909 := by
  apply certify 7575749090909 2 43 [2, 2, 1264303, 1498009] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_1264303, prime_1498009]
  · decide +kernel
theorem prime_999998879999989 : Nat.Prime 999998879999989 := by
  apply certify 999998879999989 2 50 [2, 2, 3, 11, 7575749090909] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_7575749090909]
  · decide +kernel
theorem prime_2351 : Nat.Prime 2351 := by
  apply certify 2351 13 12 [2, 5, 5, 47] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_4703 : Nat.Prime 4703 := by
  apply certify 4703 5 13 [2, 2351] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, prime_2351]
  · decide +kernel
theorem prime_376241 : Nat.Prime 376241 := by
  apply certify 376241 3 19 [2, 2, 2, 2, 5, 4703] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_4703]
  · decide +kernel
theorem prime_269 : Nat.Prime 269 := by
  apply certify 269 2 9 [2, 2, 67] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_601 : Nat.Prime 601 := by
  apply certify 601 7 10 [2, 2, 2, 3, 5, 5] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_494023 : Nat.Prime 494023 := by
  apply certify 494023 3 19 [2, 3, 137, 601] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_137, prime_601]
  · decide +kernel
theorem prime_4940231 : Nat.Prime 4940231 := by
  apply certify 4940231 14 23 [2, 5, 494023] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_494023]
  · decide +kernel
theorem prime_999989988998999 : Nat.Prime 999989988998999 := by
  apply certify 999989988998999 11 50 [2, 269, 376241, 4940231] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, prime_269, prime_376241, prime_4940231]
  · decide +kernel
theorem prime_1409 : Nat.Prime 1409 := by
  apply certify 1409 3 11 [2, 2, 2, 2, 2, 2, 2, 11] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_2819 : Nat.Prime 2819 := by
  apply certify 2819 2 12 [2, 1409] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, prime_1409]
  · decide +kernel
theorem prime_5639 : Nat.Prime 5639 := by
  apply certify 5639 7 13 [2, 2819] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, prime_2819]
  · decide +kernel
theorem prime_11279 : Nat.Prime 11279 := by
  apply certify 11279 7 14 [2, 5639] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, prime_5639]
  · decide +kernel
theorem prime_757 : Nat.Prime 757 := by
  apply certify 757 2 10 [2, 2, 3, 3, 3, 7] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_263437 : Nat.Prime 263437 := by
  apply certify 263437 2 19 [2, 2, 3, 29, 757] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_757]
  · decide +kernel
theorem prime_1053749 : Nat.Prime 1053749 := by
  apply certify 1053749 2 21 [2, 2, 263437] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_263437]
  · decide +kernel
theorem prime_999999899989999 : Nat.Prime 999999899989999 := by
  apply certify 999999899989999 21 50 [2, 3, 37, 379, 11279, 1053749] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_379, prime_11279, prime_1053749]
  · decide +kernel
theorem prime_2801 : Nat.Prime 2801 := by
  apply certify 2801 3 12 [2, 2, 2, 2, 5, 5, 7] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_22409 : Nat.Prime 22409 := by
  apply certify 22409 3 15 [2, 2, 2, 2801] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_2801]
  · decide +kernel
theorem prime_3251 : Nat.Prime 3251 := by
  apply certify 3251 6 12 [2, 5, 5, 5, 13] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_10093 : Nat.Prime 10093 := by
  apply certify 10093 2 14 [2, 2, 3, 29, 29] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_343163 : Nat.Prime 343163 := by
  apply certify 343163 2 19 [2, 17, 10093] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_10093]
  · decide +kernel
theorem prime_6863261 : Nat.Prime 6863261 := by
  apply certify 6863261 2 23 [2, 2, 5, 343163] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_343163]
  · decide +kernel
theorem prime_999999899999999 : Nat.Prime 999999899999999 := by
  apply certify 999999899999999 13 50 [2, 3251, 22409, 6863261] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, prime_3251, prime_22409, prime_6863261]
  · decide +kernel
theorem prime_911 : Nat.Prime 911 := by
  apply certify 911 17 10 [2, 5, 7, 13] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_1823 : Nat.Prime 1823 := by
  apply certify 1823 5 11 [2, 911] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, prime_911]
  · decide +kernel
theorem prime_10939 : Nat.Prime 10939 := by
  apply certify 10939 3 14 [2, 3, 1823] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_1823]
  · decide +kernel
theorem prime_240659 : Nat.Prime 240659 := by
  apply certify 240659 2 18 [2, 11, 10939] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_10939]
  · decide +kernel
theorem prime_75583 : Nat.Prime 75583 := by
  apply certify 75583 5 17 [2, 3, 3, 13, 17, 19] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_565512007 : Nat.Prime 565512007 := by
  apply certify 565512007 5 30 [2, 3, 29, 43, 75583] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_75583]
  · decide +kernel
theorem prime_2262048029 : Nat.Prime 2262048029 := by
  apply certify 2262048029 2 32 [2, 2, 565512007] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_565512007]
  · decide +kernel
theorem prime_9798879898999999 : Nat.Prime 9798879898999999 := by
  apply certify 9798879898999999 3 54 [2, 3, 3, 240659, 2262048029] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_240659, prime_2262048029]
  · decide +kernel
theorem prime_18461 : Nat.Prime 18461 := by
  apply certify 18461 2 15 [2, 2, 5, 13, 71] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_460158887 : Nat.Prime 460158887 := by
  apply certify 460158887 5 29 [2, 11, 11, 103, 18461] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_103, prime_18461]
  · decide +kernel
theorem prime_1870085716769 : Nat.Prime 1870085716769 := by
  apply certify 1870085716769 3 41 [2, 2, 2, 2, 2, 127, 460158887] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_127, prime_460158887]
  · decide +kernel
theorem prime_2671 : Nat.Prime 2671 := by
  apply certify 2671 7 12 [2, 3, 5, 89] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_9989997898979999 : Nat.Prime 9989997898979999 := by
  apply certify 9989997898979999 17 54 [2, 2671, 1870085716769] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, prime_2671, prime_1870085716769]
  · decide +kernel
theorem prime_373 : Nat.Prime 373 := by
  apply certify 373 2 9 [2, 2, 3, 31] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_72733 : Nat.Prime 72733 := by
  apply certify 72733 2 17 [2, 2, 3, 11, 19, 29] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_2759780953 : Nat.Prime 2759780953 := by
  apply certify 2759780953 5 32 [2, 2, 2, 3, 3, 17, 31, 72733] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_72733]
  · decide +kernel
theorem prime_8998999898989999 : Nat.Prime 8998999898989999 := by
  apply certify 8998999898989999 3 53 [2, 3, 31, 47, 373, 2759780953] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_373, prime_2759780953]
  · decide +kernel
theorem prime_257 : Nat.Prime 257 := by
  apply certify 257 3 9 [2, 2, 2, 2, 2, 2, 2, 2] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_709 : Nat.Prime 709 := by
  apply certify 709 2 10 [2, 2, 3, 59] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_103837 : Nat.Prime 103837 := by
  apply certify 103837 5 17 [2, 2, 3, 17, 509] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_509]
  · decide +kernel
theorem prime_15990899 : Nat.Prime 15990899 := by
  apply certify 15990899 2 24 [2, 7, 11, 103837] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_103837]
  · decide +kernel
theorem prime_19455231322957 : Nat.Prime 19455231322957 := by
  apply certify 19455231322957 2 45 [2, 2, 3, 11, 13, 709, 15990899] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_709, prime_15990899]
  · decide +kernel
theorem prime_9999988899999899 : Nat.Prime 9999988899999899 := by
  apply certify 9999988899999899 2 54 [2, 257, 19455231322957] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, prime_257, prime_19455231322957]
  · decide +kernel
theorem prime_1559 : Nat.Prime 1559 := by
  apply certify 1559 19 11 [2, 19, 41] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_46771 : Nat.Prime 46771 := by
  apply certify 46771 2 16 [2, 3, 5, 1559] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_1559]
  · decide +kernel
theorem prime_1163 : Nat.Prime 1163 := by
  apply certify 1163 5 11 [2, 7, 83] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_3637 : Nat.Prime 3637 := by
  apply certify 3637 2 12 [2, 2, 3, 3, 101] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_101]
  · decide +kernel
theorem prime_14549 : Nat.Prime 14549 := by
  apply certify 14549 2 14 [2, 2, 3637] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_3637]
  · decide +kernel
theorem prime_35634545623 : Nat.Prime 35634545623 := by
  apply certify 35634545623 3 36 [2, 3, 3, 3, 3, 13, 1163, 14549] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_1163, prime_14549]
  · decide +kernel
theorem prime_9999979999999999 : Nat.Prime 9999979999999999 := by
  apply certify 9999979999999999 7 54 [2, 3, 46771, 35634545623] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_46771, prime_35634545623]
  · decide +kernel
theorem prime_4481 : Nat.Prime 4481 := by
  apply certify 4481 3 13 [2, 2, 2, 2, 2, 2, 2, 5, 7] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_14251 : Nat.Prime 14251 := by
  apply certify 14251 3 14 [2, 3, 5, 5, 5, 19] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_7829 : Nat.Prime 7829 := by
  apply certify 7829 2 13 [2, 2, 19, 103] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_103]
  · decide +kernel
theorem prime_9999999999989999 : Nat.Prime 9999999999989999 := by
  apply certify 9999999999989999 19 54 [2, 73, 137, 4481, 7829, 14251] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_137, prime_4481, prime_7829, prime_14251]
  · decide +kernel
theorem prime_359 : Nat.Prime 359 := by
  apply certify 359 7 9 [2, 179] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, prime_179]
  · decide +kernel
theorem prime_719 : Nat.Prime 719 := by
  apply certify 719 11 10 [2, 359] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, prime_359]
  · decide +kernel
theorem prime_1439 : Nat.Prime 1439 := by
  apply certify 1439 7 11 [2, 719] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, prime_719]
  · decide +kernel
theorem prime_46049 : Nat.Prime 46049 := by
  apply certify 46049 3 16 [2, 2, 2, 2, 2, 1439] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_1439]
  · decide +kernel
theorem prime_193 : Nat.Prime 193 := by
  apply certify 193 5 8 [2, 2, 2, 2, 2, 2, 3] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_14669 : Nat.Prime 14669 := by
  apply certify 14669 2 14 [2, 2, 19, 193] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_193]
  · decide +kernel
theorem prime_29339 : Nat.Prime 29339 := by
  apply certify 29339 2 15 [2, 14669] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, prime_14669]
  · decide +kernel
theorem prime_1584307 : Nat.Prime 1584307 := by
  apply certify 1584307 3 21 [2, 3, 3, 3, 29339] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_29339]
  · decide +kernel
theorem prime_89989899997997899 : Nat.Prime 89989899997997899 := by
  apply certify 89989899997997899 2 57 [2, 3, 3, 17, 29, 139, 46049, 1584307] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_139, prime_46049, prime_1584307]
  · decide +kernel
theorem prime_5101 : Nat.Prime 5101 := by
  apply certify 5101 6 13 [2, 2, 3, 5, 5, 17] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_1873 : Nat.Prime 1873 := by
  apply certify 1873 10 11 [2, 2, 2, 2, 3, 3, 13] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_5806301 : Nat.Prime 5806301 := by
  apply certify 5806301 2 23 [2, 2, 5, 5, 31, 1873] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_1873]
  · decide +kernel
theorem prime_536143975240903 : Nat.Prime 536143975240903 := by
  apply certify 536143975240903 6 49 [2, 3, 7, 431, 5101, 5806301] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_431, prime_5101, prime_5806301]
  · decide +kernel
theorem prime_88999899889989899 : Nat.Prime 88999899889989899 := by
  apply certify 88999899889989899 2 57 [2, 83, 536143975240903] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_536143975240903]
  · decide +kernel
theorem prime_349567 : Nat.Prime 349567 := by
  apply certify 349567 7 19 [2, 3, 7, 7, 29, 41] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_132741887905441 : Nat.Prime 132741887905441 := by
  apply certify 132741887905441 14 47 [2, 2, 2, 2, 2, 3, 3, 3, 5, 11, 61, 131, 349567] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_131, prime_349567]
  · decide +kernel
theorem prime_89998999999888999 : Nat.Prime 89998999999888999 := by
  apply certify 89998999999888999 6 57 [2, 3, 113, 132741887905441] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_113, prime_132741887905441]
  · decide +kernel
theorem prime_1097 : Nat.Prime 1097 := by
  apply certify 1097 3 11 [2, 2, 2, 137] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_137]
  · decide +kernel
theorem prime_285221 : Nat.Prime 285221 := by
  apply certify 285221 2 19 [2, 2, 5, 13, 1097] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_1097]
  · decide +kernel
theorem prime_634901947 : Nat.Prime 634901947 := by
  apply certify 634901947 7 30 [2, 3, 7, 53, 285221] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_285221]
  · decide +kernel
theorem prime_247611759331 : Nat.Prime 247611759331 := by
  apply certify 247611759331 10 38 [2, 3, 5, 13, 634901947] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_634901947]
  · decide +kernel
theorem prime_317 : Nat.Prime 317 := by
  apply certify 317 2 9 [2, 2, 79] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_99999989899898999 : Nat.Prime 99999989899898999 := by
  apply certify 99999989899898999 7 57 [2, 7, 7, 13, 317, 247611759331] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_317, prime_247611759331]
  · decide +kernel
theorem prime_311 : Nat.Prime 311 := by
  apply certify 311 17 9 [2, 5, 31] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_1867 : Nat.Prime 1867 := by
  apply certify 1867 2 11 [2, 3, 311] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_311]
  · decide +kernel
theorem prime_444347 : Nat.Prime 444347 := by
  apply certify 444347 2 19 [2, 7, 17, 1867] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_1867]
  · decide +kernel
theorem prime_971917 : Nat.Prime 971917 := by
  apply certify 971917 2 20 [2, 2, 3, 11, 37, 199] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_199]
  · decide +kernel
theorem prime_15550673 : Nat.Prime 15550673 := by
  apply certify 15550673 3 24 [2, 2, 2, 2, 971917] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_971917]
  · decide +kernel
theorem prime_93304039 : Nat.Prime 93304039 := by
  apply certify 93304039 3 27 [2, 3, 15550673] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_15550673]
  · decide +kernel
theorem prime_248756218905199 : Nat.Prime 248756218905199 := by
  apply certify 248756218905199 3 48 [2, 3, 444347, 93304039] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_444347, prime_93304039]
  · decide +kernel
theorem prime_99999999999889999 : Nat.Prime 99999999999889999 := by
  apply certify 99999999999889999 3 57 [2, 3, 67, 248756218905199] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_248756218905199]
  · decide +kernel
theorem prime_201193 : Nat.Prime 201193 := by
  apply certify 201193 5 18 [2, 2, 2, 3, 83, 101] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_101]
  · decide +kernel
theorem prime_1929086770321 : Nat.Prime 1929086770321 := by
  apply certify 1929086770321 17 41 [2, 2, 2, 2, 3, 3, 3, 5, 23, 193, 201193] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_193, prime_201193]
  · decide +kernel
theorem prime_12959 : Nat.Prime 12959 := by
  apply certify 12959 7 14 [2, 11, 19, 31] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_25919 : Nat.Prime 25919 := by
  apply certify 25919 11 15 [2, 12959] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, prime_12959]
  · decide +kernel
theorem prime_99999999999899999 : Nat.Prime 99999999999899999 := by
  apply certify 99999999999899999 17 57 [2, 25919, 1929086770321] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, prime_25919, prime_1929086770321]
  · decide +kernel
theorem prime_12211 : Nat.Prime 12211 := by
  apply certify 12211 2 14 [2, 3, 5, 11, 37] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_5470529 : Nat.Prime 5470529 := by
  apply certify 5470529 6 23 [2, 2, 2, 2, 2, 2, 7, 12211] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_12211]
  · decide +kernel
theorem prime_2213 : Nat.Prime 2213 := by
  apply certify 2213 2 12 [2, 2, 7, 79] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_129997241909627 : Nat.Prime 129997241909627 := by
  apply certify 129997241909627 2 47 [2, 7, 13, 59, 2213, 5470529] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_2213, prime_5470529]
  · decide +kernel
theorem prime_989798999899899979 : Nat.Prime 989798999899899979 := by
  apply certify 989798999899899979 3 60 [2, 3, 3, 3, 3, 47, 129997241909627] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_129997241909627]
  · decide +kernel
theorem prime_19961 : Nat.Prime 19961 := by
  apply certify 19961 6 15 [2, 2, 2, 5, 499] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_499]
  · decide +kernel
theorem prime_113298637 : Nat.Prime 113298637 := by
  apply certify 113298637 2 27 [2, 2, 3, 11, 43, 19961] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_19961]
  · decide +kernel
theorem prime_159071286349 : Nat.Prime 159071286349 := by
  apply certify 159071286349 2 38 [2, 2, 3, 3, 3, 13, 113298637] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_113298637]
  · decide +kernel
theorem prime_899899989988998989 : Nat.Prime 899899989988998989 := by
  apply certify 899899989988998989 2 60 [2, 2, 11, 19, 67, 101, 159071286349] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_101, prime_159071286349]
  · decide +kernel
theorem prime_201413 : Nat.Prime 201413 := by
  apply certify 201413 2 18 [2, 2, 43, 1171] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_1171]
  · decide +kernel
theorem prime_2819783 : Nat.Prime 2819783 := by
  apply certify 2819783 5 22 [2, 7, 201413] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_201413]
  · decide +kernel
theorem prime_719633 : Nat.Prime 719633 := by
  apply certify 719633 3 20 [2, 2, 2, 2, 41, 1097] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_1097]
  · decide +kernel
theorem prime_21588991 : Nat.Prime 21588991 := by
  apply certify 21588991 3 25 [2, 3, 5, 719633] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_719633]
  · decide +kernel
theorem prime_898898999998999999 : Nat.Prime 898898999998999999 := by
  apply certify 898898999998999999 3 60 [2, 3, 23, 107, 2819783, 21588991] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_107, prime_2819783, prime_21588991]
  · decide +kernel
theorem prime_267713 : Nat.Prime 267713 := by
  apply certify 267713 3 19 [2, 2, 2, 2, 2, 2, 47, 89] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_241 : Nat.Prime 241 := by
  apply certify 241 7 8 [2, 2, 2, 2, 3, 5] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_1447 : Nat.Prime 1447 := by
  apply certify 1447 3 11 [2, 3, 241] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_241]
  · decide +kernel
theorem prime_541 : Nat.Prime 541 := by
  apply certify 541 2 10 [2, 2, 3, 3, 3, 5] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_46969621 : Nat.Prime 46969621 := by
  apply certify 46969621 2 26 [2, 2, 3, 5, 541, 1447] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_541, prime_1447]
  · decide +kernel
theorem prime_494499994999994999 : Nat.Prime 494499994999994999 := by
  apply certify 494499994999994999 7 59 [2, 7, 53, 53, 267713, 46969621] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_267713, prime_46969621]
  · decide +kernel
theorem prime_988999989999989999 : Nat.Prime 988999989999989999 := by
  apply certify 988999989999989999 11 60 [2, 494499994999994999] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, prime_494499994999994999]
  · decide +kernel
theorem prime_203279 : Nat.Prime 203279 := by
  apply certify 203279 13 18 [2, 37, 41, 67] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_406559 : Nat.Prime 406559 := by
  apply certify 406559 19 19 [2, 203279] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, prime_203279]
  · decide +kernel
theorem prime_261823997 : Nat.Prime 261823997 := by
  apply certify 261823997 2 28 [2, 2, 7, 23, 406559] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_406559]
  · decide +kernel
theorem prime_10904445827057 : Nat.Prime 10904445827057 := by
  apply certify 10904445827057 3 44 [2, 2, 2, 2, 19, 137, 261823997] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_137, prime_261823997]
  · decide +kernel
theorem prime_173 : Nat.Prime 173 := by
  apply certify 173 2 8 [2, 2, 43] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_347 : Nat.Prime 347 := by
  apply certify 347 2 9 [2, 173] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, prime_173]
  · decide +kernel
theorem prime_15269 : Nat.Prime 15269 := by
  apply certify 15269 2 14 [2, 2, 11, 347] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_347]
  · decide +kernel
theorem prime_998999899999999999 : Nat.Prime 998999899999999999 := by
  apply certify 998999899999999999 6 60 [2, 3, 15269, 10904445827057] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_15269, prime_10904445827057]
  · decide +kernel
theorem prime_2411 : Nat.Prime 2411 := by
  apply certify 2411 6 12 [2, 5, 241] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_241]
  · decide +kernel
theorem prime_19289 : Nat.Prime 19289 := by
  apply certify 19289 3 15 [2, 2, 2, 2411] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_2411]
  · decide +kernel
theorem prime_617249 : Nat.Prime 617249 := by
  apply certify 617249 3 20 [2, 2, 2, 2, 2, 19289] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_19289]
  · decide +kernel
theorem prime_11903 : Nat.Prime 11903 := by
  apply certify 11903 5 14 [2, 11, 541] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_541]
  · decide +kernel
theorem prime_166643 : Nat.Prime 166643 := by
  apply certify 166643 2 18 [2, 7, 11903] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_11903]
  · decide +kernel
theorem prime_333287 : Nat.Prime 333287 := by
  apply certify 333287 5 19 [2, 166643] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, prime_166643]
  · decide +kernel
theorem prime_142969 : Nat.Prime 142969 := by
  apply certify 142969 11 18 [2, 2, 2, 3, 7, 23, 37] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_999998999999999999 : Nat.Prime 999998999999999999 := by
  apply certify 999998999999999999 23 60 [2, 17, 142969, 333287, 617249] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_142969, prime_333287, prime_617249]
  · decide +kernel
theorem prime_4337 : Nat.Prime 4337 := by
  apply certify 4337 3 13 [2, 2, 2, 2, 271] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_271]
  · decide +kernel
theorem prime_211 : Nat.Prime 211 := by
  apply certify 211 2 8 [2, 3, 5, 7] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_12811499 : Nat.Prime 12811499 := by
  apply certify 12811499 2 24 [2, 7, 211, 4337] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_211, prime_4337]
  · decide +kernel
theorem prime_25622999 : Nat.Prime 25622999 := by
  apply certify 25622999 19 25 [2, 12811499] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, prime_12811499]
  · decide +kernel
theorem prime_6661979741 : Nat.Prime 6661979741 := by
  apply certify 6661979741 2 33 [2, 2, 5, 13, 25622999] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_25622999]
  · decide +kernel
theorem prime_2969 : Nat.Prime 2969 := by
  apply certify 2969 3 12 [2, 2, 2, 7, 53] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_5939 : Nat.Prime 5939 := by
  apply certify 5939 2 13 [2, 2969] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, prime_2969]
  · decide +kernel
theorem prime_1389727 : Nat.Prime 1389727 := by
  apply certify 1389727 5 21 [2, 3, 3, 13, 5939] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_5939]
  · decide +kernel
theorem prime_83383621 : Nat.Prime 83383621 := by
  apply certify 83383621 2 27 [2, 2, 3, 5, 1389727] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_1389727]
  · decide +kernel
theorem prime_9998999888997998899 : Nat.Prime 9998999888997998899 := by
  apply certify 9998999888997998899 2 64 [2, 3, 3, 83383621, 6661979741] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_83383621, prime_6661979741]
  · decide +kernel
theorem prime_4108259 : Nat.Prime 4108259 := by
  apply certify 4108259 6 22 [2, 7, 7, 11, 37, 103] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_103]
  · decide +kernel
theorem prime_563546320067 : Nat.Prime 563546320067 := by
  apply certify 563546320067 2 40 [2, 107, 641, 4108259] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, prime_107, prime_641, prime_4108259]
  · decide +kernel
theorem prime_223 : Nat.Prime 223 := by
  apply certify 223 3 8 [2, 3, 37] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_7989899989999998899 : Nat.Prime 7989899989999998899 := by
  apply certify 7989899989999998899 2 63 [2, 83, 223, 383, 563546320067] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_223, prime_383, prime_563546320067]
  · decide +kernel
theorem prime_2539 : Nat.Prime 2539 := by
  apply certify 2539 2 12 [2, 3, 3, 3, 47] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_159632009 : Nat.Prime 159632009 := by
  apply certify 159632009 3 28 [2, 2, 2, 29, 271, 2539] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_271, prime_2539]
  · decide +kernel
theorem prime_3499 : Nat.Prime 3499 := by
  apply certify 3499 2 12 [2, 3, 11, 53] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_13997 : Nat.Prime 13997 := by
  apply certify 13997 2 14 [2, 2, 3499] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_3499]
  · decide +kernel
theorem prime_279941 : Nat.Prime 279941 := by
  apply certify 279941 2 19 [2, 2, 5, 13997] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_13997]
  · decide +kernel
theorem prime_10440679537 : Nat.Prime 10440679537 := by
  apply certify 10440679537 5 34 [2, 2, 2, 2, 3, 3, 7, 37, 279941] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_279941]
  · decide +kernel
theorem prime_9999999898898998999 : Nat.Prime 9999999898898998999 := by
  apply certify 9999999898898998999 3 64 [2, 3, 159632009, 10440679537] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_159632009, prime_10440679537]
  · decide +kernel
theorem prime_931193 : Nat.Prime 931193 := by
  apply certify 931193 3 20 [2, 2, 2, 17, 41, 167] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_167]
  · decide +kernel
theorem prime_55871581 : Nat.Prime 55871581 := by
  apply certify 55871581 2 26 [2, 2, 3, 5, 931193] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_931193]
  · decide +kernel
theorem prime_1789 : Nat.Prime 1789 := by
  apply certify 1789 6 11 [2, 2, 3, 149] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_149]
  · decide +kernel
theorem prime_2597629 : Nat.Prime 2597629 := by
  apply certify 2597629 7 22 [2, 2, 3, 11, 11, 1789] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_1789]
  · decide +kernel
theorem prime_9999997999989998999 : Nat.Prime 9999997999989998999 := by
  apply certify 9999997999989998999 11 64 [2, 47, 733, 2597629, 55871581] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_733, prime_2597629, prime_55871581]
  · decide +kernel
theorem prime_5644409 : Nat.Prime 5644409 := by
  apply certify 5644409 3 23 [2, 2, 2, 7, 7, 7, 11, 11, 17] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_2511247 : Nat.Prime 2511247 := by
  apply certify 2511247 5 22 [2, 3, 53, 53, 149] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_149]
  · decide +kernel
theorem prime_85047031008139 : Nat.Prime 85047031008139 := by
  apply certify 85047031008139 2 47 [2, 3, 2511247, 5644409] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_2511247, prime_5644409]
  · decide +kernel
theorem prime_19597 : Nat.Prime 19597 := by
  apply certify 19597 2 15 [2, 2, 3, 23, 71] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_9999999999998999899 : Nat.Prime 9999999999998999899 := by
  apply certify 9999999999998999899 2 64 [2, 3, 19597, 85047031008139] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_19597, prime_85047031008139]
  · decide +kernel
theorem prime_1151 : Nat.Prime 1151 := by
  apply certify 1151 17 11 [2, 5, 5, 23] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_6907 : Nat.Prime 6907 := by
  apply certify 6907 2 13 [2, 3, 1151] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_1151]
  · decide +kernel
theorem prime_491 : Nat.Prime 491 := by
  apply certify 491 2 9 [2, 5, 7, 7] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_2061932897 : Nat.Prime 2061932897 := by
  apply certify 2061932897 3 31 [2, 2, 2, 2, 2, 19, 491, 6907] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_491, prime_6907]
  · decide +kernel
theorem prime_10070480268949 : Nat.Prime 10070480268949 := by
  apply certify 10070480268949 2 44 [2, 2, 3, 11, 37, 2061932897] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_2061932897]
  · decide +kernel
theorem prime_9998999999999999999 : Nat.Prime 9998999999999999999 := by
  apply certify 9998999999999999999 19 64 [2, 17, 19, 29, 53, 10070480268949] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_10070480268949]
  · decide +kernel
theorem prime_124301 : Nat.Prime 124301 := by
  apply certify 124301 2 17 [2, 2, 5, 5, 11, 113] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_113]
  · decide +kernel
theorem prime_14418917 : Nat.Prime 14418917 := by
  apply certify 14418917 2 24 [2, 2, 29, 124301] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_124301]
  · decide +kernel
theorem prime_19379024449 : Nat.Prime 19379024449 := by
  apply certify 19379024449 13 35 [2, 2, 2, 2, 2, 2, 3, 7, 14418917] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_14418917]
  · decide +kernel
theorem prime_919 : Nat.Prime 919 := by
  apply certify 919 7 10 [2, 3, 3, 3, 17] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_3677 : Nat.Prime 3677 := by
  apply certify 3677 2 12 [2, 2, 919] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_919]
  · decide +kernel
theorem prime_98898988989979999999 : Nat.Prime 98898988989979999999 := by
  apply certify 98898988989979999999 3 67 [2, 3, 3, 83, 929, 3677, 19379024449] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_929, prime_3677, prime_19379024449]
  · decide +kernel
theorem prime_8353 : Nat.Prime 8353 := by
  apply certify 8353 5 14 [2, 2, 2, 2, 2, 3, 3, 29] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_11597 : Nat.Prime 11597 := by
  apply certify 11597 3 14 [2, 2, 13, 223] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_223]
  · decide +kernel
theorem prime_162359 : Nat.Prime 162359 := by
  apply certify 162359 7 18 [2, 7, 11597] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_11597]
  · decide +kernel
theorem prime_4050545970157 : Nat.Prime 4050545970157 := by
  apply certify 4050545970157 13 42 [2, 2, 3, 7, 43, 6907, 162359] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_6907, prime_162359]
  · decide +kernel
theorem prime_2368394734210499471 : Nat.Prime 2368394734210499471 := by
  apply certify 2368394734210499471 21 62 [2, 5, 7, 8353, 4050545970157] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_8353, prime_4050545970157]
  · decide +kernel
theorem prime_89998999899998979899 : Nat.Prime 89998999899998979899 := by
  apply certify 89998999899998979899 2 67 [2, 19, 2368394734210499471] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_2368394734210499471]
  · decide +kernel
theorem prime_1069 : Nat.Prime 1069 := by
  apply certify 1069 6 11 [2, 2, 3, 89] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_953 : Nat.Prime 953 := by
  apply certify 953 3 10 [2, 2, 2, 7, 17] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_224909 : Nat.Prime 224909 := by
  apply certify 224909 2 18 [2, 2, 59, 953] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_953]
  · decide +kernel
theorem prime_401 : Nat.Prime 401 := by
  apply certify 401 3 9 [2, 2, 2, 2, 5, 5] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_248621 : Nat.Prime 248621 := by
  apply certify 248621 2 18 [2, 2, 5, 31, 401] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_401]
  · decide +kernel
theorem prime_87999999999989999899 : Nat.Prime 87999999999989999899 := by
  apply certify 87999999999989999899 2 67 [2, 3, 131, 1069, 1873, 224909, 248621] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_131, prime_1069, prime_1873, prime_224909, prime_248621]
  · decide +kernel
theorem prime_65809 : Nat.Prime 65809 := by
  apply certify 65809 11 17 [2, 2, 2, 2, 3, 3, 457] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_457]
  · decide +kernel
theorem prime_32173 : Nat.Prime 32173 := by
  apply certify 32173 5 15 [2, 2, 3, 7, 383] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_383]
  · decide +kernel
theorem prime_367 : Nat.Prime 367 := by
  apply certify 367 6 9 [2, 3, 61] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_1901 : Nat.Prime 1901 := by
  apply certify 1901 2 11 [2, 2, 5, 5, 19] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_3803 : Nat.Prime 3803 := by
  apply certify 3803 2 12 [2, 1901] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, prime_1901]
  · decide +kernel
theorem prime_1072447 : Nat.Prime 1072447 := by
  apply certify 1072447 3 21 [2, 3, 47, 3803] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_3803]
  · decide +kernel
theorem prime_11807641471 : Nat.Prime 11807641471 := by
  apply certify 11807641471 6 34 [2, 3, 5, 367, 1072447] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_367, prime_1072447]
  · decide +kernel
theorem prime_99999999889999998989 : Nat.Prime 99999999889999998989 := by
  apply certify 99999999889999998989 2 67 [2, 2, 32173, 65809, 11807641471] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_32173, prime_65809, prime_11807641471]
  · decide +kernel
theorem prime_20939 : Nat.Prime 20939 := by
  apply certify 20939 2 15 [2, 19, 19, 29] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_3810899 : Nat.Prime 3810899 := by
  apply certify 3810899 6 22 [2, 7, 13, 20939] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_20939]
  · decide +kernel
theorem prime_7621799 : Nat.Prime 7621799 := by
  apply certify 7621799 11 23 [2, 3810899] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, prime_3810899]
  · decide +kernel
theorem prime_122649989509 : Nat.Prime 122649989509 := by
  apply certify 122649989509 7 37 [2, 2, 3, 3, 3, 149, 7621799] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_149, prime_7621799]
  · decide +kernel
theorem prime_10039 : Nat.Prime 10039 := by
  apply certify 10039 3 14 [2, 3, 7, 239] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_239]
  · decide +kernel
theorem prime_19700531914893617 : Nat.Prime 19700531914893617 := by
  apply certify 19700531914893617 3 55 [2, 2, 2, 2, 10039, 122649989509] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_10039, prime_122649989509]
  · decide +kernel
theorem prime_16666649999999999983 : Nat.Prime 16666649999999999983 := by
  apply certify 16666649999999999983 3 64 [2, 3, 3, 47, 19700531914893617] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_19700531914893617]
  · decide +kernel
theorem prime_99999899999999999899 : Nat.Prime 99999899999999999899 := by
  apply certify 99999899999999999899 2 67 [2, 3, 16666649999999999983] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_16666649999999999983]
  · decide +kernel
theorem prime_76081 : Nat.Prime 76081 := by
  apply certify 76081 7 17 [2, 2, 2, 2, 3, 5, 317] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_317]
  · decide +kernel
theorem prime_1289 : Nat.Prime 1289 := by
  apply certify 1289 6 11 [2, 2, 2, 7, 23] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_2063 : Nat.Prime 2063 := by
  apply certify 2063 5 12 [2, 1031] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, prime_1031]
  · decide +kernel
theorem prime_42547313 : Nat.Prime 42547313 := by
  apply certify 42547313 3 26 [2, 2, 2, 2, 1289, 2063] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_1289, prime_2063]
  · decide +kernel
theorem prime_91136344447 : Nat.Prime 91136344447 := by
  apply certify 91136344447 3 37 [2, 3, 3, 7, 17, 42547313] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_42547313]
  · decide +kernel
theorem prime_911363444471 : Nat.Prime 911363444471 := by
  apply certify 911363444471 7 40 [2, 5, 91136344447] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_91136344447]
  · decide +kernel
theorem prime_89999999999999999999 : Nat.Prime 89999999999999999999 := by
  apply certify 89999999999999999999 11 67 [2, 11, 59, 76081, 911363444471] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_76081, prime_911363444471]
  · decide +kernel
theorem prime_691941619 : Nat.Prime 691941619 := by
  apply certify 691941619 2 30 [2, 3, 3, 83, 197, 2351] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_197, prime_2351]
  · decide +kernel
theorem prime_15222715619 : Nat.Prime 15222715619 := by
  apply certify 15222715619 2 34 [2, 11, 691941619] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_691941619]
  · decide +kernel
theorem prime_31873 : Nat.Prime 31873 := by
  apply certify 31873 11 15 [2, 2, 2, 2, 2, 2, 2, 3, 83] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_24223481 : Nat.Prime 24223481 := by
  apply certify 24223481 3 25 [2, 2, 2, 5, 19, 31873] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_31873]
  · decide +kernel
theorem prime_988979889999999799999 : Nat.Prime 988979889999999799999 := by
  apply certify 988979889999999799999 3 70 [2, 3, 3, 149, 24223481, 15222715619] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_149, prime_24223481, prime_15222715619]
  · decide +kernel
theorem prime_643 : Nat.Prime 643 := by
  apply certify 643 11 10 [2, 3, 107] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_107]
  · decide +kernel
theorem prime_7717 : Nat.Prime 7717 := by
  apply certify 7717 2 13 [2, 2, 3, 643] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_643]
  · decide +kernel
theorem prime_30869 : Nat.Prime 30869 := by
  apply certify 30869 2 15 [2, 2, 7717] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_7717]
  · decide +kernel
theorem prime_337 : Nat.Prime 337 := by
  apply certify 337 10 9 [2, 2, 2, 2, 3, 7] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_3371 : Nat.Prime 3371 := by
  apply certify 3371 2 12 [2, 5, 337] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_337]
  · decide +kernel
theorem prime_18648373 : Nat.Prime 18648373 := by
  apply certify 18648373 2 25 [2, 2, 3, 461, 3371] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_461, prime_3371]
  · decide +kernel
theorem prime_39679 : Nat.Prime 39679 := by
  apply certify 39679 6 16 [2, 3, 17, 389] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_389]
  · decide +kernel
theorem prime_2959795169069 : Nat.Prime 2959795169069 := by
  apply certify 2959795169069 2 42 [2, 2, 39679, 18648373] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_39679, prime_18648373]
  · decide +kernel
theorem prime_5919590338139 : Nat.Prime 5919590338139 := by
  apply certify 5919590338139 2 43 [2, 2959795169069] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, prime_2959795169069]
  · decide +kernel
theorem prime_799999969899999998999 : Nat.Prime 799999969899999998999 := by
  apply certify 799999969899999998999 7 70 [2, 11, 199, 30869, 5919590338139] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_199, prime_30869, prime_5919590338139]
  · decide +kernel
theorem prime_1385801 : Nat.Prime 1385801 := by
  apply certify 1385801 15 21 [2, 2, 2, 5, 5, 13, 13, 41] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_87691 : Nat.Prime 87691 := by
  apply certify 87691 7 17 [2, 3, 5, 37, 79] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_331 : Nat.Prime 331 := by
  apply certify 331 3 9 [2, 3, 5, 11] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_450161 : Nat.Prime 450161 := by
  apply certify 450161 6 19 [2, 2, 2, 2, 5, 17, 331] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_331]
  · decide +kernel
theorem prime_1234341463 : Nat.Prime 1234341463 := by
  apply certify 1234341463 3 31 [2, 3, 457, 450161] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_457, prime_450161]
  · decide +kernel
theorem prime_899999899899899899999 : Nat.Prime 899999899899899899999 := by
  apply certify 899999899899899899999 3 70 [2, 3, 87691, 1385801, 1234341463] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_87691, prime_1385801, prime_1234341463]
  · decide +kernel
theorem prime_673 : Nat.Prime 673 := by
  apply certify 673 5 10 [2, 2, 2, 2, 2, 3, 7] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_2063797 : Nat.Prime 2063797 := by
  apply certify 2063797 2 21 [2, 2, 3, 7, 79, 311] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_311]
  · decide +kernel
theorem prime_3429258753923 : Nat.Prime 3429258753923 := by
  apply certify 3429258753923 2 42 [2, 19, 73, 599, 2063797] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_599, prime_2063797]
  · decide +kernel
theorem prime_249999999999949749997 : Nat.Prime 249999999999949749997 := by
  apply certify 249999999999949749997 2 68 [2, 2, 3, 3, 3, 17, 59, 673, 3429258753923] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_673, prime_3429258753923]
  · decide +kernel
theorem prime_999999999999798999989 : Nat.Prime 999999999999798999989 := by
  apply certify 999999999999798999989 2 70 [2, 2, 249999999999949749997] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_249999999999949749997]
  · decide +kernel
theorem prime_947 : Nat.Prime 947 := by
  apply certify 947 2 10 [2, 11, 43] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_1489 : Nat.Prime 1489 := by
  apply certify 1489 14 11 [2, 2, 2, 2, 3, 31] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_8419 : Nat.Prime 8419 := by
  apply certify 8419 3 14 [2, 3, 23, 61] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_7257179 : Nat.Prime 7257179 := by
  apply certify 7257179 2 23 [2, 431, 8419] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, prime_431, prime_8419]
  · decide +kernel
theorem prime_101600507 : Nat.Prime 101600507 := by
  apply certify 101600507 2 27 [2, 7, 7257179] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_7257179]
  · decide +kernel
theorem prime_4546013085209 : Nat.Prime 4546013085209 := by
  apply certify 4546013085209 3 43 [2, 2, 2, 7, 17, 47, 101600507] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_101600507]
  · decide +kernel
theorem prime_13538026967752403 : Nat.Prime 13538026967752403 := by
  apply certify 13538026967752403 2 54 [2, 1489, 4546013085209] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, prime_1489, prime_4546013085209]
  · decide +kernel
theorem prime_999999899999998999999 : Nat.Prime 999999899999998999999 := by
  apply certify 999999899999998999999 7 70 [2, 3, 13, 947, 13538026967752403] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_947, prime_13538026967752403]
  · decide +kernel
theorem prime_10333 : Nat.Prime 10333 := by
  apply certify 10333 5 14 [2, 2, 3, 3, 7, 41] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_3625643041 : Nat.Prime 3625643041 := by
  apply certify 3625643041 7 32 [2, 2, 2, 2, 2, 3, 5, 17, 43, 10333] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_10333]
  · decide +kernel
theorem prime_1973 : Nat.Prime 1973 := by
  apply certify 1973 2 11 [2, 2, 17, 29] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_3947 : Nat.Prime 3947 := by
  apply certify 3947 2 12 [2, 1973] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, prime_1973]
  · decide +kernel
theorem prime_118411 : Nat.Prime 118411 := by
  apply certify 118411 2 17 [2, 3, 5, 3947] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_3947]
  · decide +kernel
theorem prime_1420933 : Nat.Prime 1420933 := by
  apply certify 1420933 6 21 [2, 2, 3, 118411] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_118411]
  · decide +kernel
theorem prime_989999999999999999999 : Nat.Prime 989999999999999999999 := by
  apply certify 989999999999999999999 14 70 [2, 13, 19, 389, 1420933, 3625643041] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_389, prime_1420933, prime_3625643041]
  · decide +kernel
theorem prime_593 : Nat.Prime 593 := by
  apply certify 593 3 10 [2, 2, 2, 2, 37] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_5689 : Nat.Prime 5689 := by
  apply certify 5689 11 13 [2, 2, 2, 3, 3, 79] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_467 : Nat.Prime 467 := by
  apply certify 467 2 9 [2, 233] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, prime_233]
  · decide +kernel
theorem prime_181 : Nat.Prime 181 := by
  apply certify 181 2 8 [2, 2, 3, 3, 5] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_1049 : Nat.Prime 1049 := by
  apply certify 1049 3 11 [2, 2, 2, 131] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_131]
  · decide +kernel
theorem prime_2173114311874477 : Nat.Prime 2173114311874477 := by
  apply certify 2173114311874477 2 51 [2, 2, 3, 181, 359, 467, 1049, 5689] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_181, prime_359, prime_467, prime_1049, prime_5689]
  · decide +kernel
theorem prime_843168353007297077 : Nat.Prime 843168353007297077 := by
  apply certify 843168353007297077 2 60 [2, 2, 97, 2173114311874477] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_2173114311874477]
  · decide +kernel
theorem prime_8999978999999888999899 : Nat.Prime 8999978999999888999899 := by
  apply certify 8999978999999888999899 2 73 [2, 3, 3, 593, 843168353007297077] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_593, prime_843168353007297077]
  · decide +kernel
theorem prime_683 : Nat.Prime 683 := by
  apply certify 683 5 10 [2, 11, 31] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_1751213 : Nat.Prime 1751213 := by
  apply certify 1751213 2 21 [2, 2, 641, 683] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_641, prime_683]
  · decide +kernel
theorem prime_171068993119 : Nat.Prime 171068993119 := by
  apply certify 171068993119 3 38 [2, 3, 3, 3, 3, 3, 3, 67, 1751213] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_1751213]
  · decide +kernel
theorem prime_19159727229329 : Nat.Prime 19159727229329 := by
  apply certify 19159727229329 3 45 [2, 2, 2, 2, 7, 171068993119] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_171068993119]
  · decide +kernel
theorem prime_32917 : Nat.Prime 32917 := by
  apply certify 32917 2 16 [2, 2, 3, 13, 211] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_211]
  · decide +kernel
theorem prime_1975021 : Nat.Prime 1975021 := by
  apply certify 1975021 6 21 [2, 2, 3, 5, 32917] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_32917]
  · decide +kernel
theorem prime_454090363586359090909 : Nat.Prime 454090363586359090909 := by
  apply certify 454090363586359090909 6 69 [2, 2, 3, 1975021, 19159727229329] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_1975021, prime_19159727229329]
  · decide +kernel
theorem prime_9989987998899899999999 : Nat.Prime 9989987998899899999999 := by
  apply certify 9989987998899899999999 7 74 [2, 11, 454090363586359090909] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_454090363586359090909]
  · decide +kernel
theorem prime_50923 : Nat.Prime 50923 := by
  apply certify 50923 2 16 [2, 3, 3, 3, 23, 41] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_1553 : Nat.Prime 1553 := by
  apply certify 1553 3 11 [2, 2, 2, 2, 97] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_37273 : Nat.Prime 37273 := by
  apply certify 37273 5 16 [2, 2, 2, 3, 1553] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_1553]
  · decide +kernel
theorem prime_702279602231 : Nat.Prime 702279602231 := by
  apply certify 702279602231 7 40 [2, 5, 37, 37273, 50923] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_37273, prime_50923]
  · decide +kernel
theorem prime_35729 : Nat.Prime 35729 := by
  apply certify 35729 3 16 [2, 2, 2, 2, 7, 11, 29] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_213587963 : Nat.Prime 213587963 := by
  apply certify 213587963 2 28 [2, 7, 7, 61, 35729] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_35729]
  · decide +kernel
theorem prime_9899898999999989999899 : Nat.Prime 9899898999999989999899 := by
  apply certify 9899898999999989999899 3 74 [2, 3, 11, 213587963, 702279602231] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_213587963, prime_702279602231]
  · decide +kernel
theorem prime_1427 : Nat.Prime 1427 := by
  apply certify 1427 2 11 [2, 23, 31] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_19979 : Nat.Prime 19979 := by
  apply certify 19979 2 15 [2, 7, 1427] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_1427]
  · decide +kernel
theorem prime_82872893 : Nat.Prime 82872893 := by
  apply certify 82872893 2 27 [2, 2, 17, 61, 19979] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_19979]
  · decide +kernel
theorem prime_773 : Nat.Prime 773 := by
  apply certify 773 2 10 [2, 2, 193] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_193]
  · decide +kernel
theorem prime_15461 : Nat.Prime 15461 := by
  apply certify 15461 2 14 [2, 2, 5, 773] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_773]
  · decide +kernel
theorem prime_17625541 : Nat.Prime 17625541 := by
  apply certify 17625541 2 25 [2, 2, 3, 5, 19, 15461] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_15461]
  · decide +kernel
theorem prime_4640981200711 : Nat.Prime 4640981200711 := by
  apply certify 4640981200711 3 43 [2, 3, 5, 67, 131, 17625541] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_131, prime_17625541]
  · decide +kernel
theorem prime_9999899999999889899999 : Nat.Prime 9999899999999889899999 := by
  apply certify 9999899999999889899999 7 74 [2, 13, 82872893, 4640981200711] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_82872893, prime_4640981200711]
  · decide +kernel
theorem prime_39079 : Nat.Prime 39079 := by
  apply certify 39079 3 16 [2, 3, 3, 13, 167] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_167]
  · decide +kernel
theorem prime_25010561 : Nat.Prime 25010561 := by
  apply certify 25010561 6 25 [2, 2, 2, 2, 2, 2, 2, 5, 39079] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_39079]
  · decide +kernel
theorem prime_4637 : Nat.Prime 4637 := by
  apply certify 4637 2 13 [2, 2, 19, 61] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_27823 : Nat.Prime 27823 := by
  apply certify 27823 6 15 [2, 3, 4637] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_4637]
  · decide +kernel
theorem prime_163416888059 : Nat.Prime 163416888059 := by
  apply certify 163416888059 2 38 [2, 31, 61, 1553, 27823] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_1553, prime_27823]
  · decide +kernel
theorem prime_8999899999999999999999 : Nat.Prime 8999899999999999999999 := by
  apply certify 8999899999999999999999 3 73 [2, 3, 367, 25010561, 163416888059] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_367, prime_25010561, prime_163416888059]
  · decide +kernel
theorem prime_46273 : Nat.Prime 46273 := by
  apply certify 46273 5 16 [2, 2, 2, 2, 2, 2, 3, 241] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_241]
  · decide +kernel
theorem prime_64951 : Nat.Prime 64951 := by
  apply certify 64951 3 16 [2, 3, 5, 5, 433] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_433]
  · decide +kernel
theorem prime_439 : Nat.Prime 439 := by
  apply certify 439 15 9 [2, 3, 73] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_285134891 : Nat.Prime 285134891 := by
  apply certify 285134891 6 29 [2, 5, 439, 64951] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_439, prime_64951]
  · decide +kernel
theorem prime_9998999999999999999999 : Nat.Prime 9998999999999999999999 := by
  apply certify 9998999999999999999999 14 74 [2, 13, 41, 79, 8999, 46273, 285134891] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_8999, prime_46273, prime_285134891]
  · decide +kernel
theorem prime_36761 : Nat.Prime 36761 := by
  apply certify 36761 6 16 [2, 2, 2, 5, 919] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_919]
  · decide +kernel
theorem prime_73523 : Nat.Prime 73523 := by
  apply certify 73523 2 17 [2, 36761] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, prime_36761]
  · decide +kernel
theorem prime_147047 : Nat.Prime 147047 := by
  apply certify 147047 5 18 [2, 73523] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, prime_73523]
  · decide +kernel
theorem prime_1992877 : Nat.Prime 1992877 := by
  apply certify 1992877 2 21 [2, 2, 3, 17, 9769] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_9769]
  · decide +kernel
theorem prime_157 : Nat.Prime 157 := by
  apply certify 157 5 8 [2, 2, 3, 13] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_4523 : Nat.Prime 4523 := by
  apply certify 4523 5 13 [2, 7, 17, 19] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_162829 : Nat.Prime 162829 := by
  apply certify 162829 2 18 [2, 2, 3, 3, 4523] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, prime_4523]
  · decide +kernel
theorem prime_3582239 : Nat.Prime 3582239 := by
  apply certify 3582239 11 22 [2, 11, 162829] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_162829]
  · decide +kernel
theorem prime_4944383272216666666111 : Nat.Prime 4944383272216666666111 := by
  apply certify 4944383272216666666111 6 73 [2, 3, 5, 157, 147047, 1992877, 3582239] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_157, prime_147047, prime_1992877, prime_3582239]
  · decide +kernel
theorem prime_88998898899899999989999 : Nat.Prime 88998898899899999989999 := by
  apply certify 88998898899899999989999 6 77 [2, 3, 3, 4944383272216666666111] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_4944383272216666666111]
  · decide +kernel
theorem prime_839 : Nat.Prime 839 := by
  apply certify 839 11 10 [2, 419] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, prime_419]
  · decide +kernel
theorem prime_51503 : Nat.Prime 51503 := by
  apply certify 51503 5 16 [2, 11, 2341] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_2341]
  · decide +kernel
theorem prime_2633 : Nat.Prime 2633 := by
  apply certify 2633 3 12 [2, 2, 2, 7, 47] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, by norm_num, by norm_num]
  · decide +kernel
theorem prime_20921819 : Nat.Prime 20921819 := by
  apply certify 20921819 2 25 [2, 29, 137, 2633] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, prime_137, prime_2633]
  · decide +kernel
theorem prime_44949994494499999999499 : Nat.Prime 44949994494499999999499 := by
  apply certify 44949994494499999999499 2 76 [2, 23, 37, 131, 223, 839, 51503, 20921819] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [by norm_num, by norm_num, by norm_num, prime_131, prime_223, prime_839, prime_51503, prime_20921819]
  · decide +kernel
theorem prime_89899988988999999998999 : Nat.Prime 89899988988999999998999 := by
  apply certify 89899988988999999998999 13 77 [2, 44949994494499999999499] (by norm_num) (by decide +kernel) (by decide +kernel)
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    exacts [by norm_num, prime_44949994494499999999499]
  · decide +kernel
end OMA.Aux_oeis_a067523_R1_H1

open OMA.Aux_oeis_a067523_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a067523_R1.H1 := by
  intro s h2 h200 hadm
  interval_cases s
  · exact ⟨2, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact ⟨13, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by norm_num⟩
  · omega
  · exact ⟨7, by norm_num, by norm_num⟩
  · exact ⟨17, by norm_num, by norm_num⟩
  · omega
  · exact ⟨19, by norm_num, by norm_num⟩
  · exact ⟨29, by norm_num, by norm_num⟩
  · omega
  · exact ⟨67, by norm_num, by norm_num⟩
  · exact ⟨59, by norm_num, by norm_num⟩
  · omega
  · exact ⟨79, by norm_num, by norm_num⟩
  · exact ⟨89, by norm_num, by norm_num⟩
  · omega
  · exact ⟨199, prime_199, by norm_num⟩
  · exact ⟨389, prime_389, by norm_num⟩
  · omega
  · exact ⟨499, prime_499, by norm_num⟩
  · exact ⟨599, prime_599, by norm_num⟩
  · omega
  · exact ⟨997, prime_997, by norm_num⟩
  · exact ⟨1889, prime_1889, by norm_num⟩
  · omega
  · exact ⟨1999, prime_1999, by norm_num⟩
  · exact ⟨2999, prime_2999, by norm_num⟩
  · omega
  · exact ⟨4999, prime_4999, by norm_num⟩
  · exact ⟨6899, prime_6899, by norm_num⟩
  · omega
  · exact ⟨17989, prime_17989, by norm_num⟩
  · exact ⟨8999, prime_8999, by norm_num⟩
  · omega
  · exact ⟨29989, prime_29989, by norm_num⟩
  · exact ⟨39989, prime_39989, by norm_num⟩
  · omega
  · exact ⟨49999, prime_49999, by norm_num⟩
  · exact ⟨88997, prime_88997, by norm_num⟩
  · omega
  · exact ⟨79999, prime_79999, by norm_num⟩
  · exact ⟨99989, prime_99989, by norm_num⟩
  · omega
  · exact ⟨689779, prime_689779, by norm_num⟩
  · exact ⟨789977, prime_789977, by norm_num⟩
  · omega
  · exact ⟨888799, prime_888799, by norm_num⟩
  · exact ⟨998897, prime_998897, by norm_num⟩
  · omega
  · exact ⟨998989, prime_998989, by norm_num⟩
  · exact ⟨989999, prime_989999, by norm_num⟩
  · omega
  · exact ⟨9977887, prime_9977887, by norm_num⟩
  · exact ⟨8778899, prime_8778899, by norm_num⟩
  · omega
  · exact ⟨8897989, prime_8897989, by norm_num⟩
  · exact ⟨9969899, prime_9969899, by norm_num⟩
  · omega
  · exact ⟨8989999, prime_8989999, by norm_num⟩
  · exact ⟨9899999, prime_9899999, by norm_num⟩
  · omega
  · exact ⟨68879989, prime_68879989, by norm_num⟩
  · exact ⟨79888799, prime_79888799, by norm_num⟩
  · omega
  · exact ⟨98897899, prime_98897899, by norm_num⟩
  · exact ⟨78998999, prime_78998999, by norm_num⟩
  · omega
  · exact ⟨699788977, prime_699788977, by norm_num⟩
  · exact ⟨99899999, prime_99899999, by norm_num⟩
  · omega
  · exact ⟨699897997, prime_699897997, by norm_num⟩
  · exact ⟨889879889, prime_889879889, by norm_num⟩
  · omega
  · exact ⟨988899889, prime_988899889, by norm_num⟩
  · exact ⟨898799999, prime_898799999, by norm_num⟩
  · omega
  · exact ⟨898999999, prime_898999999, by norm_num⟩
  · exact ⟨998999999, prime_998999999, by norm_num⟩
  · omega
  · exact ⟨8799997879, prime_8799997879, by norm_num⟩
  · exact ⟨9899987987, prime_9899987987, by norm_num⟩
  · omega
  · exact ⟨9999789979, prime_9999789979, by norm_num⟩
  · exact ⟨9999996899, prime_9999996899, by norm_num⟩
  · omega
  · exact ⟨9899989999, prime_9899989999, by norm_num⟩
  · exact ⟨89987789897, prime_89987789897, by norm_num⟩
  · omega
  · exact ⟨79789998997, prime_79789998997, by norm_num⟩
  · exact ⟨99999797789, prime_99999797789, by norm_num⟩
  · omega
  · exact ⟨89998888999, prime_89998888999, by norm_num⟩
  · exact ⟨99989897999, prime_99989897999, by norm_num⟩
  · omega
  · exact ⟨99899998999, prime_99899998999, by norm_num⟩
  · exact ⟨99989999999, prime_99989999999, by norm_num⟩
  · omega
  · exact ⟨978899899699, prime_978899899699, by norm_num⟩
  · exact ⟨999999879887, prime_999999879887, by norm_num⟩
  · omega
  · exact ⟨998899988899, prime_998899988899, by norm_num⟩
  · exact ⟨899798999999, prime_899798999999, by norm_num⟩
  · omega
  · exact ⟨999998999899, prime_999998999899, by norm_num⟩
  · exact ⟨999998999999, prime_999998999999, by norm_num⟩
  · omega
  · exact ⟨8997987989989, prime_8997987989989, by norm_num⟩
  · exact ⟨9999887989979, prime_9999887989979, by norm_num⟩
  · omega
  · exact ⟨8998999988989, prime_8998999988989, by norm_num⟩
  · exact ⟨9999997997999, prime_9999997997999, by norm_num⟩
  · omega
  · exact ⟨9998899999999, prime_9998899999999, by norm_num⟩
  · exact ⟨88899589989989, prime_88899589989989, by norm_num⟩
  · omega
  · exact ⟨98998898899897, prime_98998898899897, by norm_num⟩
  · exact ⟨88989999899897, prime_88989999899897, by norm_num⟩
  · omega
  · exact ⟨88989899999989, prime_88989899999989, by norm_num⟩
  · exact ⟨98999799989999, prime_98999799989999, by norm_num⟩
  · omega
  · exact ⟨99999899989999, prime_99999899989999, by norm_num⟩
  · exact ⟨99999999899999, prime_99999999899999, by norm_num⟩
  · omega
  · exact ⟨887979889999999, prime_887979889999999, by norm_num⟩
  · exact ⟨899889999887999, prime_899889999887999, by norm_num⟩
  · omega
  · exact ⟨999998879999989, prime_999998879999989, by norm_num⟩
  · exact ⟨999989988998999, prime_999989988998999, by norm_num⟩
  · omega
  · exact ⟨999999899989999, prime_999999899989999, by norm_num⟩
  · exact ⟨999999899999999, prime_999999899999999, by norm_num⟩
  · omega
  · exact ⟨9798879898999999, prime_9798879898999999, by norm_num⟩
  · exact ⟨9989997898979999, prime_9989997898979999, by norm_num⟩
  · omega
  · exact ⟨8998999898989999, prime_8998999898989999, by norm_num⟩
  · exact ⟨9999988899999899, prime_9999988899999899, by norm_num⟩
  · omega
  · exact ⟨9999979999999999, prime_9999979999999999, by norm_num⟩
  · exact ⟨9999999999989999, prime_9999999999989999, by norm_num⟩
  · omega
  · exact ⟨89989899997997899, prime_89989899997997899, by norm_num⟩
  · exact ⟨88999899889989899, prime_88999899889989899, by norm_num⟩
  · omega
  · exact ⟨89998999999888999, prime_89998999999888999, by norm_num⟩
  · exact ⟨99999989899898999, prime_99999989899898999, by norm_num⟩
  · omega
  · exact ⟨99999999999889999, prime_99999999999889999, by norm_num⟩
  · exact ⟨99999999999899999, prime_99999999999899999, by norm_num⟩
  · omega
  · exact ⟨989798999899899979, prime_989798999899899979, by norm_num⟩
  · exact ⟨899899989988998989, prime_899899989988998989, by norm_num⟩
  · omega
  · exact ⟨898898999998999999, prime_898898999998999999, by norm_num⟩
  · exact ⟨988999989999989999, prime_988999989999989999, by norm_num⟩
  · omega
  · exact ⟨998999899999999999, prime_998999899999999999, by norm_num⟩
  · exact ⟨999998999999999999, prime_999998999999999999, by norm_num⟩
  · omega
  · exact ⟨9998999888997998899, prime_9998999888997998899, by norm_num⟩
  · exact ⟨7989899989999998899, prime_7989899989999998899, by norm_num⟩
  · omega
  · exact ⟨9999999898898998999, prime_9999999898898998999, by norm_num⟩
  · exact ⟨9999997999989998999, prime_9999997999989998999, by norm_num⟩
  · omega
  · exact ⟨9999999999998999899, prime_9999999999998999899, by norm_num⟩
  · exact ⟨9998999999999999999, prime_9998999999999999999, by norm_num⟩
  · omega
  · exact ⟨98898988989979999999, prime_98898988989979999999, by norm_num⟩
  · exact ⟨89998999899998979899, prime_89998999899998979899, by norm_num⟩
  · omega
  · exact ⟨87999999999989999899, prime_87999999999989999899, by norm_num⟩
  · exact ⟨99999999889999998989, prime_99999999889999998989, by norm_num⟩
  · omega
  · exact ⟨99999899999999999899, prime_99999899999999999899, by norm_num⟩
  · exact ⟨89999999999999999999, prime_89999999999999999999, by norm_num⟩
  · omega
  · exact ⟨988979889999999799999, prime_988979889999999799999, by norm_num⟩
  · exact ⟨799999969899999998999, prime_799999969899999998999, by norm_num⟩
  · omega
  · exact ⟨899999899899899899999, prime_899999899899899899999, by norm_num⟩
  · exact ⟨999999999999798999989, prime_999999999999798999989, by norm_num⟩
  · omega
  · exact ⟨999999899999998999999, prime_999999899999998999999, by norm_num⟩
  · exact ⟨989999999999999999999, prime_989999999999999999999, by norm_num⟩
  · omega
  · exact ⟨8999978999999888999899, prime_8999978999999888999899, by norm_num⟩
  · exact ⟨9989987998899899999999, prime_9989987998899899999999, by norm_num⟩
  · omega
  · exact ⟨9899898999999989999899, prime_9899898999999989999899, by norm_num⟩
  · exact ⟨9999899999999889899999, prime_9999899999999889899999, by norm_num⟩
  · omega
  · exact ⟨8999899999999999999999, prime_8999899999999999999999, by norm_num⟩
  · exact ⟨9998999999999999999999, prime_9998999999999999999999, by norm_num⟩
  · omega
  · exact ⟨88998898899899999989999, prime_88998898899899999989999, by norm_num⟩
  · exact ⟨89899988988999999998999, prime_89899988988999999998999, by norm_num⟩
