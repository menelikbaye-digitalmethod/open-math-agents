import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H2_R1

/-! Eight prime indices are incompatible with the exact 61,71,127 residual equation.
The proof follows divisors of the whole cyclotomic quotient. At 739 and 2029
a second seed divisor exceeds the remaining ternary valuation budget.
The Lucas certificates for large source primes use the local 31,47 prime-index sieve. -/

namespace OMA.Eleven47Pow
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

end OMA.Eleven47Pow

namespace OMA.Eleven47Pratt
open OMA.Eleven47Pow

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


end OMA.Eleven47Pratt

namespace OMA.Eleven47Certs
open OMA.Eleven47Pratt

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c2 : Nat.Prime 2 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c3 : Nat.Prime 3 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c5 : Nat.Prime 5 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c7 : Nat.Prime 7 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c11 : Nat.Prime 11 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c13 : Nat.Prime 13 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c17 : Nat.Prime 17 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c19 : Nat.Prime 19 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c23 : Nat.Prime 23 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c29 : Nat.Prime 29 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c31 : Nat.Prime 31 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c37 : Nat.Prime 37 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c41 : Nat.Prime 41 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c43 : Nat.Prime 43 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c47 : Nat.Prime 47 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c53 : Nat.Prime 53 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c61 : Nat.Prime 61 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c67 : Nat.Prime 67 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c97 : Nat.Prime 97 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c103 : Nat.Prime 103 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c113 : Nat.Prime 113 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c127 : Nat.Prime 127 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c197 : Nat.Prime 197 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c281 : Nat.Prime 281 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c421 : Nat.Prime 421 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c431 : Nat.Prime 431 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c659 : Nat.Prime 659 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c773 : Nat.Prime 773 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c887 : Nat.Prime 887 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c1049 : Nat.Prime 1049 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c1129 : Nat.Prime 1129 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c2437 : Nat.Prime 2437 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c2711 : Nat.Prime 2711 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c3373 : Nat.Prime 3373 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c3919 : Nat.Prime 3919 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c5527 : Nat.Prime 5527 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c12437 : Nat.Prime 12437 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c14303 : Nat.Prime 14303 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c15809 : Nat.Prime 15809 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c19267 : Nat.Prime 19267 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c21397 : Nat.Prime 21397 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c28607 : Nat.Prime 28607 := by norm_num

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c77069 : Nat.Prime 77069 := by
  apply certify 77069 2 17 [2,2,19267] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,19267]:List ℕ), q=2 ∨ q=19267 := by decide +kernel
    rcases h q mem with rfl|rfl
    · exact c2
    · exact c19267
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c85819 : Nat.Prime 85819 := by
  apply certify 85819 2 17 [2,3,14303] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,3,14303]:List ℕ), q=2 ∨ q=3 ∨ q=14303 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c14303
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c214457 : Nat.Prime 214457 := by
  apply certify 214457 6 18 [2,2,2,11,2437] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,11,2437]:List ℕ), q=2 ∨ q=11 ∨ q=2437 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl
    · exact c2
    · exact c11
    · exact c2437
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c647617 : Nat.Prime 647617 := by
  apply certify 647617 15 20 [2,2,2,2,2,2,3,3373] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,2,3,3373]:List ℕ), q=2 ∨ q=3 ∨ q=3373 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c3373
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c2054113 : Nat.Prime 2054113 := by
  apply certify 2054113 5 21 [2,2,2,2,2,3,21397] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,3,21397]:List ℕ), q=2 ∨ q=3 ∨ q=21397 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c21397
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c2371351 : Nat.Prime 2371351 := by
  apply certify 2371351 3 22 [2,3,5,5,15809] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,3,5,5,15809]:List ℕ), q=2 ∨ q=3 ∨ q=5 ∨ q=15809 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c5
    · exact c15809
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c2690041 : Nat.Prime 2690041 := by
  apply certify 2690041 11 22 [2,2,2,3,5,29,773] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,3,5,29,773]:List ℕ), q=2 ∨ q=3 ∨ q=5 ∨ q=29 ∨ q=773 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c5
    · exact c29
    · exact c773
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c20597041 : Nat.Prime 20597041 := by
  apply certify 20597041 7 25 [2,2,2,2,3,3,5,28607] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,3,3,5,28607]:List ℕ), q=2 ∨ q=3 ∨ q=5 ∨ q=28607 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c5
    · exact c28607
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c24649357 : Nat.Prime 24649357 := by
  apply certify 24649357 2 25 [2,2,3,2054113] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,3,2054113]:List ℕ), q=2 ∨ q=3 ∨ q=2054113 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c2054113
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c30237091 : Nat.Prime 30237091 := by
  apply certify 30237091 2 25 [2,3,5,13,31,41,61] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,3,5,13,31,41,61]:List ℕ), q=2 ∨ q=3 ∨ q=5 ∨ q=13 ∨ q=31 ∨ q=41 ∨ q=61 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c5
    · exact c13
    · exact c31
    · exact c41
    · exact c61
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c59593691 : Nat.Prime 59593691 := by
  apply certify 59593691 2 26 [2,5,13,19,23,1049] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,5,13,19,23,1049]:List ℕ), q=2 ∨ q=5 ∨ q=13 ∨ q=19 ∨ q=23 ∨ q=1049 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c5
    · exact c13
    · exact c19
    · exact c23
    · exact c1049
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c212312431 : Nat.Prime 212312431 := by
  apply certify 212312431 3 28 [2,3,3,5,11,214457] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,3,3,5,11,214457]:List ℕ), q=2 ∨ q=3 ∨ q=5 ∨ q=11 ∨ q=214457 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c5
    · exact c11
    · exact c214457
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c205719441953 : Nat.Prime 205719441953 := by
  apply certify 205719441953 3 38 [2,2,2,2,2,2711,2371351] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,2711,2371351]:List ℕ), q=2 ∨ q=2711 ∨ q=2371351 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl
    · exact c2
    · exact c2711
    · exact c2371351
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c7070469846317 : Nat.Prime 7070469846317 := by
  apply certify 7070469846317 2 43 [2,2,85819,20597041] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,85819,20597041]:List ℕ), q=2 ∨ q=85819 ∨ q=20597041 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl
    · exact c2
    · exact c85819
    · exact c20597041
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c195748758767437 : Nat.Prime 195748758767437 := by
  apply certify 195748758767437 5 48 [2,2,3,7,30237091,77069] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,3,7,30237091,77069]:List ℕ), q=2 ∨ q=3 ∨ q=7 ∨ q=77069 ∨ q=30237091 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c7
    · exact c77069
    · exact c30237091
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c4382485688481880477 : Nat.Prime 4382485688481880477 := by
  apply certify 4382485688481880477 5 62 [2,2,3,7,7,7,47,97,3919,59593691] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,3,7,7,7,47,97,3919,59593691]:List ℕ), q=2 ∨ q=3 ∨ q=7 ∨ q=47 ∨ q=97 ∨ q=3919 ∨ q=59593691 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c7
    · exact c47
    · exact c97
    · exact c3919
    · exact c59593691
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c601209015715120237651 : Nat.Prime 601209015715120237651 := by
  apply certify 601209015715120237651 3 70 [2,3,3,5,5,127,659,647617,24649357] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,3,3,5,5,127,659,647617,24649357]:List ℕ), q=2 ∨ q=3 ∨ q=5 ∨ q=127 ∨ q=659 ∨ q=647617 ∨ q=24649357 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c5
    · exact c127
    · exact c659
    · exact c647617
    · exact c24649357
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c4664179543917902803696459 : Nat.Prime 4664179543917902803696459 := by
  apply certify 4664179543917902803696459 3 82 [2,3,3,431,601209015715120237651] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,3,3,431,601209015715120237651]:List ℕ), q=2 ∨ q=3 ∨ q=431 ∨ q=601209015715120237651 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c431
    · exact c601209015715120237651
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c6542463879821190980177083 : Nat.Prime 6542463879821190980177083 := by
  apply certify 6542463879821190980177083 2 83 [2,3,3,197,421,4382485688481880477] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,3,3,197,421,4382485688481880477]:List ℕ), q=2 ∨ q=3 ∨ q=197 ∨ q=421 ∨ q=4382485688481880477 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c3
    · exact c197
    · exact c421
    · exact c4382485688481880477
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c143934205356066201563895827 : Nat.Prime 143934205356066201563895827 := by
  apply certify 143934205356066201563895827 2 87 [2,11,6542463879821190980177083] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,11,6542463879821190980177083]:List ℕ), q=2 ∨ q=11 ∨ q=6542463879821190980177083 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl
    · exact c2
    · exact c11
    · exact c6542463879821190980177083
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c248411481702484405280107514962673 : Nat.Prime 248411481702484405280107514962673 := by
  apply certify 248411481702484405280107514962673 3 108 [2,2,2,2,31,12437,205719441953,195748758767437] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,31,12437,205719441953,195748758767437]:List ℕ), q=2 ∨ q=31 ∨ q=12437 ∨ q=205719441953 ∨ q=195748758767437 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c31
    · exact c12437
    · exact c205719441953
    · exact c195748758767437
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 : Nat.Prime 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 := by
  apply certify 364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 3 338 [2,2,2,7,5527,7070469846317,4664179543917902803696459,143934205356066201563895827,248411481702484405280107514962673] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,7,5527,7070469846317,4664179543917902803696459,143934205356066201563895827,248411481702484405280107514962673]:List ℕ), q=2 ∨ q=7 ∨ q=5527 ∨ q=7070469846317 ∨ q=4664179543917902803696459 ∨ q=143934205356066201563895827 ∨ q=248411481702484405280107514962673 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c7
    · exact c5527
    · exact c7070469846317
    · exact c4664179543917902803696459
    · exact c143934205356066201563895827
    · exact c248411481702484405280107514962673
  · decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 6000000 in
theorem c99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 : Nat.Prime 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 := by
  apply certify 99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 3 406 [2,2,2,2,2,53,281,2690041,212312431,364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057] (by decide) (by decide +kernel) (by decide +kernel)
  · intro q mem
    have h : ∀q∈([2,2,2,2,2,53,281,2690041,212312431,364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057]:List ℕ), q=2 ∨ q=53 ∨ q=281 ∨ q=2690041 ∨ q=212312431 ∨ q=364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057 := by decide +kernel
    rcases h q mem with rfl|rfl|rfl|rfl|rfl|rfl
    · exact c2
    · exact c53
    · exact c281
    · exact c2690041
    · exact c212312431
    · exact c364952804762350789652056388335706085906866537730605804378200398905343501574125893607188953728622142057
  · decide +kernel

end OMA.Eleven47Certs

namespace OMA.FortySevenAllSeeds
open Finset

abbrev K (p : ℕ) := (2^(8*p)+1)/257
def scalars : Finset ℕ := {8608629087,2152976517,8631514233}
abbrev Budget (D : ℕ) := if D=2152976517 then 4 else 2
abbrev v3 (r : ℕ) := (r+1).factorization 3

structure Residual (p D a : ℕ) (S : Finset ℕ) : Prop where
  scalar : D∈scalars
  above : ∀r∈S,127<r
  prime : ∀r∈S,r.Prime
  bal : K p *2^a*(∏r∈S,(r+1))=2^(8*p+1)*D*(∏r∈S,r)
  budget : (∑r∈S,v3 r)=Budget D

variable {p D a : ℕ} {S : Finset ℕ}

theorem member {q : ℕ} (h : Residual p D a S) (qpr : q.Prime) (off : ¬q∣2*D)
    (dv : q∣K p*2^a*(∏r∈S,(r+1))) : q∈S := by
  rw [h.bal] at dv
  rcases qpr.dvd_mul.mp dv with scalar|supp
  · rcases qpr.dvd_mul.mp scalar with dy|coef
    · exact (off ((qpr.dvd_of_dvd_pow dy).mul_right D)).elim
    · exact (off (coef.mul_left 2)).elim
  · obtain ⟨r,rm,f⟩ := (Prime.dvd_finsetProd_iff qpr.prime _).mp supp
    exact (Nat.prime_dvd_prime_iff_eq qpr (h.prime r rm)).mp f ▸ rm

theorem seed_mem {q : ℕ} (h : Residual p D a S) (qpr : q.Prime) (off : ¬q∣2*D)
    (dv : q∣K p) : q∈S :=
  member h qpr off ((dv.mul_right _).mul_right _)

theorem child_mem {q r : ℕ} (h : Residual p D a S) (qpr : q.Prime) (off : ¬q∣2*D)
    (rm : r∈S) (dv : q∣r+1) : q∈S :=
  member h qpr off ((dv.trans (dvd_prod_of_mem (fun i=>i+1) rm)).mul_left _)

theorem off_scalar {q : ℕ} (h : Residual p D a S) (off : ∀d∈scalars,¬q∣2*d) :
    ¬q∣2*D := off D h.scalar

theorem budget_three {x y z : ℕ} (h : Residual p D a S) (xm : x∈S) (ym : y∈S) (zm : z∈S)
    (xy : x≠y) (xz : x≠z) (yz : y≠z) : v3 x+v3 y+v3 z ≤ Budget D := by
  have sub : ({x,y,z}:Finset ℕ)⊆S := by simpa [Finset.insert_subset_iff] using And.intro xm (And.intro ym zm)
  have le := Finset.sum_le_sum_of_subset_of_nonneg (f:=v3) sub (by intros; omega)
  simpa [xy,xz,yz,h.budget,Nat.add_assoc] using le

theorem other_source {M x y : ℕ} (h : Residual p D a S) (divides : M∣K p)
    (rem : M%3=2) (off : M.Coprime (2*D*x*y)) :
    ∃ z∈S, x≠z ∧ y≠z ∧ 1≤v3 z := by
  obtain ⟨z,pr,dz,zm⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_prime_mod3 M rem
  have no := pr.coprime_iff_not_dvd.mp (off.coprime_dvd_left dz)
  have bad : ¬z∣2*D := fun v => no ((v.mul_right x).mul_right y)
  have mx : x≠z := fun e => no (e ▸ ((dvd_mul_left x (2*D)).mul_right y))
  have my : y≠z := fun e => no (e ▸ dvd_mul_left y (2*D*x))
  have vz : 3∣z+1 := by omega
  exact ⟨z,seed_mem h pr bad (dz.trans divides),mx,my,
    ((by decide : Nat.Prime 3).dvd_iff_one_le_factorization (by omega)).mp vz⟩

end OMA.FortySevenAllSeeds


namespace OMA.FortySevenAllSeeds
open Finset

private theorem prime_863 : Nat.Prime 863 := by norm_num

private theorem prime_45427 : Nat.Prime 45427 := by
  apply OMA.Eleven47Pratt.certify 45427 3 16 [2,3,67,113] (by decide) (by decide +kernel) (by decide +kernel)
  · intro v vm
    have h : ∀v∈([2,3,67,113]:List ℕ),v=2 ∨ v=3 ∨ v=67 ∨ v=113 := by decide +kernel
    rcases h v vm with rfl|rfl|rfl|rfl
    · exact OMA.Eleven47Certs.c2
    · exact OMA.Eleven47Certs.c3
    · exact OMA.Eleven47Certs.c67
    · exact OMA.Eleven47Certs.c113
  · decide +kernel

private theorem prime_1254512033 : Nat.Prime 1254512033 := by
  apply OMA.Eleven47Pratt.certify 1254512033 3 31 [2,2,2,2,2,863,45427] (by decide) (by decide +kernel) (by decide +kernel)
  · intro v vm
    have h : ∀v∈([2,2,2,2,2,863,45427]:List ℕ),v=2 ∨ v=863 ∨ v=45427 := by decide +kernel
    rcases h v vm with rfl|rfl|rfl
    · exact OMA.Eleven47Certs.c2
    · exact prime_863
    · exact prime_45427
  · decide +kernel

private theorem prime_1823 : Nat.Prime 1823 := by norm_num

private theorem prime_40433 : Nat.Prime 40433 := by
  apply OMA.Eleven47Pratt.certify 40433 5 16 [2,2,2,2,7,19,19] (by decide) (by decide +kernel) (by decide +kernel)
  · intro v vm
    have h : ∀v∈([2,2,2,2,7,19,19]:List ℕ),v=2 ∨ v=7 ∨ v=19 := by decide +kernel
    rcases h v vm with rfl|rfl|rfl
    · exact OMA.Eleven47Certs.c2
    · exact OMA.Eleven47Certs.c7
    · exact OMA.Eleven47Certs.c19
  · decide +kernel

private theorem prime_7763137 : Nat.Prime 7763137 := by
  apply OMA.Eleven47Pratt.certify 7763137 15 23 [2,2,2,2,2,2,3,40433] (by decide) (by decide +kernel) (by decide +kernel)
  · intro v vm
    have h : ∀v∈([2,2,2,2,2,2,3,40433]:List ℕ),v=2 ∨ v=3 ∨ v=40433 := by decide +kernel
    rcases h v vm with rfl|rfl|rfl
    · exact OMA.Eleven47Certs.c2
    · exact OMA.Eleven47Certs.c3
    · exact prime_40433
  · decide +kernel

private theorem prime_4073 : Nat.Prime 4073 := by norm_num

private theorem prime_138461 : Nat.Prime 138461 := by
  apply OMA.Eleven47Pratt.certify 138461 2 18 [2,2,5,7,23,43] (by decide) (by decide +kernel) (by decide +kernel)
  · intro v vm
    have h : ∀v∈([2,2,5,7,23,43]:List ℕ),v=2 ∨ v=5 ∨ v=7 ∨ v=23 ∨ v=43 := by decide +kernel
    rcases h v vm with rfl|rfl|rfl|rfl|rfl
    · exact OMA.Eleven47Certs.c2
    · exact OMA.Eleven47Certs.c5
    · exact OMA.Eleven47Certs.c7
    · exact OMA.Eleven47Certs.c23
    · exact OMA.Eleven47Certs.c43
  · decide +kernel

private theorem prime_30997540993 : Nat.Prime 30997540993 := by
  apply OMA.Eleven47Pratt.certify 30997540993 5 35 [2,2,2,2,2,2,2,3,11,53,138461] (by decide) (by decide +kernel) (by decide +kernel)
  · intro v vm
    have h : ∀v∈([2,2,2,2,2,2,2,3,11,53,138461]:List ℕ),v=2 ∨ v=3 ∨ v=11 ∨ v=53 ∨ v=138461 := by decide +kernel
    rcases h v vm with rfl|rfl|rfl|rfl|rfl
    · exact OMA.Eleven47Certs.c2
    · exact OMA.Eleven47Certs.c3
    · exact OMA.Eleven47Certs.c11
    · exact OMA.Eleven47Certs.c53
    · exact prime_138461
  · decide +kernel

private theorem prime_4229 : Nat.Prime 4229 := by norm_num

private theorem prime_338321 : Nat.Prime 338321 := by
  apply OMA.Eleven47Pratt.certify 338321 3 19 [2,2,2,2,5,4229] (by decide) (by decide +kernel) (by decide +kernel)
  · intro v vm
    have h : ∀v∈([2,2,2,2,5,4229]:List ℕ),v=2 ∨ v=5 ∨ v=4229 := by decide +kernel
    rcases h v vm with rfl|rfl|rfl
    · exact OMA.Eleven47Certs.c2
    · exact OMA.Eleven47Certs.c5
    · exact prime_4229
  · decide +kernel

private theorem prime_43305089 : Nat.Prime 43305089 := by
  apply OMA.Eleven47Pratt.certify 43305089 3 26 [2,2,2,2,2,2,2,338321] (by decide) (by decide +kernel) (by decide +kernel)
  · intro v vm
    have h : ∀v∈([2,2,2,2,2,2,2,338321]:List ℕ),v=2 ∨ v=338321 := by decide +kernel
    rcases h v vm with rfl|rfl
    · exact OMA.Eleven47Certs.c2
    · exact prime_338321
  · decide +kernel

private theorem prime_96821 : Nat.Prime 96821 := by
  apply OMA.Eleven47Pratt.certify 96821 2 17 [2,2,5,47,103] (by decide) (by decide +kernel) (by decide +kernel)
  · intro v vm
    have h : ∀v∈([2,2,5,47,103]:List ℕ),v=2 ∨ v=5 ∨ v=47 ∨ v=103 := by decide +kernel
    rcases h v vm with rfl|rfl|rfl|rfl
    · exact OMA.Eleven47Certs.c2
    · exact OMA.Eleven47Certs.c5
    · exact OMA.Eleven47Certs.c47
    · exact OMA.Eleven47Certs.c103
  · decide +kernel

private theorem prime_470891 : Nat.Prime 470891 := by
  apply OMA.Eleven47Pratt.certify 470891 6 19 [2,5,7,7,31,31] (by decide) (by decide +kernel) (by decide +kernel)
  · intro v vm
    have h : ∀v∈([2,5,7,7,31,31]:List ℕ),v=2 ∨ v=5 ∨ v=7 ∨ v=31 := by decide +kernel
    rcases h v vm with rfl|rfl|rfl|rfl
    · exact OMA.Eleven47Certs.c2
    · exact OMA.Eleven47Certs.c5
    · exact OMA.Eleven47Certs.c7
    · exact OMA.Eleven47Certs.c31
  · decide +kernel

private theorem prime_248021228059841 : Nat.Prime 248021228059841 := by
  apply OMA.Eleven47Pratt.certify 248021228059841 3 48 [2,2,2,2,2,2,5,17,96821,470891] (by decide) (by decide +kernel) (by decide +kernel)
  · intro v vm
    have h : ∀v∈([2,2,2,2,2,2,5,17,96821,470891]:List ℕ),v=2 ∨ v=5 ∨ v=17 ∨ v=96821 ∨ v=470891 := by decide +kernel
    rcases h v vm with rfl|rfl|rfl|rfl|rfl
    · exact OMA.Eleven47Certs.c2
    · exact OMA.Eleven47Certs.c5
    · exact OMA.Eleven47Certs.c17
    · exact prime_96821
    · exact prime_470891
  · decide +kernel

private theorem prime_739 : Nat.Prime 739 := by norm_num

private theorem prime_47297 : Nat.Prime 47297 := by
  apply OMA.Eleven47Pratt.certify 47297 3 16 [2,2,2,2,2,2,739] (by decide) (by decide +kernel) (by decide +kernel)
  · intro v vm
    have h : ∀v∈([2,2,2,2,2,2,739]:List ℕ),v=2 ∨ v=739 := by decide +kernel
    rcases h v vm with rfl|rfl
    · exact OMA.Eleven47Certs.c2
    · exact prime_739
  · decide +kernel

private theorem prime_7883 : Nat.Prime 7883 := by norm_num

private theorem prime_2029 : Nat.Prime 2029 := by norm_num

private theorem prime_324641 : Nat.Prime 324641 := by
  apply OMA.Eleven47Pratt.certify 324641 3 19 [2,2,2,2,2,5,2029] (by decide) (by decide +kernel) (by decide +kernel)
  · intro v vm
    have h : ∀v∈([2,2,2,2,2,5,2029]:List ℕ),v=2 ∨ v=5 ∨ v=2029 := by decide +kernel
    rcases h v vm with rfl|rfl|rfl
    · exact OMA.Eleven47Certs.c2
    · exact OMA.Eleven47Certs.c5
    · exact prime_2029
  · decide +kernel

theorem no_53 {D a : ℕ} {S : Finset ℕ} (h : Residual 53 D a S) : False := by
  have m99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 := seed_mem h OMA.Eleven47Certs.c99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 (off_scalar h (by decide +kernel)) (by decide +kernel)
  have m1129 := child_mem h OMA.Eleven47Certs.c1129 (off_scalar h (by decide +kernel)) m99335205800663868215396640964567095667094665346141013294320587365443384719802857319737050495099341955640963272958071602273 (by decide +kernel)
  have m5 := child_mem h OMA.Eleven47Certs.c5 (off_scalar h (by decide +kernel)) m1129 (by decide +kernel)
  exact (by decide : ¬127<5) (h.above _ m5)

theorem no_863 {D a : ℕ} {S : Finset ℕ} (h : Residual 863 D a S) : False := by
  have m1254512033 := seed_mem h prime_1254512033 (off_scalar h (by decide +kernel)) (by decide +kernel)
  have m1823 := child_mem h prime_1823 (off_scalar h (by decide +kernel)) m1254512033 (by decide +kernel)
  have m19 := child_mem h OMA.Eleven47Certs.c19 (off_scalar h (by decide +kernel)) m1823 (by decide +kernel)
  exact (by decide : ¬127<19) (h.above _ m19)

theorem no_40433 {D a : ℕ} {S : Finset ℕ} (h : Residual 40433 D a S) : False := by
  have m7763137 := seed_mem h prime_7763137 (off_scalar h (by decide +kernel)) (by decide +kernel)
  have m4073 := child_mem h prime_4073 (off_scalar h (by decide +kernel)) m7763137 (by decide +kernel)
  have m7 := child_mem h OMA.Eleven47Certs.c7 (off_scalar h (by decide +kernel)) m4073 (by decide +kernel)
  exact (by decide : ¬127<7) (h.above _ m7)

theorem no_138461 {D a : ℕ} {S : Finset ℕ} (h : Residual 138461 D a S) : False := by
  have m30997540993 := seed_mem h prime_30997540993 (off_scalar h (by decide +kernel)) (by decide +kernel)
  have m7 := child_mem h OMA.Eleven47Certs.c7 (off_scalar h (by decide +kernel)) m30997540993 (by decide +kernel)
  exact (by decide : ¬127<7) (h.above _ m7)

theorem no_338321 {D a : ℕ} {S : Finset ℕ} (h : Residual 338321 D a S) : False := by
  have m43305089 := seed_mem h prime_43305089 (off_scalar h (by decide +kernel)) (by decide +kernel)
  have m5 := child_mem h OMA.Eleven47Certs.c5 (off_scalar h (by decide +kernel)) m43305089 (by decide +kernel)
  exact (by decide : ¬127<5) (h.above _ m5)

theorem no_470891 {D a : ℕ} {S : Finset ℕ} (h : Residual 470891 D a S) : False := by
  have m248021228059841 := seed_mem h prime_248021228059841 (off_scalar h (by decide +kernel)) (by decide +kernel)
  have m41 := child_mem h OMA.Eleven47Certs.c41 (off_scalar h (by decide +kernel)) m248021228059841 (by decide +kernel)
  exact (by decide : ¬127<41) (h.above _ m41)

theorem no_739 {D a : ℕ} {S : Finset ℕ} (h : Residual 739 D a S) : False := by
  have m47297 := seed_mem h prime_47297 (off_scalar h (by decide +kernel)) (by decide +kernel)
  have m7883 := child_mem h prime_7883 (off_scalar h (by decide +kernel)) m47297 (by decide +kernel)
  let M := K 739/47297
  have tests : ∀d∈scalars,M.Coprime (2*d*47297*7883) := by decide +kernel
  obtain ⟨z,zm,xz,yz,vz⟩ := other_source (M:=M) h (by decide +kernel) (by decide +kernel) (tests D h.scalar)
  have le := budget_three h m47297 m7883 zm (by decide) xz yz
  rw [show v3 47297=1 by decide +kernel,show v3 7883=3 by decide +kernel] at le
  have bound : Budget D≤4 := by unfold Budget; split <;> decide
  omega

theorem no_2029 {D a : ℕ} {S : Finset ℕ} (h : Residual 2029 D a S) : False := by
  have m324641 := seed_mem h prime_324641 (off_scalar h (by decide +kernel)) (by decide +kernel)
  have m887 := child_mem h OMA.Eleven47Certs.c887 (off_scalar h (by decide +kernel)) m324641 (by decide +kernel)
  by_cases mid : D=2152976517
  · subst D
    have f := child_mem h OMA.Eleven47Certs.c37 (by decide) m887 (by decide)
    exact (by decide : ¬127<37) (h.above _ f)
  let M := K 2029/324641
  have tests : ∀d∈scalars,M.Coprime (2*d*324641*887) := by decide +kernel
  obtain ⟨z,zm,xz,yz,vz⟩ := other_source (M:=M) h (by decide +kernel) (by decide +kernel) (tests D h.scalar)
  have le := budget_three h m324641 m887 zm (by decide) xz yz
  rw [show v3 324641=1 by decide +kernel,show v3 887=1 by decide +kernel] at le
  simp only [Budget,if_neg mid] at le
  omega

def excluded : Finset ℕ := {53,739,863,2029,40433,138461,338321,470891}

theorem index_excluded {p D a : ℕ} {S : Finset ℕ} (h : Residual p D a S) : p∉excluded := by
  intro mem
  simp only [excluded,Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no_53 h
  · exact no_739 h
  · exact no_863 h
  · exact no_2029 h
  · exact no_40433 h
  · exact no_138461 h
  · exact no_338321 h
  · exact no_470891 h

end OMA.FortySevenAllSeeds


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R3_H2_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro p S
  dsimp only
  rintro ⟨_,_,_,pr,bal,_,budget,_⟩
  exact OMA.FortySevenAllSeeds.index_excluded (p:=p) (D:=8608629087) (a:=42) (S:=S)
    ⟨by decide,fun r hr => (pr r hr).1,fun r hr => (pr r hr).2.1,bal,budget⟩
