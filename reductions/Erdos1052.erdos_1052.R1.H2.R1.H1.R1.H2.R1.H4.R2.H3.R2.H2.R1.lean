import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R2
import Mathlib

/-! The cases 7 and 31 use AtTheGallows’s even-exponent theorem from #44492. The core-shift argument uses #40871. The parity exclusions and prime-chain certificates specialize the other three bases. -/
namespace SuccessorBudgets
open Finset



/-- Count the complete multiplicity from any subset of components. -/
theorem budget {n : ℕ} (hn : n ≠ 0) (h : (∏ p ∈ n.primeFactors, (1+p^n.factorization p)) = 2*n) {P : Finset ℕ}
    (sub : P ⊆ n.primeFactors) (r : ℕ) :
    ∑ p ∈ P, (1+p^n.factorization p).factorization r ≤
      (2:ℕ).factorization r + n.factorization r := by
  calc
    _ ≤ ∑ p ∈ n.primeFactors, (1+p^n.factorization p).factorization r :=
      sum_le_sum_of_subset sub
    _ = (∏ p ∈ n.primeFactors, (1+p^n.factorization p)).factorization r :=
      (Nat.factorization_prod_apply (fun _ _ => by omega)).symm
    _ = _ := by rw [h,Nat.factorization_mul (by decide) hn]; rfl


end SuccessorBudgets

/-! The core-shift lemma is from the merged sibling reduction #40871. -/
namespace FiveBasesParity
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
theorem core_shift_primes {m z e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime) (hz3 : z ≠ 3)
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
       2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p)
    (source : 3 ∣ 2 ^ m + 1 ∨ ∃ p ∈ P, p ∣ 2 ^ m + 1 ∧ 3 ∣ p + 1) :
    ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1 + z ^ e → q % 3 = 1 := by
  have hK := prime_dvd_prime_pow (e := e) hz
  obtain ⟨_, _, unique, seed_shift, _, _, from_core, core_shift⟩ := facts hP hK E
  have outside : 3 ∉ ({z} : Finset ℕ) := by simpa [eq_comm] using hz3
  have disjoint (q : ℕ) (hq : q.Prime) (h2 : q ≠ 2) (hout : q ∉ ({z} : Finset ℕ))
      (hs : q ∣ 2 ^ m + 1) (hc : q ∣ 1 + z ^ e) : False :=
    S_sq hP hK E hq h2 hout ((mul_dvd_mul hs hc).mul_right _)
  have no_three : ¬ 3 ∣ 1 + z ^ e := by
    intro hc
    rcases source with hs | ⟨p, hp, _, h3⟩
    · exact disjoint 3 (by decide) (by decide) outside hs hc
    · exact core_shift 3 (by decide) (by decide) outside hc p hp h3
  intro q hq h2 hc
  have hqz : q ∉ ({z} : Finset ℕ) := by
    intro hmem
    have heq := Finset.mem_singleton.mp hmem
    rw [heq] at hc h2
    cases e with
    | zero => simp only [pow_zero] at hc; exact h2 ((Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp hc)
    | succ k =>
      have hd : z ∣ z ^ (k + 1) := dvd_pow_self _ (by omega)
      have h := Nat.dvd_sub hc hd
      exact hz.not_dvd_one (by simpa only [Nat.add_sub_cancel] using h)
  have hq3 : ¬ 3 ∣ q := fun hd => no_three (hd.trans hc)
  by_contra hbad
  have shift : 3 ∣ q + 1 := by omega
  have hmem := from_core q hq h2 hqz hc
  rcases source with hs | ⟨p, hp, hs, h3⟩
  · exact seed_shift 3 (by decide) (by decide) outside hs q hmem shift
  · have heq := unique 3 (by decide) (by decide) outside p hp q hmem h3 shift
    exact disjoint q hq h2 hqz (heq ▸ hs) hc

private theorem eleven_no_seed {a : ℕ} (ha : Even a) : ¬11∣2^a+1 := by
  obtain ⟨k,hk⟩ := ha
  rw [hk,pow_add]
  intro d
  have eq := Nat.mod_eq_zero_of_dvd d
  rw [Nat.add_mod,Nat.mul_mod] at eq
  have bound := Nat.mod_lt (2^k) (by decide : 0<11)
  generalize (2:ℕ)^k%11=v at bound eq
  interval_cases v <;> norm_num at eq

theorem even_repeated {a e z : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2) (bases : z=11 ∨ z=17 ∨ z=19)
    (ha : Even a) (pos : 0<a)
    (E : (2^a+1)*(1+z^e)*(∏p∈P,(p+1))=2^(a+1)*z^e*(∏p∈P,p)) :
    Even e := by
  by_contra nh
  have odd := Nat.not_even_iff_odd.mp nh
  have baseDiv : 1+z∣1+z^e := by
    simpa using (one_add_pow_dvd_of_odd_mul (z:=z) (e0:=1) (e:=e)
      (by obtain ⟨i,hi⟩:=odd; omega))
  have zp : z.Prime := by rcases bases with rfl|rfl|rfl <;> decide
  have hK := prime_dvd_prime_pow (e:=e) zp
  by_cases eq17 : z=17
  · subst z
    have nine : 3*3∣1+17^e := (by decide : 3*3∣1+17).trans baseDiv
    exact S_sq hP hK E Nat.prime_three (by decide) (by decide)
      ((nine.mul_left _).mul_right _)
  have ar : (2^a+1)%3=2 := by
    obtain ⟨k,hk⟩:=ha
    rw [show a=2*k by omega,pow_mul,Nat.add_mod,Nat.pow_mod]
    norm_num
  obtain ⟨r,rp,rd,rm⟩ := exists_prime_mod3 _ ar
  have r2 : r≠2 := by
    intro eq; subst r
    have d : 2∣2^a := dvd_pow_self 2 pos.ne'
    omega
  have rz : r≠z := by
    intro eq; subst r
    rcases bases with rfl|rfl|rfl
    · exact eleven_no_seed ha rd
    · exact eq17 rfl
    · norm_num at rm
  have rmem := (facts hP hK E).2.1 r rp r2 (by simpa [Finset.mem_singleton] using rz) rd
  have good := core_shift_primes hP zp (by omega) E (Or.inr ⟨r,rmem,rd,by omega⟩)
  rcases bases with rfl|rfl|rfl
  · have result := good 3 (by decide) (by decide) ((by decide : 3∣1+11).trans baseDiv)
    norm_num at result
  · exact eq17 rfl
  · have result := good 5 (by decide) (by decide) ((by decide : 5∣1+19).trans baseDiv)
    norm_num at result

end FiveBasesParity

/-! Prime collisions in the repeating component. -/
namespace FiveBasesChains
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem z11d6 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+11^e)*(∏p∈P,(p+1))=2^(a+1)*11^e*(∏p∈P,p))
    (res : e%(2*6)=6) : False := by
  have K := prime_dvd_prime_pow (z:=11) (e:=e) (by decide +kernel)
  have div := one_add_pow_dvd_of_odd_mul (z:=11) res
  obtain ⟨close,_,unique,_,_,squares,seed,overlap⟩ := facts hP K E
  have r1117 : 1117∣1+11^e := (by decide +kernel : 1117∣1+11^6).trans div
  have h1117 := seed 1117 (by norm_num) (by decide +kernel) (by decide +kernel) r1117
  have r13 : 13∣1+11^e := (by decide +kernel : 13∣1+11^6).trans div
  have h13 := seed 13 (by norm_num) (by decide +kernel) (by decide +kernel) r13
  exact overlap 13 (by norm_num) (by decide +kernel) (by decide +kernel) r13 1117 h1117 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem z11d8 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+11^e)*(∏p∈P,(p+1))=2^(a+1)*11^e*(∏p∈P,p))
    (res : e%(2*8)=8) : False := by
  have K := prime_dvd_prime_pow (z:=11) (e:=e) (by decide +kernel)
  have div := one_add_pow_dvd_of_odd_mul (z:=11) res
  obtain ⟨close,_,unique,_,_,squares,seed,overlap⟩ := facts hP K E
  have r17 : 17∣1+11^e := (by decide +kernel : 17∣1+11^8).trans div
  have h17 := seed 17 (by norm_num) (by decide +kernel) (by decide +kernel) r17
  exact squares 3 (by norm_num) (by decide +kernel) (by decide +kernel) 17 h17 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem z11d12 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+11^e)*(∏p∈P,(p+1))=2^(a+1)*11^e*(∏p∈P,p))
    (res : e%(2*12)=12) : False := by
  have K := prime_dvd_prime_pow (z:=11) (e:=e) (by decide +kernel)
  have div := one_add_pow_dvd_of_odd_mul (z:=11) res
  obtain ⟨close,_,unique,_,_,squares,seed,overlap⟩ := facts hP K E
  have r10657 : 10657∣1+11^e := (by decide +kernel : 10657∣1+11^12).trans div
  have h10657 := seed 10657 (by norm_num) (by decide +kernel) (by decide +kernel) r10657
  exact squares 73 (by norm_num) (by decide +kernel) (by decide +kernel) 10657 h10657 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem z11d14 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+11^e)*(∏p∈P,(p+1))=2^(a+1)*11^e*(∏p∈P,p))
    (res : e%(2*14)=14) : False := by
  have K := prime_dvd_prime_pow (z:=11) (e:=e) (by decide +kernel)
  have div := one_add_pow_dvd_of_odd_mul (z:=11) res
  obtain ⟨close,_,unique,_,_,squares,seed,overlap⟩ := facts hP K E
  have r29 : 29∣1+11^e := (by decide +kernel : 29∣1+11^14).trans div
  have h29 := seed 29 (by norm_num) (by decide +kernel) (by decide +kernel) r29
  have h5 := close 5 (by norm_num) (by decide +kernel) (by decide +kernel) 29 h29 (by decide +kernel)
  have bad := unique 3 (by norm_num) (by decide +kernel) (by decide +kernel) 29 h29 5 h5 (by decide +kernel) (by decide +kernel)
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem z11d20 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+11^e)*(∏p∈P,(p+1))=2^(a+1)*11^e*(∏p∈P,p))
    (res : e%(2*20)=20) : False := by
  have K := prime_dvd_prime_pow (z:=11) (e:=e) (by decide +kernel)
  have div := one_add_pow_dvd_of_odd_mul (z:=11) res
  obtain ⟨close,_,unique,_,_,squares,seed,overlap⟩ := facts hP K E
  have r7321 : 7321∣1+11^e := (by decide +kernel : 7321∣1+11^20).trans div
  have h7321 := seed 7321 (by norm_num) (by decide +kernel) (by decide +kernel) r7321
  have r41 : 41∣1+11^e := (by decide +kernel : 41∣1+11^20).trans div
  have h41 := seed 41 (by norm_num) (by decide +kernel) (by decide +kernel) r41
  have bad := unique 7 (by norm_num) (by decide +kernel) (by decide +kernel) 41 h41 7321 h7321 (by decide +kernel) (by decide +kernel)
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem z11d28 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+11^e)*(∏p∈P,(p+1))=2^(a+1)*11^e*(∏p∈P,p))
    (res : e%(2*28)=28) : False := by
  have K := prime_dvd_prime_pow (z:=11) (e:=e) (by decide +kernel)
  have div := one_add_pow_dvd_of_odd_mul (z:=11) res
  obtain ⟨close,_,unique,_,_,squares,seed,overlap⟩ := facts hP K E
  have r449 : 449∣1+11^e := (by decide +kernel : 449∣1+11^28).trans div
  have h449 := seed 449 (by norm_num) (by decide +kernel) (by decide +kernel) r449
  exact squares 3 (by norm_num) (by decide +kernel) (by decide +kernel) 449 h449 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem z11d32 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+11^e)*(∏p∈P,(p+1))=2^(a+1)*11^e*(∏p∈P,p))
    (res : e%(2*32)=32) : False := by
  have K := prime_dvd_prime_pow (z:=11) (e:=e) (by decide +kernel)
  have div := one_add_pow_dvd_of_odd_mul (z:=11) res
  obtain ⟨close,_,unique,_,_,squares,seed,overlap⟩ := facts hP K E
  have r193 : 193∣1+11^e := (by decide +kernel : 193∣1+11^32).trans div
  have h193 := seed 193 (by norm_num) (by decide +kernel) (by decide +kernel) r193
  have h97 := close 97 (by norm_num) (by decide +kernel) (by decide +kernel) 193 h193 (by decide +kernel)
  exact squares 7 (by norm_num) (by decide +kernel) (by decide +kernel) 97 h97 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem z11d44 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+11^e)*(∏p∈P,(p+1))=2^(a+1)*11^e*(∏p∈P,p))
    (res : e%(2*44)=44) : False := by
  have K := prime_dvd_prime_pow (z:=11) (e:=e) (by decide +kernel)
  have div := one_add_pow_dvd_of_odd_mul (z:=11) res
  obtain ⟨close,_,unique,_,_,squares,seed,overlap⟩ := facts hP K E
  have r353 : 353∣1+11^e := (by decide +kernel : 353∣1+11^44).trans div
  have h353 := seed 353 (by norm_num) (by decide +kernel) (by decide +kernel) r353
  have h59 := close 59 (by norm_num) (by decide +kernel) (by decide +kernel) 353 h353 (by decide +kernel)
  have bad := unique 3 (by norm_num) (by decide +kernel) (by decide +kernel) 353 h353 59 h59 (by decide +kernel) (by decide +kernel)
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem z11d48 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+11^e)*(∏p∈P,(p+1))=2^(a+1)*11^e*(∏p∈P,p))
    (res : e%(2*48)=48) : False := by
  have K := prime_dvd_prime_pow (z:=11) (e:=e) (by decide +kernel)
  have div := one_add_pow_dvd_of_odd_mul (z:=11) res
  obtain ⟨close,_,unique,_,_,squares,seed,overlap⟩ := facts hP K E
  have r577 : 577∣1+11^e := (by decide +kernel : 577∣1+11^48).trans div
  have h577 := seed 577 (by norm_num) (by decide +kernel) (by decide +kernel) r577
  exact squares 17 (by norm_num) (by decide +kernel) (by decide +kernel) 577 h577 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem z11d80 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+11^e)*(∏p∈P,(p+1))=2^(a+1)*11^e*(∏p∈P,p))
    (res : e%(2*80)=80) : False := by
  have K := prime_dvd_prime_pow (z:=11) (e:=e) (by decide +kernel)
  have div := one_add_pow_dvd_of_odd_mul (z:=11) res
  obtain ⟨close,_,unique,_,_,squares,seed,overlap⟩ := facts hP K E
  have r2081 : 2081∣1+11^e := (by decide +kernel : 2081∣1+11^80).trans div
  have h2081 := seed 2081 (by norm_num) (by decide +kernel) (by decide +kernel) r2081
  have r641 : 641∣1+11^e := (by decide +kernel : 641∣1+11^80).trans div
  have h641 := seed 641 (by norm_num) (by decide +kernel) (by decide +kernel) r641
  have bad := unique 3 (by norm_num) (by decide +kernel) (by decide +kernel) 641 h641 2081 h2081 (by decide +kernel) (by decide +kernel)
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem z11d112 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+11^e)*(∏p∈P,(p+1))=2^(a+1)*11^e*(∏p∈P,p))
    (res : e%(2*112)=112) : False := by
  have K := prime_dvd_prime_pow (z:=11) (e:=e) (by decide +kernel)
  have div := one_add_pow_dvd_of_odd_mul (z:=11) res
  obtain ⟨close,_,unique,_,_,squares,seed,overlap⟩ := facts hP K E
  have r10529 : 10529∣1+11^e := (by decide +kernel : 10529∣1+11^112).trans div
  have h10529 := seed 10529 (by norm_num) (by decide +kernel) (by decide +kernel) r10529
  exact squares 3 (by norm_num) (by decide +kernel) (by decide +kernel) 10529 h10529 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem z11d128 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+11^e)*(∏p∈P,(p+1))=2^(a+1)*11^e*(∏p∈P,p))
    (res : e%(2*128)=128) : False := by
  have K := prime_dvd_prime_pow (z:=11) (e:=e) (by decide +kernel)
  have div := one_add_pow_dvd_of_odd_mul (z:=11) res
  obtain ⟨close,_,unique,_,_,squares,seed,overlap⟩ := facts hP K E
  have r15361 : 15361∣1+11^e := (by decide +kernel : 15361∣1+11^128).trans div
  have h15361 := seed 15361 (by norm_num) (by decide +kernel) (by decide +kernel) r15361
  have h7681 := close 7681 (by norm_num) (by decide +kernel) (by decide +kernel) 15361 h15361 (by decide +kernel)
  have h167 := close 167 (by norm_num) (by decide +kernel) (by decide +kernel) 7681 h7681 (by decide +kernel)
  have h23 := close 23 (by norm_num) (by decide +kernel) (by decide +kernel) 7681 h7681 (by decide +kernel)
  have bad := unique 3 (by norm_num) (by decide +kernel) (by decide +kernel) 23 h23 167 h167 (by decide +kernel) (by decide +kernel)
  omega

theorem exclusions11 {a e : ℕ} {P : Finset ℕ} (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+11^e)*(∏p∈P,(p+1))=2^(a+1)*11^e*(∏p∈P,p)) :
    ∀d∈({6,8,12,14,20,28,32,44,48,80,112,128} : Finset ℕ), e%(2*d)≠d := by
  intro d hd
  simp only [Finset.mem_insert,Finset.mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact z11d6 hP E
  · exact z11d8 hP E
  · exact z11d12 hP E
  · exact z11d14 hP E
  · exact z11d20 hP E
  · exact z11d28 hP E
  · exact z11d32 hP E
  · exact z11d44 hP E
  · exact z11d48 hP E
  · exact z11d80 hP E
  · exact z11d112 hP E
  · exact z11d128 hP E
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem z17d2 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+17^e)*(∏p∈P,(p+1))=2^(a+1)*17^e*(∏p∈P,p))
    (res : e%(2*2)=2) : False := by
  have K := prime_dvd_prime_pow (z:=17) (e:=e) (by decide +kernel)
  have div := one_add_pow_dvd_of_odd_mul (z:=17) res
  obtain ⟨close,_,unique,_,_,squares,seed,overlap⟩ := facts hP K E
  have r29 : 29∣1+17^e := (by decide +kernel : 29∣1+17^2).trans div
  have h29 := seed 29 (by norm_num) (by decide +kernel) (by decide +kernel) r29
  have r5 : 5∣1+17^e := (by decide +kernel : 5∣1+17^2).trans div
  have h5 := seed 5 (by norm_num) (by decide +kernel) (by decide +kernel) r5
  have bad := unique 3 (by norm_num) (by decide +kernel) (by decide +kernel) 5 h5 29 h29 (by decide +kernel) (by decide +kernel)
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem z17d8 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+17^e)*(∏p∈P,(p+1))=2^(a+1)*17^e*(∏p∈P,p))
    (res : e%(2*8)=8) : False := by
  have K := prime_dvd_prime_pow (z:=17) (e:=e) (by decide +kernel)
  have div := one_add_pow_dvd_of_odd_mul (z:=17) res
  obtain ⟨close,_,unique,_,_,squares,seed,overlap⟩ := facts hP K E
  have r18913 : 18913∣1+17^e := (by decide +kernel : 18913∣1+17^8).trans div
  have h18913 := seed 18913 (by norm_num) (by decide +kernel) (by decide +kernel) r18913
  exact squares 7 (by norm_num) (by decide +kernel) (by decide +kernel) 18913 h18913 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem z17d12 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+17^e)*(∏p∈P,(p+1))=2^(a+1)*17^e*(∏p∈P,p))
    (res : e%(2*12)=12) : False := by
  have K := prime_dvd_prime_pow (z:=17) (e:=e) (by decide +kernel)
  have div := one_add_pow_dvd_of_odd_mul (z:=17) res
  obtain ⟨close,_,unique,_,_,squares,seed,overlap⟩ := facts hP K E
  have r1321 : 1321∣1+17^e := (by decide +kernel : 1321∣1+17^12).trans div
  have h1321 := seed 1321 (by norm_num) (by decide +kernel) (by decide +kernel) r1321
  have h661 := close 661 (by norm_num) (by decide +kernel) (by decide +kernel) 1321 h1321 (by decide +kernel)
  have h331 := close 331 (by norm_num) (by decide +kernel) (by decide +kernel) 661 h661 (by decide +kernel)
  have h83 := close 83 (by norm_num) (by decide +kernel) (by decide +kernel) 331 h331 (by decide +kernel)
  have r73 : 73∣1+17^e := (by decide +kernel : 73∣1+17^12).trans div
  have h73 := seed 73 (by norm_num) (by decide +kernel) (by decide +kernel) r73
  have h37 := close 37 (by norm_num) (by decide +kernel) (by decide +kernel) 73 h73 (by decide +kernel)
  have h19 := close 19 (by norm_num) (by decide +kernel) (by decide +kernel) 37 h37 (by decide +kernel)
  have h5 := close 5 (by norm_num) (by decide +kernel) (by decide +kernel) 19 h19 (by decide +kernel)
  have bad := unique 3 (by norm_num) (by decide +kernel) (by decide +kernel) 5 h5 83 h83 (by decide +kernel) (by decide +kernel)
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem z17d16 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+17^e)*(∏p∈P,(p+1))=2^(a+1)*17^e*(∏p∈P,p))
    (res : e%(2*16)=16) : False := by
  have K := prime_dvd_prime_pow (z:=17) (e:=e) (by decide +kernel)
  have div := one_add_pow_dvd_of_odd_mul (z:=17) res
  obtain ⟨close,_,unique,_,_,squares,seed,overlap⟩ := facts hP K E
  have r257 : 257∣1+17^e := (by decide +kernel : 257∣1+17^16).trans div
  have h257 := seed 257 (by norm_num) (by decide +kernel) (by decide +kernel) r257
  have h43 := close 43 (by norm_num) (by decide +kernel) (by decide +kernel) 257 h257 (by decide +kernel)
  have h11 := close 11 (by norm_num) (by decide +kernel) (by decide +kernel) 43 h43 (by decide +kernel)
  have bad := unique 3 (by norm_num) (by decide +kernel) (by decide +kernel) 257 h257 11 h11 (by decide +kernel) (by decide +kernel)
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem z17d28 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+17^e)*(∏p∈P,(p+1))=2^(a+1)*17^e*(∏p∈P,p))
    (res : e%(2*28)=28) : False := by
  have K := prime_dvd_prime_pow (z:=17) (e:=e) (by decide +kernel)
  have div := one_add_pow_dvd_of_odd_mul (z:=17) res
  obtain ⟨close,_,unique,_,_,squares,seed,overlap⟩ := facts hP K E
  have r2801 : 2801∣1+17^e := (by decide +kernel : 2801∣1+17^28).trans div
  have h2801 := seed 2801 (by norm_num) (by decide +kernel) (by decide +kernel) r2801
  have h467 := close 467 (by norm_num) (by decide +kernel) (by decide +kernel) 2801 h2801 (by decide +kernel)
  exact squares 3 (by norm_num) (by decide +kernel) (by decide +kernel) 467 h467 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem z17d32 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+17^e)*(∏p∈P,(p+1))=2^(a+1)*17^e*(∏p∈P,p))
    (res : e%(2*32)=32) : False := by
  have K := prime_dvd_prime_pow (z:=17) (e:=e) (by decide +kernel)
  have div := one_add_pow_dvd_of_odd_mul (z:=17) res
  obtain ⟨close,_,unique,_,_,squares,seed,overlap⟩ := facts hP K E
  have r1409 : 1409∣1+17^e := (by decide +kernel : 1409∣1+17^32).trans div
  have h1409 := seed 1409 (by norm_num) (by decide +kernel) (by decide +kernel) r1409
  have h5 := close 5 (by norm_num) (by decide +kernel) (by decide +kernel) 1409 h1409 (by decide +kernel)
  have bad := unique 3 (by norm_num) (by decide +kernel) (by decide +kernel) 1409 h1409 5 h5 (by decide +kernel) (by decide +kernel)
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem z17d44 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+17^e)*(∏p∈P,(p+1))=2^(a+1)*17^e*(∏p∈P,p))
    (res : e%(2*44)=44) : False := by
  have K := prime_dvd_prime_pow (z:=17) (e:=e) (by decide +kernel)
  have div := one_add_pow_dvd_of_odd_mul (z:=17) res
  obtain ⟨close,_,unique,_,_,squares,seed,overlap⟩ := facts hP K E
  have r353 : 353∣1+17^e := (by decide +kernel : 353∣1+17^44).trans div
  have h353 := seed 353 (by norm_num) (by decide +kernel) (by decide +kernel) r353
  have h59 := close 59 (by norm_num) (by decide +kernel) (by decide +kernel) 353 h353 (by decide +kernel)
  have bad := unique 3 (by norm_num) (by decide +kernel) (by decide +kernel) 353 h353 59 h59 (by decide +kernel) (by decide +kernel)
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem z17d64 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+17^e)*(∏p∈P,(p+1))=2^(a+1)*17^e*(∏p∈P,p))
    (res : e%(2*64)=64) : False := by
  have K := prime_dvd_prime_pow (z:=17) (e:=e) (by decide +kernel)
  have div := one_add_pow_dvd_of_odd_mul (z:=17) res
  obtain ⟨close,_,unique,_,_,squares,seed,overlap⟩ := facts hP K E
  have r769 : 769∣1+17^e := (by decide +kernel : 769∣1+17^64).trans div
  have h769 := seed 769 (by norm_num) (by decide +kernel) (by decide +kernel) r769
  have h11 := close 11 (by norm_num) (by decide +kernel) (by decide +kernel) 769 h769 (by decide +kernel)
  have h5 := close 5 (by norm_num) (by decide +kernel) (by decide +kernel) 769 h769 (by decide +kernel)
  have bad := unique 3 (by norm_num) (by decide +kernel) (by decide +kernel) 5 h5 11 h11 (by decide +kernel) (by decide +kernel)
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem z17d128 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+17^e)*(∏p∈P,(p+1))=2^(a+1)*17^e*(∏p∈P,p))
    (res : e%(2*128)=128) : False := by
  have K := prime_dvd_prime_pow (z:=17) (e:=e) (by decide +kernel)
  have div := one_add_pow_dvd_of_odd_mul (z:=17) res
  obtain ⟨close,_,unique,_,_,squares,seed,overlap⟩ := facts hP K E
  have r3329 : 3329∣1+17^e := (by decide +kernel : 3329∣1+17^128).trans div
  have h3329 := seed 3329 (by norm_num) (by decide +kernel) (by decide +kernel) r3329
  exact squares 3 (by norm_num) (by decide +kernel) (by decide +kernel) 3329 h3329 (by decide +kernel)

theorem exclusions17 {a e : ℕ} {P : Finset ℕ} (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+17^e)*(∏p∈P,(p+1))=2^(a+1)*17^e*(∏p∈P,p)) :
    ∀d∈({2,8,12,16,28,32,44,64,128} : Finset ℕ), e%(2*d)≠d := by
  intro d hd
  simp only [Finset.mem_insert,Finset.mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact z17d2 hP E
  · exact z17d8 hP E
  · exact z17d12 hP E
  · exact z17d16 hP E
  · exact z17d28 hP E
  · exact z17d32 hP E
  · exact z17d44 hP E
  · exact z17d64 hP E
  · exact z17d128 hP E
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem z19d2 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+19^e)*(∏p∈P,(p+1))=2^(a+1)*19^e*(∏p∈P,p))
    (res : e%(2*2)=2) : False := by
  have K := prime_dvd_prime_pow (z:=19) (e:=e) (by decide +kernel)
  have div := one_add_pow_dvd_of_odd_mul (z:=19) res
  obtain ⟨close,_,unique,_,_,squares,seed,overlap⟩ := facts hP K E
  have r181 : 181∣1+19^e := (by decide +kernel : 181∣1+19^2).trans div
  have h181 := seed 181 (by norm_num) (by decide +kernel) (by decide +kernel) r181
  have h13 := close 13 (by norm_num) (by decide +kernel) (by decide +kernel) 181 h181 (by decide +kernel)
  have bad := unique 7 (by norm_num) (by decide +kernel) (by decide +kernel) 181 h181 13 h13 (by decide +kernel) (by decide +kernel)
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem z19d4 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+19^e)*(∏p∈P,(p+1))=2^(a+1)*19^e*(∏p∈P,p))
    (res : e%(2*4)=4) : False := by
  have K := prime_dvd_prime_pow (z:=19) (e:=e) (by decide +kernel)
  have div := one_add_pow_dvd_of_odd_mul (z:=19) res
  obtain ⟨close,_,unique,_,_,squares,seed,overlap⟩ := facts hP K E
  have r17 : 17∣1+19^e := (by decide +kernel : 17∣1+19^4).trans div
  have h17 := seed 17 (by norm_num) (by decide +kernel) (by decide +kernel) r17
  exact squares 3 (by norm_num) (by decide +kernel) (by decide +kernel) 17 h17 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem z19d8 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+19^e)*(∏p∈P,(p+1))=2^(a+1)*19^e*(∏p∈P,p))
    (res : e%(2*8)=8) : False := by
  have K := prime_dvd_prime_pow (z:=19) (e:=e) (by decide +kernel)
  have div := one_add_pow_dvd_of_odd_mul (z:=19) res
  obtain ⟨close,_,unique,_,_,squares,seed,overlap⟩ := facts hP K E
  have r15073 : 15073∣1+19^e := (by decide +kernel : 15073∣1+19^8).trans div
  have h15073 := seed 15073 (by norm_num) (by decide +kernel) (by decide +kernel) r15073
  have h7537 := close 7537 (by norm_num) (by decide +kernel) (by decide +kernel) 15073 h15073 (by decide +kernel)
  have h3769 := close 3769 (by norm_num) (by decide +kernel) (by decide +kernel) 7537 h7537 (by decide +kernel)
  have h29 := close 29 (by norm_num) (by decide +kernel) (by decide +kernel) 3769 h3769 (by decide +kernel)
  have h5 := close 5 (by norm_num) (by decide +kernel) (by decide +kernel) 3769 h3769 (by decide +kernel)
  have bad := unique 3 (by norm_num) (by decide +kernel) (by decide +kernel) 5 h5 29 h29 (by decide +kernel) (by decide +kernel)
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem z19d16 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+19^e)*(∏p∈P,(p+1))=2^(a+1)*19^e*(∏p∈P,p))
    (res : e%(2*16)=16) : False := by
  have K := prime_dvd_prime_pow (z:=19) (e:=e) (by decide +kernel)
  have div := one_add_pow_dvd_of_odd_mul (z:=19) res
  obtain ⟨close,_,unique,_,_,squares,seed,overlap⟩ := facts hP K E
  have r97 : 97∣1+19^e := (by decide +kernel : 97∣1+19^16).trans div
  have h97 := seed 97 (by norm_num) (by decide +kernel) (by decide +kernel) r97
  exact squares 7 (by norm_num) (by decide +kernel) (by decide +kernel) 97 h97 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem z19d96 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+19^e)*(∏p∈P,(p+1))=2^(a+1)*19^e*(∏p∈P,p))
    (res : e%(2*96)=96) : False := by
  have K := prime_dvd_prime_pow (z:=19) (e:=e) (by decide +kernel)
  have div := one_add_pow_dvd_of_odd_mul (z:=19) res
  obtain ⟨close,_,unique,_,_,squares,seed,overlap⟩ := facts hP K E
  have r193 : 193∣1+19^e := (by decide +kernel : 193∣1+19^96).trans div
  have h193 := seed 193 (by norm_num) (by decide +kernel) (by decide +kernel) r193
  have h97 := close 97 (by norm_num) (by decide +kernel) (by decide +kernel) 193 h193 (by decide +kernel)
  exact squares 7 (by norm_num) (by decide +kernel) (by decide +kernel) 97 h97 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem z19d128 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+19^e)*(∏p∈P,(p+1))=2^(a+1)*19^e*(∏p∈P,p))
    (res : e%(2*128)=128) : False := by
  have K := prime_dvd_prime_pow (z:=19) (e:=e) (by decide +kernel)
  have div := one_add_pow_dvd_of_odd_mul (z:=19) res
  obtain ⟨close,_,unique,_,_,squares,seed,overlap⟩ := facts hP K E
  have r257 : 257∣1+19^e := (by decide +kernel : 257∣1+19^128).trans div
  have h257 := seed 257 (by norm_num) (by decide +kernel) (by decide +kernel) r257
  have h43 := close 43 (by norm_num) (by decide +kernel) (by decide +kernel) 257 h257 (by decide +kernel)
  have h11 := close 11 (by norm_num) (by decide +kernel) (by decide +kernel) 43 h43 (by decide +kernel)
  have bad := unique 3 (by norm_num) (by decide +kernel) (by decide +kernel) 257 h257 11 h11 (by decide +kernel) (by decide +kernel)
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem z19d224 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+19^e)*(∏p∈P,(p+1))=2^(a+1)*19^e*(∏p∈P,p))
    (res : e%(2*224)=224) : False := by
  have K := prime_dvd_prime_pow (z:=19) (e:=e) (by decide +kernel)
  have div := one_add_pow_dvd_of_odd_mul (z:=19) res
  obtain ⟨close,_,unique,_,_,squares,seed,overlap⟩ := facts hP K E
  have r449 : 449∣1+19^e := (by decide +kernel : 449∣1+19^224).trans div
  have h449 := seed 449 (by norm_num) (by decide +kernel) (by decide +kernel) r449
  exact squares 3 (by norm_num) (by decide +kernel) (by decide +kernel) 449 h449 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem z19d320 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+19^e)*(∏p∈P,(p+1))=2^(a+1)*19^e*(∏p∈P,p))
    (res : e%(2*320)=320) : False := by
  have K := prime_dvd_prime_pow (z:=19) (e:=e) (by decide +kernel)
  have div := one_add_pow_dvd_of_odd_mul (z:=19) res
  obtain ⟨close,_,unique,_,_,squares,seed,overlap⟩ := facts hP K E
  have r641 : 641∣1+19^e := (by decide +kernel : 641∣1+19^320).trans div
  have h641 := seed 641 (by norm_num) (by decide +kernel) (by decide +kernel) r641
  have h107 := close 107 (by norm_num) (by decide +kernel) (by decide +kernel) 641 h641 (by decide +kernel)
  exact squares 3 (by norm_num) (by decide +kernel) (by decide +kernel) 107 h107 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem z19d576 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+19^e)*(∏p∈P,(p+1))=2^(a+1)*19^e*(∏p∈P,p))
    (res : e%(2*576)=576) : False := by
  have K := prime_dvd_prime_pow (z:=19) (e:=e) (by decide +kernel)
  have div := one_add_pow_dvd_of_odd_mul (z:=19) res
  obtain ⟨close,_,unique,_,_,squares,seed,overlap⟩ := facts hP K E
  have r1153 : 1153∣1+19^e := (by decide +kernel : 1153∣1+19^576).trans div
  have h1153 := seed 1153 (by norm_num) (by decide +kernel) (by decide +kernel) r1153
  have h577 := close 577 (by norm_num) (by decide +kernel) (by decide +kernel) 1153 h1153 (by decide +kernel)
  exact squares 17 (by norm_num) (by decide +kernel) (by decide +kernel) 577 h577 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem z19d704 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+19^e)*(∏p∈P,(p+1))=2^(a+1)*19^e*(∏p∈P,p))
    (res : e%(2*704)=704) : False := by
  have K := prime_dvd_prime_pow (z:=19) (e:=e) (by decide +kernel)
  have div := one_add_pow_dvd_of_odd_mul (z:=19) res
  obtain ⟨close,_,unique,_,_,squares,seed,overlap⟩ := facts hP K E
  have r1409 : 1409∣1+19^e := (by decide +kernel : 1409∣1+19^704).trans div
  have h1409 := seed 1409 (by norm_num) (by decide +kernel) (by decide +kernel) r1409
  have h5 := close 5 (by norm_num) (by decide +kernel) (by decide +kernel) 1409 h1409 (by decide +kernel)
  have bad := unique 3 (by norm_num) (by decide +kernel) (by decide +kernel) 1409 h1409 5 h5 (by decide +kernel) (by decide +kernel)
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem z19d768 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+19^e)*(∏p∈P,(p+1))=2^(a+1)*19^e*(∏p∈P,p))
    (res : e%(2*768)=768) : False := by
  have K := prime_dvd_prime_pow (z:=19) (e:=e) (by decide +kernel)
  have div := one_add_pow_dvd_of_odd_mul (z:=19) res
  obtain ⟨close,_,unique,_,_,squares,seed,overlap⟩ := facts hP K E
  have r15361 : 15361∣1+19^e := (by decide +kernel : 15361∣1+19^768).trans div
  have h15361 := seed 15361 (by norm_num) (by decide +kernel) (by decide +kernel) r15361
  have h7681 := close 7681 (by norm_num) (by decide +kernel) (by decide +kernel) 15361 h15361 (by decide +kernel)
  have h167 := close 167 (by norm_num) (by decide +kernel) (by decide +kernel) 7681 h7681 (by decide +kernel)
  have h23 := close 23 (by norm_num) (by decide +kernel) (by decide +kernel) 7681 h7681 (by decide +kernel)
  have bad := unique 3 (by norm_num) (by decide +kernel) (by decide +kernel) 23 h23 167 h167 (by decide +kernel) (by decide +kernel)
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem z19d832 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+19^e)*(∏p∈P,(p+1))=2^(a+1)*19^e*(∏p∈P,p))
    (res : e%(2*832)=832) : False := by
  have K := prime_dvd_prime_pow (z:=19) (e:=e) (by decide +kernel)
  have div := one_add_pow_dvd_of_odd_mul (z:=19) res
  obtain ⟨close,_,unique,_,_,squares,seed,overlap⟩ := facts hP K E
  have r3329 : 3329∣1+19^e := (by decide +kernel : 3329∣1+19^832).trans div
  have h3329 := seed 3329 (by norm_num) (by decide +kernel) (by decide +kernel) r3329
  exact squares 3 (by norm_num) (by decide +kernel) (by decide +kernel) 3329 h3329 (by decide +kernel)

theorem exclusions19 {a e : ℕ} {P : Finset ℕ} (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+19^e)*(∏p∈P,(p+1))=2^(a+1)*19^e*(∏p∈P,p)) :
    ∀d∈({2,4,8,16,96,128,224,320,576,704,768,832} : Finset ℕ), e%(2*d)≠d := by
  intro d hd
  simp only [Finset.mem_insert,Finset.mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact z19d2 hP E
  · exact z19d4 hP E
  · exact z19d8 hP E
  · exact z19d16 hP E
  · exact z19d96 hP E
  · exact z19d128 hP E
  · exact z19d224 hP E
  · exact z19d320 hP E
  · exact z19d576 hP E
  · exact z19d704 hP E
  · exact z19d768 hP E
  · exact z19d832 hP E
end FiveBasesChains

/-! Legendre's factorial estimate bounds the total binary charge below a cutoff. -/
namespace FiveBasesCutoff
open Finset

theorem total {Q : Finset ℕ} {b : ℕ → ℕ} {M : ℕ}
    (small : ∀q∈Q,q≤M) (charge : ∀q∈Q,b q≤padicValNat 2 (q+1)) :
    ∑q∈Q,b q≤M := by
  have sub : Q ⊆ range (M+1) := fun q hq => mem_range.mpr (Nat.lt_succ_of_le (small q hq))
  have inside := Finset.sum_le_sum charge
  have extend := Finset.sum_le_sum_of_subset (f:=fun q => padicValNat 2 (q+1)) sub
  have eq : (∑q∈range (M+1),padicValNat 2 (q+1))=padicValNat 2 (M+1).factorial := by
    simp only [←Nat.factorization_def _ Nat.prime_two]
    rw [←Nat.factorization_prod_apply (fun q (_ : q∈range (M+1)) => by omega : ∀q∈range (M+1),q+1≠0),
      Finset.prod_range_add_one_eq_factorial]
  exact inside.trans (extend.trans (eq.le.trans
    (Nat.lt_succ_iff.mp (padicValNat_factorial_lt_of_ne_zero 2 (Nat.succ_ne_zero M)))))

end FiveBasesCutoff
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R2_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
/-- Unresolved high binary exponents when 11 is the only repeated odd prime. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    let e := n.factorization 11
    (∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=11) →
    32≤a → 1025≤e → Even a → Even e →
    (∀d∈({6,8,12,14,20,28,32,44,48,80,112,128} : Finset ℕ), e%(2*d)≠d) →
    a%20≠10 → a%28≠14 → a%8≠4 → a%4096≠2048 →
    (∀r∈({4,5,6,7,8,9,10,12,13,14,15,16,17,18,19,21,22,23,25,26,27,28,29,30,31,32} : Finset ℕ), a%2^(r+1)≠2^r) → (∑ q ∈ (((n.primeFactors.erase 2).filter (fun q => ¬q∣2^(padicValNat 2 n)+1)).filter (fun q => 2*q≤1+11^(n.factorization 11))), padicValNat 2 (1+q^n.factorization q))≤B

/-- Unresolved high binary exponents when 17 is the only repeated odd prime. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    let e := n.factorization 17
    (∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=17) →
    32≤a → 1025≤e → Even a → Even e →
    (∀d∈({2,8,12,16,28,32,44,64,128} : Finset ℕ), e%(2*d)≠d) →
    a%20≠10 → a%28≠14 → a%16≠8 → a%4096≠2048 →
    (∀r∈({4,5,6,7,8,9,10,12,13,14,15,16,17,18,19,21,22,23,25,26,27,28,29,30,31,32} : Finset ℕ), a%2^(r+1)≠2^r) → (∑ q ∈ (((n.primeFactors.erase 2).filter (fun q => ¬q∣2^(padicValNat 2 n)+1)).filter (fun q => 2*q≤1+17^(n.factorization 17))), padicValNat 2 (1+q^n.factorization q))≤B

/-- Unresolved high binary exponents when 19 is the only repeated odd prime. -/
def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    let e := n.factorization 19
    (∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=19) →
    32≤a → 1025≤e → Even a → Even e →
    (∀d∈({2,4,8,16,96,128,224,320,576,704,768,832} : Finset ℕ), e%(2*d)≠d) →
    a%20≠10 → a%28≠14 → a%8≠4 → a%16≠8 → a%4096≠2048 →
    (∀r∈({4,5,6,7,8,9,10,12,13,14,15,16,17,18,19,21,22,23,25,26,27,28,29,30,31,32} : Finset ℕ), a%2^(r+1)≠2^r) → (∑ q ∈ (((n.primeFactors.erase 2).filter (fun q => ¬q∣2^(padicValNat 2 n)+1)).filter (fun q => 2*q≤1+19^(n.factorization 19))), padicValNat 2 (1+q^n.factorization q))≤B

/-- The even binary exponent for the two Mersenne bases. The independent
argument of AtTheGallows in #44492 proves this input with A = 31. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, (z=7 ∨ z=31) →
    (∀p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=z) → Even (padicValNat 2 n) → padicValNat 2 n≤A

private theorem charge_le {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (z : ℕ) :
    (∑ q ∈ (((n.primeFactors.erase 2).filter (fun q => ¬q∣2^(padicValNat 2 n)+1)).filter (fun q => 2*q≤1+z^(n.factorization z))), padicValNat 2 (1+q^n.factorization q))≤1+padicValNat 2 n := by
  let Q := ((n.primeFactors.erase 2).filter (fun q => ¬q∣2^(padicValNat 2 n)+1)).filter
    (fun q => 2*q≤1+z^(n.factorization z))
  have sub : Q ⊆ n.primeFactors := fun q hq =>
    Finset.mem_of_mem_erase (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have b := SuccessorBudgets.budget h.2.ne' (OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h) sub 2
  change (∑ q∈Q,padicValNat 2 (1+q^n.factorization q))≤1+padicValNat 2 n
  calc
    _ = ∑ q∈Q,(1+q^n.factorization q).factorization 2 := Finset.sum_congr rfl fun q _ =>
      (Nat.factorization_def _ Nat.prime_two).symm
    _ ≤ _ := b.trans_eq (by rw [Nat.prime_two.factorization_self,Nat.factorization_def n Nat.prime_two])

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R2.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩ ⟨D,hD⟩
  refine ⟨max (max 32 (D+1)) (max (1+31^1024) (max A (max B C))),?_⟩
  intro n h z hz
  dsimp only
  intro unique _ _ _ _ _ _ m20 m28 m8 m16 m4096 levels even
  change (∑ q ∈ (((n.primeFactors.erase 2).filter (fun q => ¬q∣2^(padicValNat 2 n)+1)).filter (fun q => 2*q≤1+z^(n.factorization z))), padicValNat 2 (1+q^n.factorization q))≤_
  have cb := charge_le h z
  by_cases small : padicValNat 2 n≤31
  · omega
  have high : 32≤padicValNat 2 n := by omega
  have bal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h
  by_cases mers : z=7 ∨ z=31
  · have b := hD n h z mers unique even
    omega
  have cases : z=11 ∨ z=17 ∨ z=19 := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    omega

  by_cases boundedE : n.factorization z≤1024
  · let M := (1+z^(n.factorization z))/2
    let Q := ((n.primeFactors.erase 2).filter (fun q => ¬q∣2^(padicValNat 2 n)+1)).filter
      (fun q => 2*q≤1+z^(n.factorization z))
    have cutoff := FiveBasesCutoff.total (Q:=Q) (M:=M)
      (b:=fun q => padicValNat 2 (1+q^(n.factorization q)))
      (fun q hq => by have sq := (Finset.mem_filter.mp hq).2; dsimp [M]; omega)
      (fun q hq => by
        have inErase := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
        have prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase inErase)
        exact Erdos1052Supply.component_charge_le_successor (prime.odd_of_ne_two (Finset.mem_erase.mp inErase).1))
    have zpos : 0<z := by omega
    have bound := (Nat.pow_le_pow_right zpos boundedE).trans
      (Nat.pow_le_pow_left (by omega : z≤31) 1024)
    have bm : M≤1+(31:ℕ)^1024 := by
      calc
        M ≤ 1+z^(n.factorization z) := Nat.div_le_self (1+z^(n.factorization z)) 2
        _ ≤ 1+(31:ℕ)^1024 := Nat.add_le_add_left bound 1
    exact (cutoff.trans bm).trans ((le_max_left _ _).trans (le_max_right _ _))
  have largeE : 1025≤n.factorization z := by omega
  have zp := ((unique z).mpr rfl).1
  have z2 := ((unique z).mpr rfl).2.1
  obtain ⟨zd,simple⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated h.2.ne' unique
  obtain ⟨hP,E⟩ := kernel_balance_one h (Nat.mem_primeFactors.mpr ⟨zp,zd,h.2.ne'⟩) z2 simple
  rw [Nat.factorization_def n Nat.prime_two] at E
  have power := FiveBasesParity.even_repeated hP cases even (by omega) E
  rcases cases with rfl|rfl|rfl
  · have hx := hA n h unique high largeE even power (FiveBasesChains.exclusions11 hP E) m20 (m28 (by decide)) (m8 (by decide)) (m4096 (by decide)) levels
    omega
  · have hx := hB n h unique high largeE even power (FiveBasesChains.exclusions17 hP E) m20 (m28 (by decide)) (m16 (by decide) (by decide) (by decide)) (m4096 (by decide)) levels
    omega
  · have hx := hC n h unique high largeE even power (FiveBasesChains.exclusions19 hP E) m20 (m28 (by decide)) (m8 (by decide)) (m16 (by decide) (by decide) (by decide)) (m4096 (by decide)) levels
    omega
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H3_R2_H2_R1
