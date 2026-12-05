import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2

-- uses note #216097
-- uses note #241478
-- Credit: @Acelogic

/-! Successors of primes dividing the repeated component plus one

For the three residual primes 23, 41 and 53, six consecutive valuation classes
are impossible, so 2048 divides the core exponent and every odd prime divisor
of the core component plus one is 1 modulo 4096. FactorDB supplied candidate
divisors for the finite search. Divisibility, primality where needed, and the
factor-graph contradiction are all checked here.

The reduction separates successors supported only on the core and 2 from
successors which necessarily reach a smaller simple prime. In the first
case, the pure successor exponent is a multiple of 256, or of 512 for 53.
The elementary ternary witness and successor ideas are due to
@pwamsley2015 (#216097) and @mitchell-finance (#241478). -/

namespace SuccessorSieve
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one prime_dvd_prime_pow facts)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

theorem forced_2048 {n z : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (zs : z=23 ∨ z=41 ∨ z=53)
    (unique : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=z) (hm : padicValNat 2 n % 4=2)
    (he : 32 ∣ n.factorization z) : 2048 ∣ n.factorization z := by

  let squareMod (z q k : ℕ) : ℕ := Nat.rec (z % q) (fun _ r => r^2 % q) k
  have square_zero (z q : ℕ) : squareMod z q 0 = z%q := rfl
  have square_step (z q k : ℕ) : squareMod z q (k+1) = (squareMod z q k)^2%q := rfl
  let closes (z p : ℕ) (l : List ℕ) : Bool :=
    (List.rec (motive := fun _ => ℕ → Bool)
      (fun u => decide (5 ∣ u+1 ∨ (u≠5 ∧ 3 ∣ u+1)))
      (fun r _ next u => decide (r.Prime ∧ r≠2 ∧ r≠z ∧ r ∣ u+1) && next r) l) p
  have close_nil (z p : ℕ) : closes z p [] = decide (5 ∣ p+1 ∨ (p≠5 ∧ 3 ∣ p+1)) := rfl
  have close_cons (z p r : ℕ) (l : List ℕ) : closes z p (r::l) =
      (decide (r.Prime ∧ r≠2 ∧ r≠z ∧ r ∣ p+1) && closes z r l) := rfl
  let modPower (q f a e : ℕ) : ℕ :=
    (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ _ => 1%q)
      (fun _ next x t => ((if t%2=1 then x else 1)*next (x^2%q) (t/2))%q) f) a e
  have power_zero (q a e : ℕ) : modPower q 0 a e = 1%q := rfl
  have power_step (q f a e : ℕ) : modPower q (f+1) a e =
      ((if e%2=1 then a else 1) * modPower q f (a^2%q) (e/2))%q := rfl

  have squareMod_correct (z q k : ℕ) : squareMod z q k = z^(2^k) % q := by
    induction k with
    | zero => simp [square_zero]
    | succ k ih => rw [square_step,ih,pow_succ 2 k,pow_mul,← Nat.pow_mod]

  have signature_dvd {z q k : ℕ} (hq : 1 < q) (sig : squareMod z q k + 1 = q) :
      q ∣ z^(2^k)+1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, ← squareMod_correct, Nat.mod_eq_of_lt hq, sig, Nat.mod_self]

  have closes_sound {z : ℕ} {P : Finset ℕ}
      (five : ∀ p ∈ P, ¬ 5 ∣ p+1) (three : ∀ p ∈ P, 3 ∣ p+1 → p=5)
      (step : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ z → ∀ p ∈ P, r ∣ p+1 → r ∈ P)
      (chain : List ℕ) {p : ℕ} (hp : p ∈ P) (hit : closes z p chain = true) : False := by
    induction chain generalizing p with
    | nil =>
      simp only [close_nil,decide_eq_true_eq] at hit
      rcases hit with h | ⟨ne,h⟩
      · exact five p hp h
      · exact ne (three p hp h)
    | cons r tail ih =>
      simp only [close_cons,Bool.and_eq_true,decide_eq_true_eq] at hit
      obtain ⟨⟨prime,ne2,nez,hd⟩,rest⟩ := hit
      exact ih (step r prime ne2 nez p hp hd) rest

  have exclude_of_prime {n z q k : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime) (hz7 : 7 ≤ z)
      (unique : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=z) (hm : padicValNat 2 n % 4 = 2)
      (hq : 2 < q) (qz : q ≠ z) (qp : q.Prime) (sig : squareMod z q k + 1 = q) (chain : List ℕ) (hit : closes z q chain = true) :
      n.factorization z % 2^(k+1) ≠ 2^k := by
    intro cls
    let e := n.factorization z
    have split : e = 2^k * (2 * (e / 2^(k+1)) + 1) := by
      change e % 2^(k+1) = 2^k at cls
      calc e = e % 2^(k+1) + 2^(k+1) * (e / 2^(k+1)) := (Nat.mod_add_div ..).symm
           _ = _ := by rw [cls]; simp only [pow_succ]; ring
    have lift : z^(2^k)+1 ∣ 1+z^e := by
      conv_rhs => rw [split,pow_mul,add_comm]
      simpa using (show Odd (2*(e/2^(k+1))+1) from ⟨_,rfl⟩).nat_add_dvd_pow_add_pow (z^(2^k)) 1
    obtain ⟨hzn,hs⟩ := simple_of_unique_repeated h.2.ne' unique
    have zpf := Nat.mem_primeFactors.mpr ⟨hz,hzn,h.2.ne'⟩
    obtain ⟨hP,E⟩ := kernel_balance_one h zpf (by omega) hs
    rw [Nat.factorization_def n Nat.prime_two] at E
    obtain ⟨S1,S2,S3,S4,_,_,S7,_⟩ := facts hP (prime_dvd_prime_pow hz) E
    have off {r : ℕ} (hne : r≠z) : r ∉ ({z} : Finset ℕ) := by simpa using hne
    have seed5 : 5 ∣ 2^(padicValNat 2 n)+1 := by
      obtain ⟨j,eq⟩ : ∃ j, padicValNat 2 n = 4*j+2 := ⟨padicValNat 2 n / 4, by omega⟩
      apply Nat.dvd_of_mod_eq_zero
      rw [eq,pow_add,pow_mul,Nat.add_mod,Nat.mul_mod,Nat.pow_mod]
      norm_num
    have f5 := S2 5 (by decide) (by decide) (off (by omega)) seed5
    have five := S4 5 (by decide) (by decide) (off (by omega)) seed5
    have three := fun p hp hd => S3 3 (by decide) (by decide) (off (by omega)) p hp 5 f5 hd (by decide)
    have mem := S7 q qp (by omega) (off qz) ((signature_dvd (by omega) sig).trans lift)
    exact closes_sound five three (fun r hr hn hne => S1 r hr hn (off hne)) chain mem hit


  /- A divisor congruent to two modulo three has a prime factor of this residue.
      This elementary induction is also used in community note #216097. -/
  have prime_two_residue (f : ℕ) : f % 3 = 2 → ∃ p, p.Prime ∧ p ∣ f ∧ p % 3 = 2 := by
    induction f using induction_on_primes with
    | zero => simp
    | one => simp
    | prime_mul p a hp ih =>
      intro h
      rw [Nat.mul_mod] at h
      by_cases pr : p%3=2
      · exact ⟨p,hp,dvd_mul_right ..,pr⟩
      have ar : a%3=2 := by
        have ap := Nat.mod_lt p (by decide : 0 < 3)
        have aa := Nat.mod_lt a (by decide : 0 < 3)
        rcases (show p%3=0 ∨ p%3=1 by omega) with h0 | h1
        · simp [h0] at h
        · simpa [h1] using h
      obtain ⟨r,hr,dvd,res⟩ := ih ar
      exact ⟨r,hr,dvd.trans (dvd_mul_left ..),res⟩

  have exclude_composite {n z k f : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
      (hz : z.Prime) (hz7 : 7 ≤ z) (unique : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=z)
      (hm : padicValNat 2 n % 4 = 2)
      (hf : 1 < f) (odd : Odd f) (rem : f%3=2) (fz : f%z≠0) (f5 : f%5≠0)
      (sig : squareMod z f k+1=f) : n.factorization z % 2^(k+1) ≠ 2^k := by
    obtain ⟨p,prime,dvd,res⟩ := prime_two_residue f rem
    have p2 : p ≠ 2 := by
      intro eq
      rw [eq] at dvd
      have := Nat.odd_iff.mp odd
      omega
    have large : 2 < p := by have := prime.two_le; omega
    have p5 : p ≠ 5 := by rintro rfl; exact f5 (Nat.mod_eq_zero_of_dvd dvd)
    have pz : p ≠ z := by rintro rfl; exact fz (Nat.mod_eq_zero_of_dvd dvd)
    have dh := dvd.trans (signature_dvd hf sig)
    have modp : (z^(2^k)+1)%p=0 := Nat.mod_eq_zero_of_dvd dh
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < p)] at modp
    have bound := Nat.mod_lt (z^(2^k)) (by omega : 0 < p)
    have pos := Nat.le_of_dvd (by omega : 0 < z^(2^k)%p+1) (Nat.dvd_of_mod_eq_zero modp)
    have psig : squareMod z p k+1=p := by rw [squareMod_correct]; omega
    apply exclude_of_prime h hz hz7 unique hm large pz prime psig []
    simp only [close_nil,decide_eq_true_eq]
    exact Or.inr ⟨p5,by omega⟩

  /- Read factors with multiplicity to certify the complete factorization of p−1. -/
  have prime_in_factor_list {p : ℕ} (hp : p.Prime) (fs : List ℕ)
      (pr : ∀ r ∈ fs, Nat.Prime r) (dvd : p ∣ fs.prod) : p ∈ fs := by
    induction fs with
    | nil => simp [hp.not_dvd_one] at dvd
    | cons x xs ih =>
      rw [List.prod_cons] at dvd
      rcases hp.dvd_mul.mp dvd with h | h
      · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (pr x (by simp))).mp h))
      · exact List.mem_cons.mpr (Or.inr (ih (fun r hr => pr r (by simp [hr])) h))

  have modPower_correct (q : ℕ) : ∀ f a e : ℕ, e < 2^f → modPower q f a e = a^e % q := by
    intro f
    induction f with
    | zero =>
      intro a e he
      have : e=0 := by simpa using he
      subst e
      simp [power_zero]
    | succ f ih =>
      intro a e he
      rw [pow_succ] at he
      rw [power_step,ih _ _ (by omega), ← Nat.pow_mod, Nat.mul_mod_mod, ← pow_mul]
      split_ifs with h
      · rw [← pow_succ' a,show 2*(e/2)+1=e by omega]
      · rw [one_mul,show 2*(e/2)=e by omega]

  have lucas_check {p a f : ℕ} (hp : 1 < p) (fuel : p < 2^f)
      (fs : List ℕ) (pr : ∀ r ∈ fs, Nat.Prime r) (prod : fs.prod=p-1)
      (one : modPower p f a (p-1)=1)
      (proper : ∀ r ∈ fs, modPower p f a ((p-1)/r)≠1) : p.Prime := by
    let : NeZero p := ⟨by omega⟩
    let : Fact (1 < p) := ⟨hp⟩
    apply lucas_primality p (a : ZMod p)
    · apply ZMod.val_injective
      rw [← Nat.cast_pow,ZMod.val_natCast,ZMod.val_one,← modPower_correct p f a (p-1) (by omega)]
      exact one
    · intro r hr hd eq
      have mem := prime_in_factor_list hr fs pr (prod ▸ hd)
      have v := congrArg ZMod.val eq
      rw [← Nat.cast_pow, ZMod.val_natCast, ← modPower_correct p f a _ (by
        have := Nat.div_le_self (p-1) r; omega)] at v
      exact proper r mem (by simpa [ZMod.val_one, Nat.mod_eq_of_lt hp] using v)

  have prime_2 : Nat.Prime 2 := by norm_num

  have prime_3 : Nat.Prime 3 := by norm_num

  have prime_31 : Nat.Prime 31 := by norm_num

  have prime_4013 : Nat.Prime 4013 := by norm_num

  have prime_11 : Nat.Prime 11 := by norm_num

  have prime_5 : Nat.Prime 5 := by norm_num

  have prime_1229 : Nat.Prime 1229 := by norm_num


  have prime_36871 : Nat.Prime 36871 := by
    apply lucas_check (p := 36871) (a := 15) (f := 16) (by decide) (by decide) [2, 3, 5, 1229]
    · simp [prime_2, prime_3, prime_5, prime_1229]
    · decide
    · dsimp only [modPower]; decide +kernel
    · intro r hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> dsimp only [modPower] <;> decide +kernel


  have prime_811163 : Nat.Prime 811163 := by
    apply lucas_check (p := 811163) (a := 2) (f := 20) (by decide) (by decide) [2, 11, 36871]
    · simp [prime_2, prime_11, prime_36871]
    · decide
    · dsimp only [modPower]; decide +kernel
    · intro r hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl <;> dsimp only [modPower] <;> decide +kernel

  have prime_1619 : Nat.Prime 1619 := by norm_num


  have prime_2710207 : Nat.Prime 2710207 := by
    apply lucas_check (p := 2710207) (a := 3) (f := 22) (by decide) (by decide) [2, 3, 3, 3, 31, 1619]
    · simp [prime_2, prime_3, prime_31, prime_1619]
    · decide
    · dsimp only [modPower]; decide +kernel
    · intro r hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [modPower] <;> decide +kernel


  have prime_16261243 : Nat.Prime 16261243 := by
    apply lucas_check (p := 16261243) (a := 2) (f := 24) (by decide) (by decide) [2, 3, 2710207]
    · simp [prime_2, prime_3, prime_2710207]
    · decide
    · dsimp only [modPower]; decide +kernel
    · intro r hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl <;> dsimp only [modPower] <;> decide +kernel


  have prime_1260241990896941895937 : Nat.Prime 1260241990896941895937 := by
    apply lucas_check (p := 1260241990896941895937) (a := 5) (f := 71) (by decide) (by decide) [2, 2, 2, 2, 2, 2, 2, 2, 3, 31, 4013, 811163, 16261243]
    · simp [prime_2, prime_3, prime_31, prime_4013, prime_811163, prime_16261243]
    · decide
    · dsimp only [modPower]; decide +kernel
    · intro r hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [modPower] <;> decide +kernel

  have prime_307 : Nat.Prime 307 := by norm_num

  have prime_7 : Nat.Prime 7 := by norm_num

  have prime_1451 : Nat.Prime 1451 := by norm_num


  have prime_218416129 : Nat.Prime 218416129 := by
    apply lucas_check (p := 218416129) (a := 19) (f := 28) (by decide) (by decide) [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 7, 7, 1451]
    · simp [prime_2, prime_3, prime_7, prime_1451]
    · decide
    · dsimp only [modPower]; decide +kernel
    · intro r hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [modPower] <;> decide +kernel

  have prime_37 : Nat.Prime 37 := by norm_num

  have prime_181 : Nat.Prime 181 := by norm_num

  have prime_137 : Nat.Prime 137 := by norm_num

  have prime_2383 : Nat.Prime 2383 := by norm_num


  have prime_652943 : Nat.Prime 652943 := by
    apply lucas_check (p := 652943) (a := 5) (f := 20) (by decide) (by decide) [2, 137, 2383]
    · simp [prime_2, prime_137, prime_2383]
    · decide
    · dsimp only [modPower]; decide +kernel
    · intro r hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl <;> dsimp only [modPower] <;> decide +kernel


  have prime_8745518543 : Nat.Prime 8745518543 := by
    apply lucas_check (p := 8745518543) (a := 5) (f := 34) (by decide) (by decide) [2, 37, 181, 652943]
    · simp [prime_2, prime_37, prime_181, prime_652943]
    · decide
    · dsimp only [modPower]; decide +kernel
    · intro r hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> dsimp only [modPower] <;> decide +kernel


  have prime_268662329640961 : Nat.Prime 268662329640961 := by
    apply lucas_check (p := 268662329640961) (a := 23) (f := 48) (by decide) (by decide) [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 8745518543]
    · simp [prime_2, prime_3, prime_5, prime_8745518543]
    · decide
    · dsimp only [modPower]; decide +kernel
    · intro r hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [modPower] <;> decide +kernel

  have prime_647 : Nat.Prime 647 := by norm_num


  have prime_194101 : Nat.Prime 194101 := by
    apply lucas_check (p := 194101) (a := 2) (f := 18) (by decide) (by decide) [2, 2, 3, 5, 5, 647]
    · simp [prime_2, prime_3, prime_5, prime_647]
    · decide
    · dsimp only [modPower]; decide +kernel
    · intro r hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [modPower] <;> decide +kernel

  have prime_43 : Nat.Prime 43 := by norm_num
  have excludes_23_5 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
      (unique : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=23) (hm : padicValNat 2 n % 4=2) :
      n.factorization 23 % 2^(5+1) ≠ 2^5 := by
    exact exclude_composite (f := 257) h (by norm_num) (by decide) unique hm
      (by decide) (by decide) (by decide) (by decide) (by decide) (by dsimp only [squareMod]; decide +kernel)
  have excludes_23_6 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
      (unique : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=23) (hm : padicValNat 2 n % 4=2) :
      n.factorization 23 % 2^(6+1) ≠ 2^6 := by
    exact exclude_of_prime h (by norm_num) (by decide) unique hm
      (q := 1260241990896941895937) (by decide) (by decide) prime_1260241990896941895937 (by dsimp only [squareMod]; decide +kernel) [307, 11] (by simp [close_nil,close_cons, prime_307, prime_11])
  have excludes_23_7 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
      (unique : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=23) (hm : padicValNat 2 n % 4=2) :
      n.factorization 23 % 2^(7+1) ≠ 2^7 := by
    exact exclude_composite (f := 179130288069377) h (by norm_num) (by decide) unique hm
      (by decide) (by decide) (by decide) (by decide) (by decide) (by dsimp only [squareMod]; decide +kernel)
  have excludes_23_8 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
      (unique : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=23) (hm : padicValNat 2 n % 4=2) :
      n.factorization 23 % 2^(8+1) ≠ 2^8 := by
    exact exclude_composite (f := 60982384663752733499877167536356353) h (by norm_num) (by decide) unique hm
      (by decide) (by decide) (by decide) (by decide) (by decide) (by dsimp only [squareMod]; decide +kernel)
  have excludes_23_9 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
      (unique : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=23) (hm : padicValNat 2 n % 4=2) :
      n.factorization 23 % 2^(9+1) ≠ 2^9 := by
    exact exclude_composite (f := 19927944770561) h (by norm_num) (by decide) unique hm
      (by decide) (by decide) (by decide) (by decide) (by decide) (by dsimp only [squareMod]; decide +kernel)
  have excludes_23_10 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
      (unique : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=23) (hm : padicValNat 2 n % 4=2) :
      n.factorization 23 % 2^(10+1) ≠ 2^10 := by
    exact exclude_composite (f := 333174736076801) h (by norm_num) (by decide) unique hm
      (by decide) (by decide) (by decide) (by decide) (by decide) (by dsimp only [squareMod]; decide +kernel)
  have excludes_41_5 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
      (unique : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=41) (hm : padicValNat 2 n % 4=2) :
      n.factorization 41 % 2^(5+1) ≠ 2^5 := by
    exact exclude_composite (f := 31468795771145892353) h (by norm_num) (by decide) unique hm
      (by decide) (by decide) (by decide) (by decide) (by decide) (by dsimp only [squareMod]; decide +kernel)
  have excludes_41_6 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
      (unique : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=41) (hm : padicValNat 2 n % 4=2) :
      n.factorization 41 % 2^(6+1) ≠ 2^6 := by
    exact exclude_composite (f := 93040814849) h (by norm_num) (by decide) unique hm
      (by decide) (by decide) (by decide) (by decide) (by decide) (by dsimp only [squareMod]; decide +kernel)
  have excludes_41_7 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
      (unique : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=41) (hm : padicValNat 2 n % 4=2) :
      n.factorization 41 % 2^(7+1) ≠ 2^7 := by
    exact exclude_composite (f := 257) h (by norm_num) (by decide) unique hm
      (by decide) (by decide) (by decide) (by decide) (by decide) (by dsimp only [squareMod]; decide +kernel)
  have excludes_41_8 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
      (unique : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=41) (hm : padicValNat 2 n % 4=2) :
      n.factorization 41 % 2^(8+1) ≠ 2^8 := by
    exact exclude_composite (f := 59393) h (by norm_num) (by decide) unique hm
      (by decide) (by decide) (by decide) (by decide) (by decide) (by dsimp only [squareMod]; decide +kernel)
  have excludes_41_9 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
      (unique : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=41) (hm : padicValNat 2 n % 4=2) :
      n.factorization 41 % 2^(9+1) ≠ 2^9 := by
    exact exclude_of_prime h (by norm_num) (by decide) unique hm
      (q := 218416129) (by decide) (by decide) prime_218416129 (by dsimp only [squareMod]; decide +kernel) [] (by dsimp only [closes]; decide)
  have excludes_41_10 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
      (unique : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=41) (hm : padicValNat 2 n % 4=2) :
      n.factorization 41 % 2^(10+1) ≠ 2^10 := by
    exact exclude_composite (f := 133121) h (by norm_num) (by decide) unique hm
      (by decide) (by decide) (by decide) (by decide) (by decide) (by dsimp only [squareMod]; decide +kernel)
  have excludes_53_5 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
      (unique : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=53) (hm : padicValNat 2 n % 4=2) :
      n.factorization 53 % 2^(5+1) ≠ 2^5 := by
    exact exclude_composite (f := 3283525959862263846587393) h (by norm_num) (by decide) unique hm
      (by decide) (by decide) (by decide) (by decide) (by decide) (by dsimp only [squareMod]; decide +kernel)
  have excludes_53_6 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
      (unique : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=53) (hm : padicValNat 2 n % 4=2) :
      n.factorization 53 % 2^(6+1) ≠ 2^6 := by
    exact exclude_composite (f := 10775964591637121) h (by norm_num) (by decide) unique hm
      (by decide) (by decide) (by decide) (by decide) (by decide) (by dsimp only [squareMod]; decide +kernel)
  have excludes_53_7 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
      (unique : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=53) (hm : padicValNat 2 n % 4=2) :
      n.factorization 53 % 2^(7+1) ≠ 2^7 := by
    exact exclude_composite (f := 257) h (by norm_num) (by decide) unique hm
      (by decide) (by decide) (by decide) (by decide) (by decide) (by dsimp only [squareMod]; decide +kernel)
  have excludes_53_8 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
      (unique : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=53) (hm : padicValNat 2 n % 4=2) :
      n.factorization 53 % 2^(8+1) ≠ 2^8 := by
    exact exclude_composite (f := 36353) h (by norm_num) (by decide) unique hm
      (by decide) (by decide) (by decide) (by decide) (by decide) (by dsimp only [squareMod]; decide +kernel)
  have excludes_53_9 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
      (unique : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=53) (hm : padicValNat 2 n % 4=2) :
      n.factorization 53 % 2^(9+1) ≠ 2^9 := by
    exact exclude_composite (f := 25601) h (by norm_num) (by decide) unique hm
      (by decide) (by decide) (by decide) (by decide) (by decide) (by dsimp only [squareMod]; decide +kernel)
  have excludes_53_10 {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
      (unique : ∀ p, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=53) (hm : padicValNat 2 n % 4=2) :
      n.factorization 53 % 2^(10+1) ≠ 2^10 := by
    exact exclude_of_prime h (by norm_num) (by decide) unique hm
      (q := 268662329640961) (by decide) (by decide) prime_268662329640961 (by dsimp only [squareMod]; decide +kernel) [194101, 43, 11] (by simp [close_nil,close_cons, prime_194101, prime_43, prime_11])

  /- Successive elimination of the valuation classes from five through ten. -/
  have lift_power {e k : ℕ} (div : 2^k ∣ e) (exc : e % 2^(k+1) ≠ 2^k) : 2^(k+1) ∣ e := by
    obtain ⟨m,rfl⟩ := div
    rw [pow_succ] at exc ⊢
    rw [Nat.mul_mod_mul_left] at exc
    have even : 2 ∣ m := by
      by_contra bad
      have rem : m%2=1 := by omega
      simp [rem] at exc
    exact Nat.mul_dvd_mul_left _ even

  rcases zs with rfl | rfl | rfl
  · have d5 : 2^5 ∣ n.factorization 23 := he
    have d6 := lift_power d5 (excludes_23_5 h unique hm)
    have d7 := lift_power d6 (excludes_23_6 h unique hm)
    have d8 := lift_power d7 (excludes_23_7 h unique hm)
    have d9 := lift_power d8 (excludes_23_8 h unique hm)
    have d10 := lift_power d9 (excludes_23_9 h unique hm)
    have d11 := lift_power d10 (excludes_23_10 h unique hm)
    exact d11
  · have d5 : 2^5 ∣ n.factorization 41 := he
    have d6 := lift_power d5 (excludes_41_5 h unique hm)
    have d7 := lift_power d6 (excludes_41_6 h unique hm)
    have d8 := lift_power d7 (excludes_41_7 h unique hm)
    have d9 := lift_power d8 (excludes_41_8 h unique hm)
    have d10 := lift_power d9 (excludes_41_9 h unique hm)
    have d11 := lift_power d10 (excludes_41_10 h unique hm)
    exact d11
  · have d5 : 2^5 ∣ n.factorization 53 := he
    have d6 := lift_power d5 (excludes_53_5 h unique hm)
    have d7 := lift_power d6 (excludes_53_6 h unique hm)
    have d8 := lift_power d7 (excludes_53_7 h unique hm)
    have d9 := lift_power d8 (excludes_53_8 h unique hm)
    have d10 := lift_power d9 (excludes_53_9 h unique hm)
    have d11 := lift_power d10 (excludes_53_10 h unique hm)
    exact d11


theorem donor_congruence {z e q t : ℕ} (he : 2^t ∣ e) (hq : q.Prime) (odd : q≠2)
    (div : q ∣ z^e+1) : 2^(t+1) ∣ q-1 := by
  obtain ⟨j,rfl⟩ := he
  let : Fact q.Prime := ⟨hq⟩
  let x : ZMod q := (z : ZMod q)^j
  have hz := (ZMod.natCast_eq_zero_iff ..).mpr div
  push_cast at hz
  rw [mul_comm (2^t) j,pow_mul] at hz
  have neg : x^(2^t) = -1 := by change ((z:ZMod q)^j)^(2^t) = -1; linear_combination hz
  have nontriv : (-1 : ZMod q) ≠ 1 := by
    intro eq
    have zero : (2 : ZMod q)=0 := by linear_combination -eq
    have hd2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast zero)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd2
    have := hq.two_le
    omega
  have nz : x ≠ 0 := by
    intro zero
    rw [zero,zero_pow (by positivity)] at neg
    exact one_ne_zero (neg_eq_zero.mp neg.symm)
  have top : x^(2^(t+1))=1 := by rw [pow_succ 2 t,pow_mul,neg]; ring
  have ord := orderOf_eq_prime_pow (neg ▸ nontriv) top
  exact ord ▸ ZMod.orderOf_dvd_card_sub_one nz

set_option maxRecDepth 10000 in
theorem pure_successor {q z j : ℕ} (zs : z=23 ∨ z=41 ∨ z=53) (big : 2 < q)
    (cong : 4096 ∣ q-1) (pure : q+1=2*z^j) :
    (if z=53 then 512 else 256) ∣ j ∧ 2*z^(if z=53 then 512 else 256) ≤ q+1 := by
  have hz := (show z=23 ∨ z=41 ∨ z=53 from zs)
  let : Fact (1 < 2048) := ⟨by decide⟩
  have scale : (z^j)%2048=1 := by omega
  have power : (z : ZMod 2048)^j=1 := by
    apply ZMod.val_injective
    rw [← Nat.cast_pow,ZMod.val_natCast,ZMod.val_one]
    exact scale
  have order := orderOf_dvd_iff_pow_eq_one.mpr power
  have actual : orderOf (z : ZMod 2048) = (if z=53 then 512 else 256) := by
    rcases hz with rfl | rfl | rfl
    · exact orderOf_eq_prime_pow (p:=2) (n:=7) (by decide +kernel) (by decide +kernel)
    · exact orderOf_eq_prime_pow (p:=2) (n:=7) (by decide +kernel) (by decide +kernel)
    · exact orderOf_eq_prime_pow (p:=2) (n:=8) (by decide +kernel) (by decide +kernel)
  rw [actual] at order
  have pos : 0 < j := by
    by_contra! bad
    have eq : j=0 := by omega
    rw [eq,pow_zero] at pure
    omega
  have zpos : 0 < z := by omega
  exact ⟨order,pure ▸ (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right zpos (Nat.le_of_dvd pos order)))⟩

theorem other_child {q z : ℕ} (big : 2 < q) (cong : 4 ∣ q-1)
    (notPure : ¬ ∃ j : ℕ, q+1=2*z^j) :
    ∃ r : ℕ, r.Prime ∧ r≠2 ∧ r≠z ∧ r ∣ q+1 ∧ r < q := by
  classical
  let t := (q+1)/2
  have succ : q+1=2*t := by dsimp [t]; omega
  have odd : t%2=1 := by dsimp [t]; omega
  have pos : 0 < t := by omega
  by_contra! ban
  have one : t.factorization=Finsupp.single z (t.factorization z) := by
    ext r
    by_cases eq : r=z
    · simp [eq]
    rw [Finsupp.single_eq_of_ne eq]
    by_contra nz
    have pr := Nat.prime_of_mem_primeFactors (Nat.support_factorization (n:=t) ▸ Finsupp.mem_support_iff.mpr nz)
    have hd := Nat.dvd_of_mem_primeFactors (Nat.support_factorization (n:=t) ▸ Finsupp.mem_support_iff.mpr nz)
    have ne : r≠2 := by rintro rfl; omega
    have dq : r ∣ q+1 := succ ▸ hd.mul_left 2
    have le := Nat.le_of_dvd pos hd
    have := ban r pr ne eq dq
    omega
  exact notPure ⟨_,succ.trans (congrArg (fun v : ℕ => 2*v) (Nat.eq_pow_of_factorization_eq_single pos.ne' one))⟩


/-- Odd primes of the repeated-component successor and their noncore successors
    occur in the simple part of the unitary-perfect integer. -/
theorem reaches_simple {n z q r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hz : z.Prime) (hz7 : 7 ≤ z)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=z)
    (hm : padicValNat 2 n % 4=2)
    (qp : q.Prime) (qbig : 5 < q) (qd : q ∣ z^(n.factorization z)+1)
    (rp : r.Prime) (r2 : r≠2) (rz : r≠z) (rd : r ∣ q+1) :
    7 ≤ r ∧ r ∣ n ∧ n.factorization r=1 := by
  obtain ⟨hzn,hs⟩ := simple_of_unique_repeated h.2.ne' unique
  have zpf := Nat.mem_primeFactors.mpr ⟨hz,hzn,h.2.ne'⟩
  obtain ⟨hP,E⟩ := kernel_balance_one h zpf (by omega) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have positive := hz.factorization_pos_of_dvd h.2.ne' hzn
  have qz : q ≠ z := by
    rintro rfl
    have d := dvd_pow_self q positive.ne'
    have := (Nat.dvd_add_iff_right d).mpr qd
    exact qp.not_dvd_one this
  obtain ⟨S1,_,_,_,_,_,S7,_⟩ := facts hP (prime_dvd_prime_pow hz) E
  have off {x : ℕ} (ne : x≠z) : x ∉ ({z} : Finset ℕ) := by simpa using ne
  have mem := S7 q qp (by omega) (off qz) (by simpa [add_comm] using qd)
  have rm := S1 r rp r2 (off rz) q mem rd
  have in_n := Finset.mem_of_mem_erase (Finset.mem_filter.mp rm).1
  obtain ⟨_,_,five,three⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1.setup5 hP hz hz7 E hm
  have r3 : r≠3 := by rintro rfl; have := three q mem rd; omega
  have r5 : r≠5 := by rintro rfl; exact five q mem rd
  have ge : 7 ≤ r := by
    by_contra! small
    interval_cases r <;> first | omega | norm_num at rp
  exact ⟨ge,Nat.dvd_of_mem_primeFactors in_n,hs r in_n r2 rz⟩

end SuccessorSieve

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R2

/-- A pure successor occurs. The exponent and the size of this successor are constrained. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime →
    z ∈ ({23,37,41,53,61,71,79,83} : Finset ℕ) →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=z) →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4=2 →
    let e := n.factorization z
    let t := if z=23 ∨ z=41 ∨ z=53 then 11 else 5
    2^t ∣ e →
    (∀ q : ℕ, q.Prime → q≠2 → q ∣ z^e+1 → 2^(t+1) ∣ q-1) →
    let d := if z=53 then 512 else if z=23 ∨ z=41 then 256 else 1
    (∃ q j : ℕ, q.Prime ∧ q≠2 ∧ q ∣ z^e+1 ∧ q+1=2*z^j ∧ d ∣ j ∧ 2*z^d ≤ q+1) →
    padicValNat 2 n ≤ A

/-- Each odd donor reaches a strictly smaller simple noncore prime at least seven. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime →
    z ∈ ({23,37,41,53,61,71,79,83} : Finset ℕ) →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=z) →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4=2 →
    let e := n.factorization z
    let t := if z=23 ∨ z=41 ∨ z=53 then 11 else 5
    2^t ∣ e →
    (∀ q : ℕ, q.Prime → q≠2 → q ∣ z^e+1 → 2^(t+1) ∣ q-1) →
    (∀ q : ℕ, q.Prime → q≠2 → q ∣ z^e+1 →
      ∃ r : ℕ, r.Prime ∧ 7 ≤ r ∧ r≠z ∧ r ∣ q+1 ∧ r < q ∧ r ∣ n ∧ n.factorization r=1) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2.H1 := by
  rintro ⟨A, pureBound⟩ ⟨B, mixedBound⟩
  refine ⟨max A B, ?_⟩
  intro n perf z prime member unique he h20 h28 h4
  let e := n.factorization z
  let t := if z=23 ∨ z=41 ∨ z=53 then 11 else 5
  let d := if z=53 then 512 else if z=23 ∨ z=41 then 256 else 1
  have members : z=23 ∨ z=37 ∨ z=41 ∨ z=53 ∨ z=61 ∨ z=71 ∨ z=79 ∨ z=83 := by
    simpa only [Finset.mem_insert,Finset.mem_singleton] using member
  have z7 : 7 ≤ z := by omega
  have div : 2^t ∣ e := by
    dsimp [t]
    split_ifs with zs
    · exact SuccessorSieve.forced_2048 perf zs unique h4 (Nat.dvd_of_mod_eq_zero he)
    · exact Nat.dvd_of_mod_eq_zero he
  have congruent (q : ℕ) (hp : q.Prime) (odd : q≠2) (hd : q ∣ z^e+1) :
      2^(t+1) ∣ q-1 := SuccessorSieve.donor_congruence div hp odd hd
  have base : 64 ∣ 2^(t+1) := by dsimp [t]; split_ifs <;> decide
  have big (q : ℕ) (hp : q.Prime) (odd : q≠2) (hd : q ∣ z^e+1) : 5 < q := by
    have pos := hp.two_le
    have low := Nat.le_of_dvd (by omega : 0 < q-1) (base.trans (congruent q hp odd hd))
    omega
  by_cases pure : ∃ q j : ℕ, q.Prime ∧ q≠2 ∧ q ∣ z^e+1 ∧ q+1=2*z^j
  · obtain ⟨q,j,hp,odd,hd,eq⟩ := pure
    have qbig := big q hp odd hd
    have size : d ∣ j ∧ 2*z^d ≤ q+1 := by
      by_cases zs : z=23 ∨ z=41 ∨ z=53
      · have c4096 : 4096 ∣ q-1 := by simpa [t,zs] using congruent q hp odd hd
        have info := SuccessorSieve.pure_successor zs (by omega) c4096 eq
        rcases zs with rfl | rfl | rfl <;> exact info
      · have simple : d=1 := by dsimp [d]; split_ifs <;> tauto
        have jpos : 0 < j := by
          by_contra! zero
          have : j=0 := by omega
          rw [this,pow_zero] at eq
          omega
        rw [simple]
        exact ⟨one_dvd _,eq ▸ Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) jpos)⟩
    exact (pureBound n perf z prime member unique h20 h28 h4 div congruent
      ⟨q,j,hp,odd,hd,eq,size⟩).trans (le_max_left A B)
  · apply le_trans _ (le_max_right A B)
    apply mixedBound n perf z prime member unique h20 h28 h4 div congruent
    intro q hp odd hd
    have qbig := big q hp odd hd
    have c4 : 4 ∣ q-1 := (by decide : 4 ∣ 64).trans (base.trans (congruent q hp odd hd))
    have no : ¬ ∃ j : ℕ, q+1=2*z^j := fun ⟨j,eq⟩ => pure ⟨q,j,hp,odd,hd,eq⟩
    obtain ⟨r,rp,r2,rz,rd,lt⟩ := SuccessorSieve.other_child (by omega) c4 no
    obtain ⟨ge,dn,single⟩ := SuccessorSieve.reaches_simple perf prime z7 unique h4 hp qbig hd rp r2 rz rd
    exact ⟨r,rp,ge,rz,rd,lt,dn,single⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R2_H1_R2
