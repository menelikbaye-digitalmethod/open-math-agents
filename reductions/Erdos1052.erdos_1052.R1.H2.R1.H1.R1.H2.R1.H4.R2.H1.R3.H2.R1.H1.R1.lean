import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R1

/-!
Put B = 257^1024 and write the exponent of 257 as 1024m. The odd part of
B+1 is 2 modulo 11. For a prime l dividing m outside 1 modulo 5, the
quotient (B^l+1)/(B+1) also differs from 1 modulo 11, since B has order 5
modulo 11. A shared odd prime would occur twice in the unitary divisor sum.
The two resulting roots are distinct. The second has l dividing its
predecessor. This supplies two bounded-depth obstructions to a path of
single-prime successors. We also exclude thirteen divisors of m by their
explicit factors and a collision at 3.
The single-root level-ten observation is due to @thematthewdunlop-cpu.
The factor 1130497 of 257^3072+1 is recorded by FactorDB.
-/
-- uses note #258122

open private OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R1.root_free from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R1_H1_R1

theorem prime_off_one (M : ℕ) (hM : 0 < M) (h : M % 11 ≠ 1) :
    ∃ q : ℕ, q.Prime ∧ q ∣ M ∧ q % 11 ≠ 1 := by
  induction M using induction_on_primes with
  | zero => omega
  | one => omega
  | prime_mul p m hp ih =>
    by_cases hp1 : p % 11 = 1
    · have hm : m % 11 ≠ 1 := fun h1 => h (by rw [Nat.mul_mod, hp1, h1])
      obtain ⟨q, hq, hd, hr⟩ := ih (Nat.pos_of_mul_pos_left hM) hm
      exact ⟨q, hq, hd.trans (dvd_mul_left _ _), hr⟩
    · exact ⟨p, hp, dvd_mul_right _ _, hp1⟩

theorem base_mod_eleven : (257 : ℕ)^1024 % 11 = 3 := by decide +kernel

theorem quotient_off_one {l C : ℕ} (hl : l % 5 ≠ 1)
    (hC : 1 + (257^1024)^l = (257^1024+1)*C) : C % 11 ≠ 1 := by
  intro h1
  have mul := congrArg (fun x : ℕ => x % 11) hC
  have period : (3:ℕ)^l % 11 = 3^(l%5) % 11 := by
    conv_lhs => rw [← Nat.mod_add_div l 5, pow_add, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod (3^5), show 3^5%11=1 by decide, one_pow]
    simp
  change (1+(257^1024)^l)%11 = ((257^1024+1)*C)%11 at mul
  rw [Nat.add_mod, Nat.pow_mod, base_mod_eleven, period,
    Nat.mul_mod, Nat.add_mod (257^1024), base_mod_eleven, h1] at mul
  have bound := Nat.mod_lt l (by decide : 0<5)
  generalize l%5 = z at bound hl mul
  interval_cases z <;> norm_num at *

theorem odd_layer {b l m : ℕ} (hm : Odd m) (hd : l ∣ m) :
    1 + b^l ∣ 1 + b^m := by
  obtain ⟨v,rfl⟩ := hd
  have hv := (Nat.odd_mul.mp hm).2
  simpa only [pow_mul,one_pow,add_comm] using hv.nat_add_dvd_pow_add_pow (b^l) 1

theorem unitary_seed {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) :
    1+257^n.factorization 257 ∣ 2*n := by
  have hd : 257 ∣ n := (dvd_pow_self 257 two_ne_zero).trans ((hs 257).mpr rfl).2.2
  have mem := Nat.mem_primeFactors.mpr ⟨(by norm_num : Nat.Prime 257), hd, hn.2.ne'⟩
  exact (Finset.dvd_prod_of_mem (fun p => 1+p^n.factorization p) mem).trans
    (dvd_of_eq (OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn))

theorem odd_layer_squarefree {n m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (he : n.factorization 257=1024*m) (hm : Odd m)
    {q : ℕ} (hq : q.Prime) (ho : q ≠ 2) :
    ¬ q^2 ∣ 1+(257^1024)^m := by
  intro hd
  have seed := unitary_seed hn hs
  rw [he,pow_mul] at seed
  have cop := (Nat.coprime_primes hq Nat.prime_two).mpr ho
  have sq : q^2 ∣ n := (cop.pow_left 2).dvd_of_dvd_mul_left (hd.trans seed)
  have heq := (hs q).mp ⟨hq,ho,sq⟩
  subst q
  have pos : m ≠ 0 := by obtain ⟨v,hv⟩ := hm; omega
  have core : 257 ∣ (257^1024)^m :=
    (dvd_pow_self 257 (by decide : 1024≠0)).trans (dvd_pow_self _ pos)
  have both := (dvd_pow_self 257 two_ne_zero).trans hd
  omega

theorem coprime_multiplier {n m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (he : n.factorization 257=1024*m) (hm : Odd m) :
    Nat.Coprime m (257^1024+1) := by
  apply Nat.coprime_of_dvd
  intro q hq hdM hdB
  obtain ⟨C,hC,hmod⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_quot_mod
    (z:=257^1024) hm
  have eq : C % q = m % q := (Nat.ModEq.of_dvd hdB hmod)
  have hdC := Nat.dvd_of_mod_eq_zero (eq.trans (Nat.mod_eq_zero_of_dvd hdM))
  have hd2 : q^2 ∣ 1+(257^1024)^m := by rw [hC,pow_two]; exact Nat.mul_dvd_mul hdB hdC
  have ho : q ≠ 2 := by
    rintro rfl
    have := Nat.odd_iff.mp hm
    have := Nat.mod_eq_zero_of_dvd hdM
    omega
  exact odd_layer_squarefree hn hs he hm hq ho hd2

/-- The dyadic order argument is the one in R257Next.root_mod, with a variable odd base. -/
theorem dyadic_order {b q : ℕ} (pr : q.Prime) (odd : q ≠ 2) (hd : q ∣ 1+b^1024) :
    2048 ∣ q-1 := by
  let : Fact q.Prime := ⟨pr⟩
  have hcast := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hcast
  have hpow : (b : ZMod q)^1024 = -1 := by linear_combination hcast
  have minus : (-1 : ZMod q) ≠ 1 := by
    intro h
    have two : (2 : ZMod q) = 0 := by linear_combination -h
    have dv := (ZMod.natCast_eq_zero_iff (2:ℕ) q).mp (by exact_mod_cast two)
    exact odd ((Nat.dvd_prime Nat.prime_two).mp dv |>.resolve_left pr.ne_one)
  have nz : (b : ZMod q) ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : (1024:ℕ) ≠ 0)] at hpow
    exact one_ne_zero (neg_eq_zero.mp hpow.symm)
  have order : orderOf (b:ZMod q) = 2^(10+1) := by
    apply orderOf_eq_prime_pow (p:=2) (n:=10)
    · exact hpow.trans_ne minus
    · change ((b:ZMod q)^2048)=1
      rw [show (2048:ℕ)=1024*2 by decide,pow_mul,hpow]
      norm_num
  change 2^(10+1) ∣ q-1
  rw [←order]
  exact ZMod.orderOf_dvd_card_sub_one nz

theorem second_order {b l q : ℕ} (lp : l.Prime) (qp : q.Prime) (odd : q≠2)
    (hd : q∣1+b^l) (fresh : ¬q∣b+1) : l ∣ q-1 := by
  let : Fact q.Prime := ⟨qp⟩
  have eq := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at eq
  have powneg : (b:ZMod q)^l = -1 := by linear_combination eq
  have two : (2:ZMod q)≠0 := by
    intro z
    exact odd (((Nat.dvd_prime Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast z))).resolve_left qp.ne_one)
  have nonsq : (b:ZMod q)^2 ≠ 1 := by
    intro sq
    rcases (sq_eq_one_iff.mp sq) with h|h
    · rw [h,one_pow] at powneg
      exact two (by linear_combination powneg)
    · apply fresh
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      rw [h]
      ring
  have power : ((b:ZMod q)^2)^l = 1 := by
    rw [←pow_mul,Nat.mul_comm,pow_mul,powneg]
    norm_num
  have order := (Nat.dvd_prime lp).mp (orderOf_dvd_of_pow_eq_one power)
  have result := order.resolve_left (fun h => nonsq (orderOf_eq_one_iff.mp h))
  have nz : (b:ZMod q) ≠ 0 := by
    rintro h
    rw [h,zero_pow lp.ne_zero] at powneg
    exact one_ne_zero (neg_eq_zero.mp powneg.symm)
  rw [←result]
  exact ZMod.orderOf_dvd_card_sub_one (pow_ne_zero 2 nz)

theorem first_root :
    ∃ q : ℕ, q.Prime ∧ q ∣ (257^1024+1)/2 ∧ q%11≠1 ∧ 2048∣q-1 := by
  let F : ℕ := (257^1024+1)/2
  obtain ⟨q, pr, dv, hr⟩ := prime_off_one F (by decide +kernel) (by decide +kernel)
  have odd : q≠2 := fun h => (by decide +kernel : ¬2∣F) (h ▸ dv)
  have eq : 1+257^1024=2*F := by decide +kernel
  exact ⟨q,pr,dv,hr,dyadic_order pr odd (eq ▸ dv.trans (dvd_mul_left _ _))⟩

theorem layer_roots {n m l : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (he : n.factorization 257 = 1024*m) (hm : Odd m)
    (lp : l.Prime) (lm : l∣m) (l5 : l%5≠1) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p≠q ∧ p∣(257^1024+1)/2 ∧
      q∣((257^1024)^l+1)/(257^1024+1) ∧ ¬q∣257^1024+1 ∧
      p%11≠1 ∧ q%11≠1 ∧ 2048∣p-1 ∧ 2048∣q-1 ∧ l∣q-1 := by
  let b : ℕ := 257^1024
  have lo : Odd l := (Nat.odd_mul.mp (show Odd (l*(m/l)) by rwa [Nat.mul_div_cancel' lm])).1
  obtain ⟨C,hC,res⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_quot_mod (z:=b) lo
  have Cpos : 0<C := by
    by_contra! h
    rw [show C=0 by omega,mul_zero] at hC
    omega
  obtain ⟨p,pp,pdv,pr,po⟩ := first_root
  obtain ⟨q,qp,qdv,qr⟩ := prime_off_one C Cpos (quotient_off_one l5 hC)
  have hodd : q≠2 := by
    rintro rfl
    have b2 : 2∣b+1 := by decide +kernel
    have four : 4∣1+b^l := hC ▸ Nat.mul_dvd_mul b2 qdv
    have b4 : b%4=1 := by decide +kernel
    have pow4 : b^l%4=1 := by rw [Nat.pow_mod,b4,one_pow]; decide
    omega
  have fresh : ¬q∣b+1 := by
    intro h
    apply odd_layer_squarefree hn hs he hm qp hodd
    apply Dvd.dvd.trans _ (odd_layer (b:=b) hm lm)
    rw [hC,pow_two]
    exact Nat.mul_dvd_mul h qdv
  have pbase : p∣b+1 := pdv.trans (Nat.div_dvd_of_dvd (by decide +kernel : 2∣b+1))
  have qcore : q∣1+b^l := hC ▸ qdv.trans (dvd_mul_left _ _)
  have dq : q∣1+(257^l)^1024 := by
    dsimp [b] at qcore
    rwa [←pow_mul,mul_comm (1024:ℕ) l,pow_mul] at qcore
  have divform : (b^l+1)/(b+1)=C := by
    rw [add_comm (b^l),hC,Nat.mul_div_cancel_left C (by omega : 0<b+1)]
  refine ⟨p,q,pp,qp,fun eq => fresh (eq ▸ pbase),pdv,?_,fresh,pr,qr,po,
    dyadic_order qp hodd dq,second_order lp qp hodd qcore fresh⟩
  change q∣(b^l+1)/(b+1)
  rwa [divform]

theorem eleven_on_halves (t : Nat) (ht : t % 11 ≠ 0) :
    ∃ j : Fin 10, 11 ∣ 1 + 2^(j.val+2)*t := by
  have lookup : ∀ s : Fin 11, s.val ≠ 0 →
      ∃ j : Fin 10, (1+2^(j.val+2)*s.val)%11=0 := by decide
  obtain ⟨j,h⟩ := lookup ⟨t%11,Nat.mod_lt _ (by decide)⟩ ht
  refine ⟨j,Nat.dvd_of_mod_eq_zero ?_⟩
  change (1+2^(j.val+2)*(t%11))%11=0 at h
  rw [Nat.add_mod, Nat.mul_mod] at h ⊢
  simpa only [Nat.mod_mod] using h

theorem proper_factor_on_halves (t : Nat) (ht : t%11 ≠ 0) :
    ∃ j : Fin 10, 11 ∣ 1+2^(j.val+2)*t ∧ 1+2^(j.val+2)*t ≠ 11 := by
  obtain ⟨j,h⟩ := eleven_on_halves t ht
  refine ⟨j,h,?_⟩
  rw [Nat.pow_add, Nat.mul_assoc]
  have : 2^j.val * (2^2*t) = 4*(2^j.val*t) := by
    simp [Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc]
  omega


/-- Concrete obstructions to divisors of the odd multiplier at dyadic level ten. -/
theorem multiplier_sieve {n m : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (he : n.factorization 257=1024*m) (hm : Odd m) :
    ∀ s ∈ ({3,17,23,59,97,109,113,121,127,227,229,277,281}:Finset ℕ), ¬s∣m := by
  let b : ℕ := 257^1024
  let K := 1+257^n.factorization 257
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨hzn, simple⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated hn.2.ne' hs
  obtain ⟨hp,E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨hz,hzn,hn.2.ne'⟩) (by decide) simple
  have hk := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prime_dvd_prime_pow (e:=n.factorization 257) hz
  obtain ⟨step,_,unique,_,_,_,kern,_⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.facts hp hk E
  have Kform : K=1+b^m := by dsimp only [K,b]; rw [he,pow_mul]
  have K12 : K%12=2 := by
    rw [Kform,Nat.add_mod,Nat.pow_mod,show b%12=1 by decide +kernel,one_pow]
    decide
  have K257 : ¬257∣K := by
    have pos : m≠0 := by obtain ⟨v,h⟩:=hm; omega
    have hd := (dvd_pow_self 257 (by decide : 1024≠0)).trans (dvd_pow_self b pos)
    rw [Kform]
    omega
  have free := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R1.root_free K12 K257 (fun p pr ne nz => kern p pr ne (by simpa using nz))
    (fun p pr ne nz dv => odd_layer_squarefree hn hs he hm pr ne (by simpa [pow_two, Kform] using dv))
    (unique 3 (by decide) (by decide) (by decide))
  have layer {s d : ℕ} (sm : s∣m) (cert : (b^s)%d+1=d) : d∣K := by
    rw [Kform]
    apply Dvd.dvd.trans _ (odd_layer (b:=b) hm sm)
    refine ⟨b^s/d+1,?_⟩
    have := Nat.mod_add_div (b^s) d
    rw [mul_add,mul_one]
    omega
  have noThree (sm : 3∣m) : False := by
    have d : 1130497∣K := layer sm (by
      change (257^1024)^3%1130497+1=1130497; decide +kernel)
    have p := kern 1130497 (by norm_num) (by decide) (by decide) d
    have p1 := step 15277 (by norm_num) (by decide) (by decide) 1130497 p (by decide)
    have p2 := step 7639 (by norm_num) (by decide) (by decide) 15277 p1 (by decide)
    have p3 := step 5 (by decide) (by decide) (by decide) 7639 p2 (by decide)
    have p4 := step 191 (by norm_num) (by decide) (by decide) 7639 p2 (by decide)
    exact (by decide : (5:ℕ)≠191) (unique 3 (by decide) (by decide) (by decide)
      5 p3 191 p4 (by decide) (by decide))
  have bad (s d : ℕ) (sm : s∣m) (ho : d%2=1) (hr : d%3=2) (cert : (b^s)%d+1=d) :
      False := free d ho hr (layer sm cert)
  intro s mem sm
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact noThree sm
  · exact bad 17 526661633 sm (by decide) (by decide) (by
      rw [Nat.pow_mod b, show b % 526661633 = 127264809 by decide +kernel])
  · exact bad 23 188417 sm (by decide) (by decide) (by
      rw [Nat.pow_mod b, show b % 188417 = 96180 by decide +kernel])
  · exact bad 59 120833 sm (by decide) (by decide) (by
      rw [Nat.pow_mod b, show b % 120833 = 71903 by decide +kernel])
  · exact bad 97 340695041 sm (by decide) (by decide) (by
      rw [Nat.pow_mod b, show b % 340695041 = 12001771 by decide +kernel])
  · exact bad 109 1785857 sm (by decide) (by decide) (by
      rw [Nat.pow_mod b, show b % 1785857 = 199468 by decide +kernel])
  · exact bad 113 925697 sm (by decide) (by decide) (by
      rw [Nat.pow_mod b, show b % 925697 = 568626 by decide +kernel])
  · exact bad 121 495617 sm (by decide) (by decide) (by
      rw [Nat.pow_mod b, show b % 495617 = 484266 by decide +kernel])
  · exact bad 127 520193 sm (by decide) (by decide) (by
      rw [Nat.pow_mod b, show b % 520193 = 503895 by decide +kernel])
  · exact bad 227 6043649 sm (by decide) (by decide) (by
      rw [Nat.pow_mod b, show b % 6043649 = 5825075 by decide +kernel])
  · exact bad 229 5158913 sm (by decide) (by decide) (by
      rw [Nat.pow_mod b, show b % 5158913 = 281685 by decide +kernel])
  · exact bad 277 2836481 sm (by decide) (by decide) (by
      rw [Nat.pow_mod b, show b % 2836481 = 1114730 by decide +kernel] <;> decide +kernel)
  · exact bad 281 575489 sm (by decide) (by decide) (by
      rw [Nat.pow_mod b, show b % 575489 = 100386 by decide +kernel] <;> decide +kernel)

theorem composite_half {p : ℕ} (pr : p.Prime) (oddClass : p%11≠1) (ord : 2048∣p-1) :
    ∃ h : Fin 10, 11 ∣ (p-1)/2^h.val+1 ∧ (p-1)/2^h.val+1 ≠ 11 := by
  obtain ⟨t,ht⟩ := ord
  have pos := pr.two_le
  have off : t%11≠0 := by omega
  obtain ⟨j,dv,ne⟩ := proper_factor_on_halves t off
  let h : Fin 10 := ⟨9-j.val,by omega⟩
  have table : ∀ j : Fin 10, 2048=2^(9-j.val)*2^(j.val+2) := by decide
  have value : (p-1)/2^h.val=2^(j.val+2)*t := by
    rw [ht,table j,mul_assoc]
    exact Nat.mul_div_cancel_left _ (by positivity)
  exact ⟨h, by rwa [value,add_comm], by rwa [value,add_comm]⟩

/-- The fixed multiplier has only prime factors congruent to one modulo five. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → (∀ l : ℕ, l.Prime → l∣m → l%5=1) →
    m.Coprime (257^1024+1) →
    (∀ s ∈ ({3,17,23,59,97,109,113,121,127,227,229,277,281}:Finset ℕ), ¬s∣m) →
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) →
      padicValNat 2 n % 16=8 → n.factorization 257=1024*m → padicValNat 2 n≤A

/-- Two separate factors of the seed force distinct roots and a composite half for each root. -/
def H2 : Prop :=
  ∀ m l p q : ℕ, Odd m → l.Prime → l∣m → l%5≠1 →
    m.Coprime (257^1024+1) →
    (∀ s ∈ ({3,17,23,59,97,109,113,121,127,227,229,277,281}:Finset ℕ), ¬s∣m) →
    p.Prime → q.Prime → p≠q → p∣(257^1024+1)/2 →
    q∣((257^1024)^l+1)/(257^1024+1) → ¬q∣257^1024+1 →
    p%11≠1 → q%11≠1 → 2048∣p-1 → 2048∣q-1 → l∣q-1 →
    (∀ r ∈ ({p,q}:Finset ℕ), ∃ h : Fin 10, 11∣(r-1)/2^h.val+1 ∧ (r-1)/2^h.val+1≠11) →
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ v, v.Prime ∧ v≠2 ∧ v^2∣n ↔ v=257) →
      padicValNat 2 n % 16=8 → n.factorization 257=1024*m → padicValNat 2 n≤A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R1.H1 := by
  classical
  intro one two E
  have fixed (m : ℕ) : ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) →
      padicValNat 2 n%16=8 → n.factorization 257=1024*m → Odd m → padicValNat 2 n≤A := by
    by_cases inhabited : ∃ n : ℕ, Erdos1052.IsUnitaryPerfect n ∧
      (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257) ∧ n.factorization 257=1024*m ∧ Odd m
    · obtain ⟨n,hn,hs,he,hm⟩ := inhabited
      have cop := coprime_multiplier hn hs he hm
      have sieve := multiplier_sieve hn hs he hm
      by_cases all : ∀ l : ℕ, l.Prime → l∣m → l%5=1
      · obtain ⟨A,hA⟩ := one m hm all cop sieve
        exact ⟨A,fun x hx xs ha xe _ => hA x hx xs ha xe⟩
      · push Not at all
        obtain ⟨l,lp,lm,l5⟩ := all
        obtain ⟨p,q,pp,qp,ne,pd,qd,fresh,pc,qc,po,qo,lord⟩ := layer_roots hn hs he hm lp lm l5
        have halves : ∀ r ∈ ({p,q}:Finset ℕ), ∃ h : Fin 10, 11∣(r-1)/2^h.val+1 ∧ (r-1)/2^h.val+1≠11 := by
          intro r hr
          simp only [Finset.mem_insert,Finset.mem_singleton] at hr
          rcases hr with rfl|rfl
          · exact composite_half pp pc po
          · exact composite_half qp qc qo
        obtain ⟨A,hA⟩ := two m l p q hm lp lm l5 cop sieve pp qp ne pd qd fresh pc qc po qo lord halves
        exact ⟨A,fun x hx xs ha xe _ => hA x hx xs ha xe⟩
    · exact ⟨0,fun n hn hs _ he hm => (inhabited ⟨n,hn,hs,he,hm⟩).elim⟩
  let bound (m : ℕ) := (fixed m).choose
  refine ⟨(Finset.range (E+1)).sup bound,?_⟩
  intro n hn hs ha _ hE hmod
  let m := 2*(n.factorization 257/2048)+1
  have he : n.factorization 257=1024*m := by dsimp [m]; omega
  have hm : Odd m := ⟨_,rfl⟩
  have member : m∈Finset.range (E+1) := Finset.mem_range.mpr (by omega)
  exact ((fixed m).choose_spec n hn hs ha he hm).trans (Finset.le_sup (f:=bound) member)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R1_H1_R1
