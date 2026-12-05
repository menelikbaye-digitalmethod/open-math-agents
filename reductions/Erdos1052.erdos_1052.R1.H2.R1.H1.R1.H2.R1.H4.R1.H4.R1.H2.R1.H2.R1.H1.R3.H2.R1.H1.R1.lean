import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R3_H2_R1
import Mathlib

/-!
For the branch with repeated odd prime 23, the 5-bearing Aurifeuillean half gives a
number m determined by q. Fix the forced primes and recursively factor p+1 for
each other prime p. The resulting multiplicative map T sends m to 2^i * 23^j * d,
where d divides 733 * 823 * 8191 * 8461. Exact interval arithmetic excludes j < 1684.
The two steps ask for uniform bounds on the powers of 2 and 23 in T(m).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R3_H2_R1_H1_R1

open Finset

private theorem mapped_prod_ge (l : List ℕ) (f : ℕ → ℕ) (h : ∀ p ∈ l, p ≤ f p) :
    l.prod ≤ (l.map f).prod := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.prod_cons]
    exact Nat.mul_le_mul (h _ (by simp)) (ih (fun p hp => h p (by simp [hp])))

/-- Fix the primes in F and recursively replace every other prime by its successor factors. -/
theorem terminal_map (F : Finset ℕ) (h2 : 2 ∈ F) : ∃ T : ℕ →* ℕ,
    (∀ p ∈ F, p.Prime → T p = p) ∧ (∀ p, p.Prime → p ∉ F → T p = T (p+1)) ∧ (∀ x, x ≤ T x) := by
  let step (p : ℕ) (prev : ∀ q, q < p → ℕ) :=
    if h : 2 < p ∧ p ∉ F then 2 * (((p+1)/2).primeFactorsList.attach.map (fun r =>
      prev r.val (by have := Nat.le_of_mem_primeFactorsList r.property; omega))).prod else p
  let w (p : ℕ) : ℕ := Nat.strongRecOn p step
  have rule (p : ℕ) : w p = step p (fun q _ => w q) := Nat.strongRecOn_eq step p
  let f (m : ℕ) := if m=0 then 0 else (m.primeFactorsList.map w).prod
  have fmul (x y : ℕ) : f (x*y) = f x*f y := by
    by_cases hx : x=0
    · simp [hx,f]
    by_cases hy : y=0
    · simp [hy,f]
    simpa [f,hx,hy] using ((Nat.perm_primeFactorsList_mul hx hy).map w).prod_eq
  let T : ℕ →* ℕ := {toFun := f, map_one' := by simp [f], map_mul' := fmul}
  have pr {p : ℕ} (hp : p.Prime) : T p = w p := by simp [T,f,hp.ne_zero,Nat.primeFactorsList_prime hp]
  have fix (p : ℕ) (hp : p ∈ F) (pp : p.Prime) : T p = p := by rw [pr pp,rule]; simp [step,hp]
  have large {p : ℕ} (hp : 2<p) (hf : p ∉ F) : w p = 2*T ((p+1)/2) := by
    rw [rule]; simp [step,hp,hf,T,f,show (p+1)/2 ≠ 0 by omega,List.map_subtype]
  refine ⟨T,fix,?_,?_⟩
  · intro p pp hf
    have odd := pp.eq_two_or_odd
    have bound := pp.two_le
    have ne : p≠2 := fun e => hf (e ▸ h2)
    have even : p+1=2*((p+1)/2) := by omega
    conv_rhs => rw [even,map_mul,fix _ h2 Nat.prime_two]
    rw [pr pp,large (by omega) hf]
  · intro m
    have primes (p : ℕ) : p.Prime → p ≤ w p := by
      induction p using Nat.strong_induction_on with
      | h p ih =>
        intro pp
        by_cases h : 2<p ∧ p∉F
        · have od := pp.eq_two_or_odd
          have pos : (p+1)/2 ≠ 0 := by omega
          have ge := mapped_prod_ge ((p+1)/2).primeFactorsList w (fun r hr => ih r
            (by have := Nat.le_of_mem_primeFactorsList hr; omega) (Nat.prime_of_mem_primeFactorsList hr))
          rw [Nat.prod_primeFactorsList pos] at ge
          have Tge : (p+1)/2 ≤ T ((p+1)/2) := by simpa [T,f,pos] using ge
          rw [large h.1 h.2]; omega
        · rw [rule]; simp [step,h]
    by_cases hz : m=0
    · simp [hz]
    have ge := mapped_prod_ge m.primeFactorsList w (fun p hp => primes p (Nat.prime_of_mem_primeFactorsList hp))
    simpa [T,f,hz,Nat.prod_primeFactorsList hz] using ge


private theorem core_simple {p : ℕ} (h : p ∈ ({3,5,7,13,103,367,733,823,4231,8191,8461} : Finset ℕ)) : p.Prime ∧ p ≠ 2 ∧ p ≠ 23 := by
  simp only [mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num

/-- Cancellation of all simple primes outside the frozen set. -/
theorem frozen_balance {a e : ℕ} {P : Finset ℕ} (T : ℕ →* ℕ)
    (fix : ∀ p ∈ insert 2 (insert 23 ({3,5,7,13,103,367,733,823,4231,8191,8461} : Finset ℕ)), p.Prime → T p=p)
    (next : ∀ p, p.Prime → p ∉ insert 2 (insert 23 ({3,5,7,13,103,367,733,823,4231,8191,8461} : Finset ℕ)) → T p=T (p+1)) (ge : ∀ x, x≤T x)
    (primes : ∀ p ∈ P, p.Prime ∧ p≠2 ∧ p≠23) (incl : ({3,5,7,13,103,367,733,823,4231,8191,8461} : Finset ℕ) ⊆ P)
    (bal : (2^a+1)*(1+23^e)*∏ p∈P,(p+1) = 2^(a+1)*23^e*∏ p∈P,p) :
    T (2^a+1) * T (23^e+1) * 418054936723456 = 2^(a+1)*23^e*209041462511045 := by
  have t2 := fix 2 (by decide) (by decide)
  have t23 := fix 23 (by decide) (by decide)
  have keep (p : ℕ) (hp : p∈({3,5,7,13,103,367,733,823,4231,8191,8461} : Finset ℕ)) : T p=p := fix p (by simp [hp]) (core_simple hp).1
  have tc : (∏ p∈({3,5,7,13,103,367,733,823,4231,8191,8461} : Finset ℕ), T p) = 9127280479167349852733835 := by
    rw [prod_congr rfl keep]; decide
  have ts : (∏ p∈({3,5,7,13,103,367,733,823,4231,8191,8461} : Finset ℕ), T (p+1)) = 18253338918225055347376128 := by
    rw [←map_prod,show (∏ p∈({3,5,7,13,103,367,733,823,4231,8191,8461} : Finset ℕ),(p+1)) = 2^35*23^3*(3*7*13*103*367*4231) by decide]
    simp only [map_mul,map_pow,t2,t23,keep 3 (by decide),keep 7 (by decide),keep 13 (by decide),
      keep 103 (by decide),keep 367 (by decide),keep 4231 (by decide)]
    decide
  have diff : ∀ p ∈ P\({3,5,7,13,103,367,733,823,4231,8191,8461} : Finset ℕ),T (p+1)=T p := by
    intro p hp
    obtain ⟨inP,out⟩ := mem_sdiff.mp hp
    obtain ⟨pp,p2,p23⟩ := primes p inP
    exact (next p pp (by simp [p2,p23,out])).symm
  have split (g : ℕ → ℕ) : (∏ p∈P,g p) = (∏ p∈({3,5,7,13,103,367,733,823,4231,8191,8461} : Finset ℕ),g p)*∏ p∈P\({3,5,7,13,103,367,733,823,4231,8191,8461} : Finset ℕ),g p := by
    rw [←prod_union disjoint_sdiff,union_sdiff_of_subset incl]
  have z := congrArg T bal
  simp only [map_mul,map_pow,map_prod,t2,t23] at z
  rw [split (fun p => T (p+1)),split (fun p => T p),tc,ts,prod_congr rfl diff,Nat.add_comm 1] at z
  have nz := Finset.prod_pos (fun p (hp : p∈P\({3,5,7,13,103,367,733,823,4231,8191,8461} : Finset ℕ)) => ((primes p (mem_sdiff.mp hp).1).1.pos).trans_le (ge p))
  rw [←mul_assoc,←mul_assoc] at z
  have z' := Nat.eq_of_mul_eq_mul_right nz z
  apply Nat.eq_of_mul_eq_mul_right (show 0<43662536463 by decide)
  simpa only [mul_assoc,show 418054936723456*43662536463=18253338918225055347376128 by decide,
    show 209041462511045*43662536463=9127280479167349852733835 by decide] using z'

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one prime_dvd_prime_pow facts five_dvd_two_pow_add_one)

theorem number_balance {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=23) (amod : padicValNat 2 n % 4=2)
    (given : ∀ p ∈ ({7,13,103,367,733,823,4231,8191,8461} : Finset ℕ), p∣n)
    (T : ℕ →* ℕ) (fix : ∀ p ∈ insert 2 (insert 23 ({3,5,7,13,103,367,733,823,4231,8191,8461} : Finset ℕ)), p.Prime → T p=p)
    (next : ∀ p, p.Prime → p ∉ insert 2 (insert 23 ({3,5,7,13,103,367,733,823,4231,8191,8461} : Finset ℕ)) → T p=T (p+1)) (ge : ∀ x,x≤T x) :
    T (2^(padicValNat 2 n)+1)*T (23^(n.factorization 23)+1)*418054936723456 =
      2^(padicValNat 2 n+1)*23^(n.factorization 23)*209041462511045 := by
  have hn := perfect.2.ne'
  have d23 : 23∣n := (show 23∣23^2 by decide).trans ((rep 23).mpr rfl).2.2
  have m23 := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 23),d23,hn⟩
  have simple (p : ℕ) (mem : p∈n.primeFactors) (p2 : p≠2) (p23 : p≠23) : n.factorization p=1 := by
    have pp := Nat.prime_of_mem_primeFactors mem
    have pos := pp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors mem)
    have small : ¬2≤n.factorization p := fun h => p23 ((rep p).mp ⟨pp,p2,(pp.pow_dvd_iff_le_factorization hn).mpr h⟩)
    omega
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({23} : Finset ℕ))
  obtain ⟨hP,bal⟩ := kernel_balance_one perfect m23 (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at bal
  obtain ⟨closed,seed,_⟩ := facts hP (prime_dvd_prime_pow (e:=n.factorization 23) (by decide : Nat.Prime 23)) bal
  have m5 : 5∈P := seed 5 (by decide) (by decide) (by decide) (five_dvd_two_pow_add_one amod)
  have m3 : 3∈P := closed 3 (by decide) (by decide) (by decide) 5 m5 (by decide)
  apply frozen_balance T fix next ge (P:=P) _ _ bal
  · intro p hp
    exact ⟨(hP p hp).1,(hP p hp).2,by simpa using (mem_filter.mp hp).2⟩
  · intro p hp
    by_cases three : p=3
    · exact three ▸ m3
    by_cases five : p=5
    · exact five ▸ m5
    obtain ⟨pp,p2,p23⟩ := core_simple hp
    have listed : p∈({7,13,103,367,733,823,4231,8191,8461} : Finset ℕ) := by
      simpa only [mem_insert,mem_singleton,three,five,false_or] using hp
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨p2,Nat.mem_primeFactors.mpr ⟨pp,given p listed,hn⟩⟩,by simpa using p23⟩

theorem seed_divisor_window {a e m : ℕ} (T : ℕ →* ℕ) (fix5 : T 5=5) (ge : ∀ x,x≤T x)
    (bal : T (2^a+1)*T (23^e+1)*418054936723456 = 2^(a+1)*23^e*209041462511045)
    (div : 5*m ∣ 2^a+1) :
    ∃ i j d : ℕ, i≤a+1 ∧ j≤e ∧ d∣41808292502209 ∧ T m=2^i*23^j*d ∧
      m≤T m ∧ 418054936723456*T m < 418082925022090*m := by
  obtain ⟨k,hk⟩ := div
  have eqn : T m * (T k*T (23^e+1)*418054936723456) = 2^(a+1)*23^e*41808292502209 := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<5)
    calc
      _ = T (2^a+1)*T (23^e+1)*418054936723456 := by rw [hk,map_mul,map_mul,fix5]; ring
      _ = _ := by rw [bal,show 209041462511045=5*41808292502209 by decide]; ring
  have dvd : T m ∣ 2^(a+1)*23^e*41808292502209 := Dvd.intro _ eqn
  obtain ⟨s,d,ds,dd,hs⟩ := exists_dvd_and_dvd_of_dvd_mul dvd
  obtain ⟨v,w,dv,dw,hv⟩ := exists_dvd_and_dvd_of_dvd_mul ds
  obtain ⟨i,hi,vi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp dv
  obtain ⟨j,hj,wj⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 23)).mp dw
  refine ⟨i,j,d,hi,hj,dd,?_,ge m,?_⟩
  · rw [hs,hv,vi,wj]
  · by_contra! bad
    have low := Nat.mul_le_mul bad (Nat.mul_le_mul (ge k) (ge (23^e+1)))
    have bound : 2*41808292502209*(2^a+1)*(23^e+1) ≤ 2^(a+1)*23^e*41808292502209 := calc
      _ = (418082925022090*m)*(k*(23^e+1)) := by rw [hk]; ring
      _ ≤ _ := low
      _ = _ := by rw [←eqn]; ring
    rw [pow_succ] at bound
    nlinarith [Nat.zero_le (23^e),Nat.zero_le (2^a)]

/-- Each odd divisor q of a/2 gives a 5-bearing Aurifeuillean half of size 2^q(1+O(2^(-q/2))). -/
theorem five_half {a q : ℕ} (amod : a%4=2) (odd : Odd q) (qdiv : q∣a/2) (large : 50<q) :
    ∃ m : ℕ, 5*m ∣ 2^a+1 ∧
      16777215*2^q ≤ 16777216*(5*m) ∧ 16777216*(5*m) ≤ 16777217*2^q ∧
      (5*m=2^q+1-2^((q+1)/2) ∨ 5*m=2^q+1+2^((q+1)/2)) := by
  let x := 2^q
  let y := 2^((q+1)/2)
  have ypos : 0<y := by dsimp [y]; positivity
  have small : 16777216*(y+1) ≤ x := calc
    _ ≤ 2^25*y := by norm_num; omega
    _ = 2^(25+(q+1)/2) := by rw [pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have ys : y^2=2*x := by
    obtain ⟨t,ht⟩ := odd
    have he : ((q+1)/2)*2=q+1 := by omega
    dsimp [x,y]; rw [←pow_mul,he,pow_succ']
  have yf : y ≤ x+1 := by omega
  have factor : (x+1-y)*(x+1+y)=x^2+1 := by
    nlinarith [Nat.sub_add_cancel yf,congrArg (fun z => z*(x+1+y)) (Nat.sub_add_cancel yf)]
  obtain ⟨t,ht⟩ := qdiv
  have aqt : a=2*q*t := by rw [mul_assoc,←ht]; omega
  have aodd : Odd (a/2) := Nat.odd_iff.mpr (by omega)
  have todd := (Nat.odd_mul.mp (ht ▸ aodd)).2
  have lifts : x^2+1 ∣ 2^a+1 := by
    have h := todd.nat_add_dvd_pow_add_pow (x^2) 1
    simpa [aqt,x,pow_mul,Nat.mul_comm 2 q] using h
  have div5 : 5∣x^2+1 := by
    have hm : (q*2)%4=2 := by obtain ⟨t,ht⟩ := odd; omega
    simpa only [x,←pow_mul] using OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.five_dvd_two_pow_add_one hm
  rw [←factor] at lifts div5
  rcases (show Nat.Prime 5 by decide).dvd_mul.mp div5 with h | h
  · obtain ⟨m,hm⟩ := h
    exact ⟨m,hm ▸ (dvd_mul_right (x+1-y) (x+1+y)).trans lifts,by dsimp [x] at *; omega,by dsimp [x] at *; omega,Or.inl hm.symm⟩
  · obtain ⟨m,hm⟩ := h
    exact ⟨m,hm ▸ (dvd_mul_left (x+1+y) (x+1-y)).trans lifts,by dsimp [x] at *; omega,by dsimp [x] at *; omega,Or.inr hm.symm⟩

theorem numerical_window {q m i j d z : ℕ} (dd : d∣41808292502209)
    (value : z=2^i*23^j*d) (ge : m≤z) (relative : 418054936723456*z < 418082925022090*m)
    (lo : 16777215*2^q≤16777216*(5*m)) (hi : 16777216*(5*m)≤16777217*2^q) :
    ∃ k ≤ q, 16777215*2^k ≤ 16777216*(5*23^j*d) ∧ 14000*(5*23^j*d) ≤ 14001*2^k := by
  have dpos : 0 < d := Nat.pos_of_dvd_of_pos dd (by decide)
  have wpos : 0 < 23^j*d := by positivity
  have L : 16777215*2^q ≤ 16777216*(5*z) := by omega
  have U : 14000*(5*z) ≤ 14001*2^q := by omega
  have iq : i≤q := by
    by_contra! h
    have hb := Nat.pow_le_pow_right (by decide : 0<2) (show q+1 ≤ i by omega)
    have hz : 2^i≤z := by rw [value,mul_assoc]; exact Nat.le_mul_of_pos_right _ wpos
    rw [pow_succ'] at hb; omega
  refine ⟨q-i,Nat.sub_le ..,?_,?_⟩
  all_goals apply (Nat.mul_le_mul_left_iff (pow_pos (by decide : 0<2) i)).mp
  · calc
      2^i*(16777215*2^(q-i)) = 16777215*2^q := by rw [mul_left_comm,←pow_add,Nat.add_sub_of_le iq]
      _ ≤ _ := L
      _ = _ := by rw [value]; ring
  · calc
      2^i*(14000*(5*23^j*d)) = 14000*(5*z) := by rw [value]; ring
      _ ≤ _ := U
      _ = _ := by rw [mul_left_comm (2^i),←pow_add,Nat.add_sub_of_le iq]

/- Scale by 2^40. Each block encloses consecutive powers of 23 between rounded
   integer endpoints, and checks all sixteen products against consecutive powers of 2. -/
set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem no_small_exponent {j d k : ℕ} (hd : d∈([1,733,823,8191,8461,603259,6004003,6201913,6741193,6963403,
  69304051,4941294469,5104174399,50799869383,57037233973,41808292502209] : List ℕ))
    (lo : 16777215*2^k ≤ 16777216*(5*23^j*d)) (hi : 14000*(5*23^j*d) ≤ 14001*2^k) : 1684≤j := by
  let divisors : List ℕ := [1,733,823,8191,8461,603259,6004003,6201913,6741193,6963403,
    69304051,4941294469,5104174399,50799869383,57037233973,41808292502209]

  let gap (l u : ℕ) : Bool :=
    let b := Nat.shiftLeft 1 l.log2
    (14001*b < 14000*l) && (16777216*u < 16777215*(2*b))

  let shifts (l : ℕ) := if 23*l<32*1099511627776 then 4 else 5

  let check (fuel : ℕ) : ℕ → ℕ → Bool :=
    Nat.rec (fun _ _ => true) (fun _ prev l u =>
      let b := 2^(shifts l)
      divisors.all (fun d => gap (l*d) (u*d)) && prev (l*23/b) ((u*23+b-1)/b)) fuel

  have binary_unit (e : ℕ) : Nat.shiftLeft 1 e = 2^e := by
    change (1 : ℕ) <<< e = _
    rw [Nat.shiftLeft_eq,one_mul]

  have gap_sound {l u v h k : ℕ} (ok : gap l u = true)
      (ll : l*2^h ≤ 2^40*v) (uu : 2^40*v ≤ u*2^h)
      (lo : 16777215*2^k ≤ 16777216*v) (hi : 14000*v ≤ 14001*2^k) : False := by
    simp only [gap,Bool.and_eq_true,decide_eq_true_eq,binary_unit] at ok
    rcases ok with ⟨small,big⟩
    by_cases he : 40+k ≤ h+l.log2
    · have a := Nat.pow_le_pow_right (by decide : 0<2) he
      rw [pow_add,pow_add] at a
      have b := Nat.mul_lt_mul_of_pos_right small (pow_pos (by decide : 0<2) h)
      have c := Nat.mul_le_mul_right (2^40) hi
      nlinarith
    · have a := Nat.pow_le_pow_right (by decide : 0<2) (show h+l.log2+1 ≤ 40+k by omega)
      rw [pow_succ',pow_add,pow_add] at a
      have b := Nat.mul_lt_mul_of_pos_right big (pow_pos (by decide : 0<2) h)
      have c := Nat.mul_le_mul_right (2^40) lo
      nlinarith

  have scaled_next {l u v h : ℕ} (ll : l*2^h≤2^40*v) (uu : 2^40*v≤u*2^h) :
      (l*23/2^(shifts l))*2^(h+shifts l) ≤ 2^40*(v*23) ∧
      2^40*(v*23) ≤ ((u*23+2^(shifts l)-1)/2^(shifts l))*2^(h+shifts l) := by
    have low := Nat.div_mul_le_self (l*23) (2^(shifts l))
    have up : u*23 ≤ ((u*23+2^(shifts l)-1)/2^(shifts l))*2^(shifts l) := by
      dsimp only [shifts]; split <;> norm_num <;> omega
    rw [pow_add]
    constructor
    · calc
        _ = ((l*23/2^(shifts l))*2^(shifts l))*2^h := by ring
        _ ≤ (l*23)*2^h := Nat.mul_le_mul_right _ low
        _ ≤ _ := by nlinarith
    · calc
        _ ≤ (u*23)*2^h := by nlinarith
        _ ≤ (((u*23+2^(shifts l)-1)/2^(shifts l))*2^(shifts l))*2^h := Nat.mul_le_mul_right _ up
        _ = _ := by ring

  have check_sound {fuel l u v h j d k : ℕ} (ok : check fuel l u = true)
      (ll : l*2^h≤2^40*v) (uu : 2^40*v≤u*2^h) (hj : j<fuel) (hd : d∈divisors)
      (lo : 16777215*2^k ≤ 16777216*(v*23^j*d)) (hi : 14000*(v*23^j*d) ≤ 14001*2^k) : False := by
    induction fuel generalizing l u v h j with
    | zero => omega
    | succ t ih =>
      change (divisors.all (fun d => gap (l*d) (u*d)) && check t (l*23/2^(shifts l)) ((u*23+2^(shifts l)-1)/2^(shifts l))) = true at ok
      simp only [Bool.and_eq_true,List.all_eq_true] at ok
      cases j with
      | zero =>
        simp only [pow_zero,mul_one] at lo hi
        apply gap_sound (h:=h) (ok.1 d hd) _ _ lo hi
        · simpa only [mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul_right d ll
        · simpa only [mul_assoc,mul_comm,mul_left_comm] using Nat.mul_le_mul_right d uu
      | succ j =>
        obtain ⟨ll',uu'⟩ := scaled_next ll uu
        apply ih ok.2 ll' uu' (show j<t by omega)
        · simpa only [pow_succ',mul_assoc] using lo
        · simpa only [pow_succ',mul_assoc] using hi

  let certificate (b : Fin 34) : Prop := ∃ l u h : ℕ,
      l * Nat.shiftLeft 1 h ≤ 2^40 * (5*(23^50)^b.val) ∧
      2^40 * (5*(23^50)^b.val) ≤ u * Nat.shiftLeft 1 h ∧
      check (min 50 (1684-50*b.val)) l u = true

  have all_blocks (b : Fin 34) : certificate b := by
    fin_cases b
    · exact ⟨1374389534720, 1374389534720, 2, by decide, by decide, by decide⟩
    · exact ⟨1554972168955, 1554972168956, 228, by decide, by decide, by decide⟩
    · exact ⟨1759281764844, 1759281764845, 454, by decide, by decide, by decide⟩
    · exact ⟨1990435835385, 1990435835386, 680, by decide, by decide, by decide⟩
    · exact ⟨1125980753610, 1125980753611, 907, by decide, by decide, by decide⟩
    · exact ⟨1273924670126, 1273924670127, 1133, by decide, by decide, by decide⟩
    · exact ⟨1441307109338, 1441307109339, 1359, by decide, by decide, by decide⟩
    · exact ⟨1630682121278, 1630682121279, 1585, by decide, by decide, by decide⟩
    · exact ⟨1844939335570, 1844939335571, 1811, by decide, by decide, by decide⟩
    · exact ⟨2087348053627, 2087348053628, 2037, by decide, by decide, by decide⟩
    · exact ⟨1180803567081, 1180803567082, 2264, by decide, by decide, by decide⟩
    · exact ⟨1335950716613, 1335950716614, 2490, by decide, by decide, by decide⟩
    · exact ⟨1511482829977, 1511482829978, 2716, by decide, by decide, by decide⟩
    · exact ⟨1710078311203, 1710078311204, 2942, by decide, by decide, by decide⟩
    · exact ⟨1934767482930, 1934767482931, 3168, by decide, by decide, by decide⟩
    · exact ⟨2188978825403, 2188978825404, 3394, by decide, by decide, by decide⟩
    · exact ⟨1238295645429, 1238295645430, 3621, by decide, by decide, by decide⟩
    · exact ⟨1400996745783, 1400996745784, 3847, by decide, by decide, by decide⟩
    · exact ⟨1585075332325, 1585075332326, 4073, by decide, by decide, by decide⟩
    · exact ⟨1793340217747, 1793340217748, 4299, by decide, by decide, by decide⟩
    · exact ⟨2028969267896, 2028969267897, 4525, by decide, by decide, by decide⟩
    · exact ⟨1147778946049, 1147778946050, 4752, by decide, by decide, by decide⟩
    · exact ⟨1298586952340, 1298586952341, 4978, by decide, by decide, by decide⟩
    · exact ⟨1469209797402, 1469209797403, 5204, by decide, by decide, by decide⟩
    · exact ⟨1662250975873, 1662250975874, 5430, by decide, by decide, by decide⟩
    · exact ⟨1880656058567, 1880656058568, 5656, by decide, by decide, by decide⟩
    · exact ⟨2127757638263, 2127757638264, 5882, by decide, by decide, by decide⟩
    · exact ⟨1203663090484, 1203663090485, 6109, by decide, by decide, by decide⟩
    · exact ⟨1361813779296, 1361813779297, 6335, by decide, by decide, by decide⟩
    · exact ⟨1540744070448, 1540744070449, 6561, by decide, by decide, by decide⟩
    · exact ⟨1743184219981, 1743184219982, 6787, by decide, by decide, by decide⟩
    · exact ⟨1972223215440, 1972223215441, 7013, by decide, by decide, by decide⟩
    · exact ⟨1115677955014, 1115677955015, 7240, by decide, by decide, by decide⟩
    · exact ⟨1262268174879, 1262268174880, 7466, by decide, by decide, by decide⟩
  by_contra! small
  let b : Fin 34 := ⟨j/50,by omega⟩
  obtain ⟨l,u,h,low,up,checked⟩ := all_blocks b
  simp only [binary_unit] at low up
  have eqj : 50*b.val+j%50=j := by dsimp [b]; omega
  have hj : j%50 < min 50 (1684-50*b.val) := by dsimp [b]; omega
  have val : (5*(23^50)^b.val)*23^(j%50)=5*23^j := by rw [←pow_mul,mul_assoc,←pow_add,eqj]
  exact check_sound checked low up hj hd (by simpa only [val] using lo) (by simpa only [val] using hi)

private theorem divisor_in_list {d : ℕ} (hd : d∣41808292502209) : d ∈ ([1,733,823,8191,8461,603259,6004003,6201913,6741193,6963403,
  69304051,4941294469,5104174399,50799869383,57037233973,41808292502209] : List ℕ) := by
  change d ∣ 41808292502209 at hd
  rw [show 41808292502209=733*823*8191*8461 by decide] at hd
  obtain ⟨x,w,hx,hw,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
  obtain ⟨y,z,hy,hz,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hx
  obtain ⟨a,b,ha,hb,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hy
  have aa := (Nat.dvd_prime (by norm_num : Nat.Prime 733)).mp ha
  have bb := (Nat.dvd_prime (by norm_num : Nat.Prime 823)).mp hb
  have zz := (Nat.dvd_prime (by norm_num : Nat.Prime 8191)).mp hz
  have ww := (Nat.dvd_prime (by norm_num : Nat.Prime 8461)).mp hw
  rcases aa with rfl|rfl <;> rcases bb with rfl|rfl <;> rcases zz with rfl|rfl <;> rcases ww with rfl|rfl <;> decide

private theorem separate_powers {b t k j d : ℕ}
    (impossible : 14001*2^b < 14000*(5*23^t)) (kb : k≤b) (tj : t≤j) (pos : 0<d)
    (up : 14000*(5*23^j*d) ≤ 14001*2^k) : False := by
  have p2 := Nat.pow_le_pow_right (by decide : 0<2) kb
  have p23 := Nat.pow_le_pow_right (by decide : 0<23) tj
  have le := (Nat.mul_le_mul_left 5 p23).trans (Nat.le_mul_of_pos_right (5*23^j) pos)
  exact (not_lt_of_ge ((Nat.mul_le_mul_left 14000 le).trans (up.trans (Nat.mul_le_mul_left 14001 p2)))) impossible

set_option maxRecDepth 10000 in
/-- The interval exclusion rules out every odd divisor from 51 through 7620 and forces
at least 1696 copies of the repeated prime. It applies to composite odd divisors as well. -/
theorem odd_divisor_gap
    {n q : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=23) (div32 : n.factorization 23 % 32=0)
    (amod : padicValNat 2 n % 4=2)
    (given : ∀ p ∈ ({7,13,103,367,733,823,4231,8191,8461} : Finset ℕ), p∣n)
    (qd : q ∣ padicValNat 2 n / 2) (odd : Odd q) (big : 50<q) :
    7620 < q ∧ 1696≤n.factorization 23 := by
  obtain ⟨T,fix,next,ge⟩ := terminal_map (insert 2 (insert 23 ({3,5,7,13,103,367,733,823,4231,8191,8461} : Finset ℕ))) (by simp)
  have bal := number_balance perfect rep amod given T fix next ge
  obtain ⟨m,hm,lo,hi,_⟩ := five_half amod odd qd big
  obtain ⟨i,j,d,_,ej,dd,val,gm,small⟩ := seed_divisor_window T (fix 5 (by decide) (by decide)) ge bal hm
  obtain ⟨k,kq,low,up⟩ := numerical_window dd val gm small lo hi
  have bound := no_small_exponent (divisor_in_list dd) low up
  refine ⟨?_,by omega⟩
  by_contra! short
  have impossible : 14001*2^7620 < 14000*(5*23^1684) := by
    rw [show 7620=200*38+20 by decide,pow_add,pow_mul,show 1684=100*16+84 by decide,pow_add,pow_mul]
    decide
  exact separate_powers (b:=7620) (t:=1684) impossible (kq.trans short) bound (Nat.pos_of_dvd_of_pos dd (by decide)) up

theorem least_index {a : ℕ} (big : 281 < (if 3∣a/2 then a/2/3 else a/2).minFac) :
    Odd (if 3∣a/2 then a/2/3 else a/2).minFac ∧ (if 3∣a/2 then a/2/3 else a/2).minFac∣a/2 := by
  let x := if 3∣a/2 then a/2/3 else a/2
  change 281 < x.minFac at big
  have nonone : x≠1 := by intro h; rw [h,Nat.minFac_one] at big; omega
  have prime := Nat.minFac_prime nonone
  refine ⟨prime.odd_of_ne_two (by omega), (Nat.minFac_dvd x).trans ?_⟩
  dsimp [x]; split
  · rename_i d; exact ⟨3,(Nat.div_mul_cancel d).symm⟩
  · rfl

/-- Bound the power of 2 dividing the terminal product of the selected half. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n a q : ℕ, a = padicValNat 2 n →
    q = (if 3 ∣ a/2 then a/2/3 else a/2).minFac →
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 23) → n.factorization 23 % 32 = 0 →
    a % 20 ≠ 10 → a % 28 ≠ 14 → a % 4 = 2 →
    (∀ p ∈ ({7,13,103,367,733,823,4231,8191,8461} : Finset ℕ), p ∣ n) →
    1696 ≤ n.factorization 23 → 7620 < q → (q % 8 = 1 ∨ q % 8 = 3) →
    ∀ T : ℕ →* ℕ, (∀ p ∈ (insert 2 (insert 23 ({3,5,7,13,103,367,733,823,4231,8191,8461} : Finset ℕ))), Nat.Prime p → T p = p) →
    (∀ p, Nat.Prime p → p ∉ (insert 2 (insert 23 ({3,5,7,13,103,367,733,823,4231,8191,8461} : Finset ℕ))) → T p = T (p+1)) → (∀ x, x ≤ T x) →
    ∀ m : ℕ, (5*m = 2^q+1-2^((q+1)/2) ∨ 5*m = 2^q+1+2^((q+1)/2)) →
    5*m ∣ 2^a+1 → T m < 2^q → ∀ k : ℕ, 2^k ∣ T m → k ≤ B

/-- Bound the power of 23 dividing the same product. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n a q : ℕ, a = padicValNat 2 n →
    q = (if 3 ∣ a/2 then a/2/3 else a/2).minFac →
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 23) → n.factorization 23 % 32 = 0 →
    a % 20 ≠ 10 → a % 28 ≠ 14 → a % 4 = 2 →
    (∀ p ∈ ({7,13,103,367,733,823,4231,8191,8461} : Finset ℕ), p ∣ n) →
    1696 ≤ n.factorization 23 → 7620 < q → (q % 8 = 1 ∨ q % 8 = 3) →
    ∀ T : ℕ →* ℕ, (∀ p ∈ (insert 2 (insert 23 ({3,5,7,13,103,367,733,823,4231,8191,8461} : Finset ℕ))), Nat.Prime p → T p = p) →
    (∀ p, Nat.Prime p → p ∉ (insert 2 (insert 23 ({3,5,7,13,103,367,733,823,4231,8191,8461} : Finset ℕ))) → T p = T (p+1)) → (∀ x, x ≤ T x) →
    ∀ m : ℕ, (5*m = 2^q+1-2^((q+1)/2) ∨ 5*m = 2^q+1+2^((q+1)/2)) →
    5*m ∣ 2^a+1 → T m < 2^q → ∀ k : ℕ, 23^k ∣ T m → k ≤ B

theorem growth_bound {p k z q B : ℕ} (pp : 2≤p) (pos : 0<z) (cap : z<2^q)
    (qb : q≤B) (dv : p^k∣z) : k≤B := by
  have hk := (Nat.pow_le_pow_left pp k).trans ((Nat.le_of_dvd pos dv).trans cap.le)
  exact ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hk).trans qb

private theorem compare_half {m z x : ℕ} (lo : 16777215*x ≤ 16777216*(5*m))
    (hi : 16777216*(5*m) ≤ 16777217*x) (ge : m≤z)
    (ratio : 418054936723456*z < 418082925022090*m) : z<x ∧ x≤8*z := by
  constructor <;> omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R3_H2_R1.H1 := by
  rintro ⟨I,hI⟩ ⟨J,hJ⟩
  refine ⟨I+5*J+49,?_⟩
  intro n perfect rep div32 a20 a28 a4 given big mods
  let a := padicValNat 2 n
  let q := (if 3 ∣ a/2 then a/2/3 else a/2).minFac
  change 281<q at big
  change q % 8=1 ∨ q % 8=3 at mods
  change q≤_
  obtain ⟨qo,qd⟩ := least_index (a:=a) big
  have large : 50<q := by omega
  obtain ⟨qbound,ebound⟩ := odd_divisor_gap perfect rep div32 a4 given qd qo large
  obtain ⟨T,fix,next,ge⟩ := terminal_map (insert 2 (insert 23 ({3,5,7,13,103,367,733,823,4231,8191,8461} : Finset ℕ))) (by simp)
  have bal := number_balance perfect rep a4 given T fix next ge
  obtain ⟨m,md,lo,hi,half⟩ := five_half (a:=a) a4 qo qd large
  obtain ⟨i,j,d,_,_,dd,value,gm,ratio⟩ := seed_divisor_window T (fix 5 (by decide) (by decide)) ge bal md
  obtain ⟨cap,cover⟩ := compare_half (x:=2^q) lo hi gm ratio
  have di : 2^i ∣ T m := by rw [value,mul_assoc]; exact dvd_mul_right _ _
  have dj : 23^j ∣ T m := by rw [value]; exact (dvd_mul_left _ _).trans (dvd_mul_right _ _)
  have bi := hI n a q rfl rfl perfect rep div32 a20 a28 a4 given ebound qbound mods T fix next ge m half md cap i di
  have bj := hJ n a q rfl rfl perfect rep div32 a20 a28 a4 given ebound qbound mods T fix next ge m half md cap j dj
  have du : d ≤ 2^46 := (Nat.le_of_dvd (by decide : 0<41808292502209) dd).trans (by decide)
  have p23 : 23^j ≤ (2^5)^J :=
    (Nat.pow_le_pow_left (by decide : 23≤2^5) j).trans (Nat.pow_le_pow_right (by decide) bj)
  have all := Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) bi) p23) du
  have qpow : 2^q ≤ 2^(I+5*J+49) := calc
    _ ≤ 8*T m := cover
    _ = 8*(2^i*23^j*d) := by rw [value]
    _ ≤ 8*(2^I*(2^5)^J*2^46) := Nat.mul_le_mul_left 8 all
    _ = _ := by simp only [pow_add,pow_mul]; ring
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp qpow

/-- Each proposed bound is also necessary for the parent statement. -/
theorem bounds_necessary (parent : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R3_H2_R1.H1) : H1 ∧ H2 := by
  obtain ⟨B,hB⟩ := parent
  constructor <;> refine ⟨B,?_⟩ <;>
    intro n a q ha hq perfect rep div32 a20 a28 a4 given ebound qbound mods T fix next ge m half md cap k dv
  all_goals
    subst a
    subst q
    have qb := hB n perfect rep div32 a20 a28 a4 given (by omega) mods
    have positive : 0 < 5*m := Nat.pos_of_dvd_of_pos md (by positivity)
    have mp : 0 < m := by omega
    apply growth_bound _ (mp.trans_le (ge m)) cap qb dv
    decide

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R3_H2_R1_H1_R1
