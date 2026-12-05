import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1

/-! Squarefree component obstruction in the odd two-exponent, 3^5 branch
of the unitary-divisor equation. -/
namespace OMA.Erdos1052OddSeedObstructions
open Nat Finset

private theorem cancel_prefix {r v a z : ℕ} (hr : r.Prime) (large : 5≤r)
    (dvd : r^v ∣ 2^(a+1)*243*z) : r^v∣z := by
  have cp : (r^v).Coprime (2^(a+1)*243) := by
    have c2 := (((coprime_primes hr prime_two).mpr (by omega)).pow_left v).pow_right (a+1)
    have c3 := (((coprime_primes hr prime_three).mpr (by omega)).pow_left v).pow_right 5
    exact c2.mul_right c3
  exact cp.dvd_of_dvd_mul_left dvd

private theorem product_squarefree {a : ℕ} {P : Finset ℕ} (ok : ((∀ p∈P, p.Prime ∧ 5≤p) ∧
      (2^a+1)*244*(∏ p ∈ P, (p+1)) = 2^(a+1)*243*(∏ p ∈ P, p))) :
    Squarefree (∏ p ∈ P, p) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq ne
    change IsRelPrime p q
    intro d dp dq
    have cop := (coprime_primes (ok.1 p hp).1 (ok.1 q hq).1).mpr ne
    change Nat.gcd p q=1 at cop
    have hd := Nat.dvd_gcd dp dq
    rw [cop] at hd
    exact Nat.isUnit_iff.mpr (Nat.dvd_one.mp hd)
  · intro p hp
    exact (ok.1 p hp).1.squarefree

private theorem no_square {a r : ℕ} {P : Finset ℕ} (ok : ((∀ p∈P, p.Prime ∧ 5≤p) ∧
      (2^a+1)*244*(∏ p ∈ P, (p+1)) = 2^(a+1)*243*(∏ p ∈ P, p))) (hr : r.Prime) (large : 5≤r)
    (dvd : r^2∣(2^a+1)*244*(∏ p ∈ P, (p+1))) : False := by
  rw [ok.2] at dvd
  have base := cancel_prefix hr large dvd
  have one : IsUnit r := product_squarefree ok r (by simpa [pow_two] using base)
  exact hr.ne_one (Nat.isUnit_iff.mp one)

private theorem in_support {a r : ℕ} {P : Finset ℕ} (ok : ((∀ p∈P, p.Prime ∧ 5≤p) ∧
      (2^a+1)*244*(∏ p ∈ P, (p+1)) = 2^(a+1)*243*(∏ p ∈ P, p))) (hr : r.Prime) (large : 5≤r)
    (dvd : r∣(2^a+1)*244*(∏ p ∈ P, (p+1))) : r∈P := by
  rw [ok.2] at dvd
  have base : r∣∏ p ∈ P,p := by
    simpa only [pow_one] using cancel_prefix (v:=1) hr large (by simpa [pow_one] using dvd)
  obtain ⟨p,hp,rp⟩ := ((Nat.prime_iff.mp hr).dvd_finsetProd_iff id).mp base
  rwa [(prime_dvd_prime_iff_eq hr (ok.1 p hp).1).mp rp]

theorem seed_of_dvd {a d r : ℕ} {P : Finset ℕ} (ok : ((∀ p∈P, p.Prime ∧ 5≤p) ∧
      (2^a+1)*244*(∏ p ∈ P, (p+1)) = 2^(a+1)*243*(∏ p ∈ P, p))) (od : Odd a) (da : d∣a)
    (hr : r.Prime) (large : 5≤r) (initial : r∣2^d+1) : r∈P := by
  obtain ⟨k,hk⟩ := da
  have odd_k : Odd k := (Nat.odd_mul.mp (hk ▸ od)).2
  have lift : 2^d+1∣2^a+1 := by
    rw [hk,pow_mul]
    simpa only [one_pow] using odd_k.nat_add_dvd_pow_add_pow (2^d) 1
  exact in_support ok hr large (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (initial.trans lift) _) _)

theorem child {a p r : ℕ} {P : Finset ℕ} (ok : ((∀ p∈P, p.Prime ∧ 5≤p) ∧
      (2^a+1)*244*(∏ p ∈ P, (p+1)) = 2^(a+1)*243*(∏ p ∈ P, p))) (hp : p∈P)
    (hr : r.Prime) (large : 5≤r) (dvd : r∣p+1) : r∈P :=
  in_support ok hr large (dvd_mul_of_dvd_right (dvd.trans (dvd_prod_of_mem (·+1) hp)) _)

private theorem two_factors {p q u v : ℕ} {P : Finset ℕ} (hp : p∈P) (hq : q∈P)
    (ne : p≠q) (left : u∣p+1) (right : v∣q+1) : u*v∣∏ t∈P,(t+1) := by
  have qmem : q∈P.erase p := mem_erase.mpr ⟨ne.symm,hq⟩
  have pr := dvd_prod_of_mem (·+1) qmem
  rw [←prod_erase_mul _ (·+1) hp,Nat.mul_comm u v]
  exact Nat.mul_dvd_mul (right.trans pr) left

theorem duplicate {a p q r : ℕ} {P : Finset ℕ} (ok : ((∀ p∈P, p.Prime ∧ 5≤p) ∧
      (2^a+1)*244*(∏ p ∈ P, (p+1)) = 2^(a+1)*243*(∏ p ∈ P, p))) (hp : p∈P) (hq : q∈P)
    (ne : p≠q) (hr : r.Prime) (large : 5≤r) (left : r∣p+1) (right : r∣q+1) : False :=
  no_square ok hr large (dvd_mul_of_dvd_right (by simpa [pow_two] using two_factors hp hq ne left right) _)

theorem six_threes_impossible {a : ℕ} {P : Finset ℕ} (ok : ((∀ p∈P, p.Prime ∧ 5≤p) ∧
      (2^a+1)*244*(∏ p ∈ P, (p+1)) = 2^(a+1)*243*(∏ p ∈ P, p)))
    (total : 3^6∣(2^a+1)*244*(∏ p∈P,(p+1))) : False := by
  rw [ok.2] at total
  have simpProd : 2^(a+1)*243*(∏ p∈P,p)=3^5*(2^(a+1)*(∏ p∈P,p)) := by
    rw [show 243=3^5 by decide]
    ac_rfl
  rw [simpProd,show (3:ℕ)^6=3^5*3 by decide] at total
  have h := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3^5) total
  rcases (prime_three.dvd_mul).mp h with h2|hprod
  · exact (by decide : ¬3∣2) (prime_three.dvd_of_dvd_pow h2)
  · obtain ⟨p,hp,d⟩ := ((Nat.prime_iff.mp prime_three).dvd_finsetProd_iff id).mp hprod
    obtain ⟨pr,ge⟩ := ok.1 p hp
    have e := (prime_dvd_prime_iff_eq prime_three pr).mp d
    omega

theorem term_square {a p r : ℕ} {P : Finset ℕ} (ok : ((∀ p∈P, p.Prime ∧ 5≤p) ∧
      (2^a+1)*244*(∏ p ∈ P, (p+1)) = 2^(a+1)*243*(∏ p ∈ P, p))) (hp : p∈P)
    (hr : r.Prime) (large : 5≤r) (dvd : r^2∣p+1) : False :=
  no_square ok hr large (dvd_mul_of_dvd_right (dvd.trans (dvd_prod_of_mem (·+1) hp)) _)

theorem core {a : ℕ} {P : Finset ℕ} (ok : ((∀ p∈P, p.Prime ∧ 5≤p) ∧
      (2^a+1)*244*(∏ p ∈ P, (p+1)) = 2^(a+1)*243*(∏ p ∈ P, p))) : 61∈P :=
  in_support ok (by norm_num) (by decide)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide : 61∣244) _) _)

theorem excludes_263 {a : ℕ} {P : Finset ℕ} (ok : ((∀ p∈P, p.Prime ∧ 5≤p) ∧
      (2^a+1)*244*(∏ p ∈ P, (p+1)) = 2^(a+1)*243*(∏ p ∈ P, p))) (od : Odd a) : ¬263∣a := by
  intro div
  have h := seed_of_dvd ok od div (by norm_num : Nat.Prime 1579) (by decide) (by decide +kernel)
  have q := child ok h (by norm_num : Nat.Prime 79) (by decide) (by decide)
  exact duplicate ok h q (by decide) (by decide : Nat.Prime 5) (by decide) (by decide) (by decide)

theorem excludes_283 {a : ℕ} {P : Finset ℕ} (ok : ((∀ p∈P, p.Prime ∧ 5≤p) ∧
      (2^a+1)*244*(∏ p ∈ P, (p+1)) = 2^(a+1)*243*(∏ p ∈ P, p))) (od : Odd a) : ¬283∣a := by
  intro div
  have h := seed_of_dvd ok od div (by norm_num : Nat.Prime 1699) (by decide) (by decide +kernel)
  exact term_square ok h (by decide : Nat.Prime 5) (by decide) (by decide)

theorem excludes_293 {a : ℕ} {P : Finset ℕ} (ok : ((∀ p∈P, p.Prime ∧ 5≤p) ∧
      (2^a+1)*244*(∏ p ∈ P, (p+1)) = 2^(a+1)*243*(∏ p ∈ P, p))) (od : Odd a) : ¬293∣a := by
  intro div
  have h := seed_of_dvd ok od div (by norm_num : Nat.Prime 587) (by decide) (by decide +kernel)
  exact term_square ok h (by decide : Nat.Prime 7) (by decide) (by decide)

theorem excludes_337 {a : ℕ} {P : Finset ℕ} (ok : ((∀ p∈P, p.Prime ∧ 5≤p) ∧
      (2^a+1)*244*(∏ p ∈ P, (p+1)) = 2^(a+1)*243*(∏ p ∈ P, p))) (od : Odd a) : ¬337∣a := by
  intro div
  have h := seed_of_dvd ok od div (by norm_num : Nat.Prime 21569) (by decide) (by decide +kernel)
  have q := child ok h (by norm_num : Nat.Prime 719) (by decide) (by decide)
  exact duplicate ok h q (by decide) (by decide : Nat.Prime 5) (by decide) (by decide) (by decide)

theorem excludes_367 {a : ℕ} {P : Finset ℕ} (ok : ((∀ p∈P, p.Prime ∧ 5≤p) ∧
      (2^a+1)*244*(∏ p ∈ P, (p+1)) = 2^(a+1)*243*(∏ p ∈ P, p))) (od : Odd a) : ¬367∣a := by
  intro div
  have h := seed_of_dvd ok od div (by norm_num : Nat.Prime 19819) (by decide) (by decide +kernel)
  have q := seed_of_dvd ok od div (by norm_num : Nat.Prime 2203) (by decide) (by decide +kernel)
  have t := child ok q (by norm_num : Nat.Prime 19) (by decide) (by decide)
  exact duplicate ok h t (by decide) (by decide : Nat.Prime 5) (by decide) (by decide) (by decide)

theorem excludes_397 {a : ℕ} {P : Finset ℕ} (ok : ((∀ p∈P, p.Prime ∧ 5≤p) ∧
      (2^a+1)*244*(∏ p ∈ P, (p+1)) = 2^(a+1)*243*(∏ p ∈ P, p))) (od : Odd a) : ¬397∣a := by
  intro div
  have h := seed_of_dvd ok od div (by norm_num : Nat.Prime 13499) (by decide) (by decide +kernel)
  exact term_square ok h (by decide : Nat.Prime 5) (by decide) (by decide)

theorem excludes_443 {a : ℕ} {P : Finset ℕ} (ok : ((∀ p∈P, p.Prime ∧ 5≤p) ∧
      (2^a+1)*244*(∏ p ∈ P, (p+1)) = 2^(a+1)*243*(∏ p ∈ P, p))) (od : Odd a) : ¬443∣a := by
  intro div
  have h := seed_of_dvd ok od div (by norm_num : Nat.Prime 48731) (by decide) (by decide +kernel)
  exact duplicate ok (core ok) h (by decide) (by decide : Nat.Prime 31) (by decide) (by decide) (by decide)

theorem excludes_449 {a : ℕ} {P : Finset ℕ} (ok : ((∀ p∈P, p.Prime ∧ 5≤p) ∧
      (2^a+1)*244*(∏ p ∈ P, (p+1)) = 2^(a+1)*243*(∏ p ∈ P, p))) (od : Odd a) : ¬449∣a := by
  intro div
  have h := seed_of_dvd ok od div (by norm_num : Nat.Prime 194867) (by decide) (by decide +kernel)
  have q := seed_of_dvd ok od div (by norm_num : Nat.Prime 4332851) (by decide) (by decide +kernel)
  have z := two_factors h q (by decide) (by decide : 3^2∣194867+1) (by decide : 3^4∣4332851+1)
  have dv : (3:ℕ)^6∣∏ p∈P,(p+1) := by simpa only [←pow_add] using z
  exact six_threes_impossible ok (dvd_mul_of_dvd_right dv _)

end OMA.Erdos1052OddSeedObstructions

/-! Every prime-power layer of a two-exponent factor congruent to 2 mod 3
forces a different simple component that contributes a factor of three. -/
namespace OMA.Erdos1052ThreeAdicLayers
open Nat Finset
open OMA.Erdos1052OddSeedObstructions

private theorem factor_two_mod_three {N : ℕ} (re : N%3=2) :
    ∃ p : ℕ, p.Prime ∧ p∣N ∧ p%3=2 := by
  by_contra! no
  have n0 : N≠0 := by omega
  have eq := congrArg (fun v : ℕ => (v:ZMod 3)) (prod_primeFactors_pow_factorization n0)
  push_cast at eq
  have each (p : ℕ) (hp : p∈N.primeFactors) : (p:ZMod 3)^N.factorization p=1 := by
    obtain ⟨pp,dvd,_⟩ := mem_primeFactors.mp hp
    have poss := no p pp dvd
    have skip : p%3≠0 := by
      intro zero
      have d := (dvd_of_mod_eq_zero zero).trans dvd
      have congr := Nat.mod_eq_zero_of_dvd d
      omega
    have rem : p%3=1 := by omega
    have pc : (p:ZMod 3)=1 := by
      rw [←ZMod.natCast_mod p 3,rem,Nat.cast_one]
    rw [pc,one_pow]
  rw [Finset.prod_congr rfl each] at eq
  have val := congrArg ZMod.val eq
  have impossible : (2:ℕ)=1 := by
    simpa only [Finset.prod_const_one,ZMod.val_natCast,re,ZMod.val_one] using val
  omega

private theorem primitive {r j : ℕ} (rp : r.Prime) (odd : Odd r) (large : 5≤r)
    (r3 : r%3=2) (pos : 0<j) :
    ∃ q : ℕ, q.Prime ∧ 5≤q ∧ q%3=2 ∧ q∣2^(r^j)+1 ∧ orderOf (-(2:ZMod q))=r^j := by
  let k := r^(j-1)
  let x := 2^k
  have ke : r^j=k*r := by rw [←Nat.sub_add_cancel (by omega : 1≤j),pow_succ]
  have ko : Odd k := odd.pow
  have ordLift : x+1∣x^r+1 := by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow x 1
  obtain ⟨Q,fac⟩ := ordLift
  have geom : (Q:ℤ)=∑ i∈range r, (-(x:ℤ))^i := by
    apply mul_right_cancel₀ (show 1+(x:ℤ)≠0 by positivity)
    have sum := geom_sum_mul_neg (-(x:ℤ)) r
    rw [odd.neg_pow,sub_neg_eq_add,sub_neg_eq_add] at sum
    have eq : (x:ℤ)^r+1=(x+1)*Q := by exact_mod_cast fac
    rw [sum]
    linarith
  have x3 : (x:ZMod 3)=-1 := by
    dsimp [x]
    rw [Nat.cast_pow]
    change (2:ZMod 3)^k=-1
    rw [show (2:ZMod 3)=-1 by decide,ko.neg_pow,one_pow]
  have Q3 : Q%3=2 := by
    have mod3 := congrArg (fun v : ℤ => (v:ZMod 3)) geom
    push_cast at mod3
    rw [x3,neg_neg] at mod3
    simp only [one_pow,Finset.sum_const,Finset.card_range,nsmul_one] at mod3
    have vals := congrArg ZMod.val mod3
    simpa only [ZMod.val_natCast,r3] using vals
  obtain ⟨q,qp,dq,modq⟩ := factor_two_mod_three Q3
  have facall : q∣x^r+1 := fac ▸ dvd_mul_of_dvd_right dq _
  have whole : q∣2^(r^j)+1 := by rw [ke,pow_mul];exact facall
  have qlarge : 5≤q := by
    have q2 : q≠2 := by
      intro same
      subst q
      have even : Even (2^(r^j)+1) := even_iff_two_dvd.mpr whole
      have modpow := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (pow_ne_zero j rp.ne_zero))
      have par : (2^(r^j)+1)%2=1 := by
        rw [Nat.add_mod,modpow]
      exact (by omega : ¬(2^(r^j)+1)%2=0) (Nat.even_iff.mp even)
    have two := qp.two_le
    omega
  have fresh : ¬q∣x+1 := by
    intro h
    have modq' := congrArg (fun v : ℤ => (v:ZMod q)) geom
    push_cast at modq'
    have zero := (ZMod.natCast_eq_zero_iff _ _).mpr dq
    have e := (ZMod.natCast_eq_zero_iff _ _).mpr h
    push_cast at e
    have one : -(x:ZMod q)=1 := by linear_combination -e
    rw [zero,one] at modq'
    simp only [one_pow,Finset.sum_const,Finset.card_range,nsmul_one] at modq'
    have qr := (prime_dvd_prime_iff_eq qp rp).mp ((ZMod.natCast_eq_zero_iff _ _).mp modq'.symm)
    subst q
    let : Fact r.Prime := ⟨rp⟩
    have fixed (s : ℕ) : (2:ZMod r)^(r^s)=2 := by
      induction s with
      | zero => simp
      | succ s ih => rw [pow_succ,pow_mul,ih,ZMod.pow_card]
    have xx : (x:ZMod r)=2 := by simpa only [x,k,Nat.cast_pow,Nat.cast_ofNat] using fixed (j-1)
    rw [xx] at one
    have z3 : (3:ZMod r)=0 := by linear_combination -one
    have d := (ZMod.natCast_eq_zero_iff 3 r).mp z3
    have le := Nat.le_of_dvd (by decide : 0<3) d
    omega
  let : Fact q.Prime := ⟨qp⟩
  have yes : (-(2:ZMod q))^(r^j)=1 := by
    rw [(odd.pow : Odd (r^j)).neg_pow]
    have z := (ZMod.natCast_eq_zero_iff _ _).mpr whole
    push_cast at z
    linear_combination -z
  have nope : (-(2:ZMod q))^k≠1 := by
    intro e
    rw [ko.neg_pow] at e
    apply fresh
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    dsimp [x]
    push_cast
    linear_combination -e
  obtain ⟨t,tj,te⟩ := (Nat.dvd_prime_pow rp).mp (orderOf_dvd_of_pow_eq_one yes)
  have teq : t=j := by
    by_contra ne
    have order : orderOf (-(2:ZMod q))∣k := by
      rw [te]
      exact pow_dvd_pow _ (by omega)
    exact nope (orderOf_dvd_iff_pow_eq_one.mp order)
  exact ⟨q,qp,qlarge,modq,whole,by simpa [teq] using te⟩

private theorem threes_budget {a : ℕ} {P : Finset ℕ} (ok : ((∀ p∈P, p.Prime ∧ 5≤p) ∧
      (2^a+1)*244*(∏ p ∈ P, (p+1)) = 2^(a+1)*243*(∏ p ∈ P, p))) (odd : Odd a) :
    (P.filter fun q=>q%3=2).card+a.factorization 3≤4 := by
  let Z := P.filter fun q=>q%3=2
  let : Fact (Nat.Prime 3) := ⟨prime_three⟩
  change Z.card+a.factorization 3≤4
  have basic := padicValNat.pow_add_pow (p:=3) (x:=2) (y:=1) (n:=a)
    (by decide : Odd 3) (by decide : 3∣2+1) (by decide : ¬3∣2) odd
  rw [one_pow,padicValNat.self prime_three.one_lt] at basic
  change padicValNat 3 (2^a+1)=1+padicValNat 3 a at basic
  rw [←Nat.factorization_def a prime_three] at basic
  have d : 3^(1+a.factorization 3)∣2^a+1 :=
    (padicValNat_dvd_iff_le (p:=3) (by positivity : 2^a+1≠0)).mpr (by omega)
  have comp : (∏ q∈Z,(3:ℕ))∣∏ q∈Z,(q+1) :=
    Finset.prod_dvd_prod_of_dvd _ _ fun q hq => dvd_of_mod_eq_zero (by
      have r := (mem_filter.mp hq).2
      omega)
  have exposed : 3^Z.card∣∏ q∈P,(q+1) :=
    (by simpa only [Finset.prod_const] using comp :
      3^Z.card∣∏ q∈Z,(q+1)).trans (Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset ..))
  have all := Nat.mul_dvd_mul (dvd_mul_of_dvd_left d 244) exposed
  rw [←pow_add] at all
  by_contra! many
  exact six_threes_impossible ok ((pow_dvd_pow 3 (by omega)).trans all)

theorem layer_budget {a : ℕ} {P : Finset ℕ} (ok : ((∀ p∈P, p.Prime ∧ 5≤p) ∧
      (2^a+1)*244*(∏ p ∈ P, (p+1)) = 2^(a+1)*243*(∏ p ∈ P, p))) (odd : Odd a) :
    (∑ r∈a.primeFactors.filter (fun p=>p%3=2), a.factorization r)+a.factorization 3≤4 := by
  let R := a.primeFactors.filter (fun p=>p%3=2)
  let Z := P.filter (fun p=>p%3=2)
  let D := R.sigma (fun r=>Icc 1 (a.factorization r))
  have a0 : a≠0 := by obtain ⟨s,hs⟩ := odd;omega
  have data {x : Σ (_ : ℕ), ℕ} (mem : x∈D) :
      x.1.Prime ∧ Odd x.1 ∧ 5≤x.1 ∧ x.1%3=2 ∧ 0<x.2 ∧ x.1^x.2∣a := by
    obtain ⟨hr,hj⟩ := mem_sigma.mp mem
    obtain ⟨r,modr⟩ := mem_filter.mp hr
    obtain ⟨pr,div,_⟩ := mem_primeFactors.mp r
    have od : Odd x.1 := odd.of_dvd_nat div
    have large : 5≤x.1 := by have := pr.two_le;have := Nat.odd_iff.mp od;omega
    exact ⟨pr,od,large,modr,(mem_Icc.mp hj).1,(pr.pow_dvd_iff_le_factorization a0).mpr (mem_Icc.mp hj).2⟩
  have supply (x : Σ (_ : ℕ), ℕ) (mem : x∈D) :
      ∃ q∈Z, orderOf (-(2:ZMod q))=x.1^x.2 := by
    obtain ⟨pr,od,lr,rm,jp,div⟩ := data mem
    obtain ⟨q,qp,lq,qm,seed_dvd,ord⟩ := primitive pr od lr rm jp
    exact ⟨q,mem_filter.mpr ⟨seed_of_dvd ok odd div qp lq seed_dvd,qm⟩,ord⟩
  let q (x : Σ (_ : ℕ), ℕ) := if h:x∈D then Classical.choose (supply x h) else 0
  have specs (x : Σ (_ : ℕ), ℕ) (mem : x∈D) :
      q x∈Z ∧ orderOf (-(2:ZMod (q x)))=x.1^x.2 := by
    have same : q x=Classical.choose (supply x mem) := by simp only [q,dif_pos mem]
    rw [same]
    exact Classical.choose_spec (supply x mem)
  have inj : Set.InjOn q D := by
    rintro ⟨r,i⟩ hx ⟨s,j⟩ hy eq
    have rp := (data hx).1
    have sp := (data hy).1
    have ip := (data hx).2.2.2.2.1
    have h := (specs _ hx).2
    rw [eq,(specs _ hy).2] at h
    change s^j=r^i at h
    have rd : r∣s^j := h ▸ dvd_pow_self r ip.ne'
    have rs := (prime_dvd_prime_iff_eq rp sp).mp (rp.dvd_of_dvd_pow rd)
    change r=s at rs
    subst s
    have ex : j=i := (pow_right_injective₀ rp.pos rp.ne_one) h
    subst j
    rfl
  have cards : D.card≤Z.card := Finset.card_le_card_of_injOn q (fun x hx => (specs x hx).1) inj
  have sum_card : D.card=∑ r∈R,a.factorization r := by
    simp only [D,Finset.card_sigma,Nat.card_Icc,Nat.add_sub_cancel]
  rw [sum_card] at cards
  exact (Nat.add_le_add_right cards _).trans (threes_budget ok odd)

end OMA.Erdos1052ThreeAdicLayers

/-! Translate the checked odd-exponent obstructions back to the original
unitary-perfect condition. -/
namespace OMA.Erdos1052OddSeedOriginal
open Nat Finset OMA.Erdos1052OddSeedObstructions
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul sum_udiv_of_isUnitaryPerfect)

private theorem balance {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (single : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (c3 : n.factorization 3=5) (odd_two : Odd (padicValNat 2 n)) :
    ((∀ p∈((n.primeFactors.erase 2).erase 3), p.Prime ∧ 5≤p) ∧
      (2^(padicValNat 2 n)+1)*244*(∏ p ∈ ((n.primeFactors.erase 2).erase 3), (p+1)) = 2^((padicValNat 2 n)+1)*243*(∏ p ∈ ((n.primeFactors.erase 2).erase 3), p)) := by
  let P := (n.primeFactors.erase 2).erase 3
  let a := padicValNat 2 n
  have hn := (sum_udiv_of_isUnitaryPerfect perfect).1.ne'
  have h2val : n.factorization 2=a := Nat.factorization_def n prime_two
  have a1 : 1≤a := by obtain ⟨k,h⟩ := odd_two; change a=2*k+1 at h; omega
  have h2 : 2∈n.primeFactors :=
    mem_primeFactors.mpr ⟨prime_two,(prime_two.dvd_iff_one_le_factorization hn).mpr (by rw [h2val]; exact a1),hn⟩
  have h3 : 3∈n.primeFactors := mem_primeFactors.mpr ⟨prime_three,
    (prime_three.dvd_iff_one_le_factorization hn).mpr (by rw [c3];decide),hn⟩
  have h3' : 3∈n.primeFactors.erase 2 := mem_erase.mpr ⟨by decide,h3⟩
  have props (p : ℕ) (hp : p∈P) : p.Prime ∧ p≠2 ∧ p≠3 ∧ p∣n := by
    have t := mem_erase.mp hp
    have u := mem_erase.mp t.2
    obtain ⟨hp,hd,_⟩ := mem_primeFactors.mp u.2
    exact ⟨hp,u.1,t.1,hd⟩
  have un (p : ℕ) (hp : p∈P) : n.factorization p=1 := by
    obtain ⟨pr,p2,p3,dp⟩ := props p hp
    have positive := pr.factorization_pos_of_dvd hn dp
    by_contra! different
    have pd := (pr.pow_dvd_iff_le_factorization hn).mpr (show 2≤n.factorization p by omega)
    exact p3 ((single p).mp ⟨pr,p2,pd⟩)
  have split (f : ℕ→ℕ) : ∏ p∈n.primeFactors,f p = (∏ p∈P,f p)*f 3*f 2 := by
    dsimp only [P]
    rw [prod_erase_mul _ f h3',prod_erase_mul _ f h2]
  constructor
  · intro p hp
    obtain ⟨pr,p2,p3,_⟩ := props p hp
    refine ⟨pr,?_⟩
    have low := pr.two_le
    by_contra! lt
    have eq : p=4 := by omega
    exact (by decide : ¬Nat.Prime 4) (eq ▸ pr)
  · have plus : (∏ p∈P,(1+p^n.factorization p)) = ∏ p∈P,(p+1) := by
      apply prod_congr rfl
      intro p hp
      rw [un p hp,pow_one,add_comm]
    have simple : (∏ p∈P,p^n.factorization p) = ∏ p∈P,p := by
      apply prod_congr rfl
      intro p hp
      rw [un p hp,pow_one]
    have numer := split (fun p => 1+p^n.factorization p)
    rw [h2val,c3,plus] at numer
    have size : n=2^a*243*(∏ p∈P,p) := calc
      n = ∏ p∈n.primeFactors,p^n.factorization p := prod_primeFactors_pow_factorization hn
      _ = _ := by
        have s := split (fun p => p^n.factorization p)
        rw [c3,h2val,simple] at s
        rw [s]
        ring
    have eq := prod_eq_two_mul perfect
    rw [numer] at eq
    nth_rw 1 [size] at eq
    change (2^a+1)*244*(∏ p ∈ P, (p+1)) = 2^(a+1)*243*(∏ p ∈ P, p)
    rw [pow_succ]
    linear_combination eq

theorem checked_divisors {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (single : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (c3 : n.factorization 3=5) (odd_two : Odd (padicValNat 2 n)) :
    ∀ d∈({263,283,293,337,367,397,443,449}:Finset ℕ), ¬d∣padicValNat 2 n := by
  have ok := balance perfect single c3 odd_two
  intro d hd
  simp only [mem_insert,mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact excludes_263 ok odd_two
  · exact excludes_283 ok odd_two
  · exact excludes_293 ok odd_two
  · exact excludes_337 ok odd_two
  · exact excludes_367 ok odd_two
  · exact excludes_397 ok odd_two
  · exact excludes_443 ok odd_two
  · exact excludes_449 ok odd_two

theorem odd_order_layer_budget {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (single : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (c3 : n.factorization 3=5) (odd_two : Odd (padicValNat 2 n)) :
    let a := padicValNat 2 n
    (∑ r∈a.primeFactors.filter (fun p=>p%3=2), a.factorization r)+a.factorization 3≤4 :=
  OMA.Erdos1052ThreeAdicLayers.layer_budget (balance perfect single c3 odd_two) odd_two

end OMA.Erdos1052OddSeedOriginal

/-! The odd-exponent 3^5 branch splits into three cases by the exponent of
three in the exponent of two. Prime-power seed layers consume the same
three-adic budget as the factor of 2^a+1, so counting layers (rather than
base primes) gives progressively tighter assumptions in each case. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1
open Nat Finset
open OMA.Erdos1052OddSeedOriginal

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) →
    n.factorization 3=5 →
    let a := padicValNat 2 n
    262≤a → 61∣n → 31∣n → Odd a →
    (∀ d, 10≤d → d≤257 → d∉({11,13}:Finset ℕ) → a%(2*d)≠d) →
    (∀ p∈a.primeFactors, p∈({3,5,7,11,13}:Finset ℕ) ∨ 258≤p) →
    a.factorization 3=0 →
    (∑ r∈a.primeFactors.filter (fun p=>p%3=2), a.factorization r)≤4-0 →
    (∀ d∈({263,283,293,337,367,397,443,449}:Finset ℕ), ¬d∣a) →
    (n.primeFactors.filter (fun p=>p%12=1)).card≤A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) →
    n.factorization 3=5 →
    let a := padicValNat 2 n
    262≤a → 61∣n → 31∣n → Odd a →
    (∀ d, 10≤d → d≤257 → d∉({11,13}:Finset ℕ) → a%(2*d)≠d) →
    (∀ p∈a.primeFactors, p∈({3,5,7,11,13}:Finset ℕ) ∨ 258≤p) →
    a.factorization 3=1 →
    (∑ r∈a.primeFactors.filter (fun p=>p%3=2), a.factorization r)≤4-1 →
    (∀ d∈({263,283,293,337,367,397,443,449}:Finset ℕ), ¬d∣a) →
    (n.primeFactors.filter (fun p=>p%12=1)).card≤A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3) →
    n.factorization 3=5 →
    let a := padicValNat 2 n
    262≤a → 61∣n → 31∣n → Odd a →
    (∀ d, 10≤d → d≤257 → d∉({11,13}:Finset ℕ) → a%(2*d)≠d) →
    (∀ p∈a.primeFactors, p∈({3,5,7,11,13}:Finset ℕ) ∨ 258≤p) →
    a.factorization 3=2 →
    (∑ r∈a.primeFactors.filter (fun p=>p%3=2), a.factorization r)≤4-2 →
    (∀ d∈({263,283,293,337,367,397,443,449}:Finset ℕ), ¬d∣a) →
    (n.primeFactors.filter (fun p=>p%12=1)).card≤A

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1.H1 := by
  rintro ⟨C0,h0⟩ ⟨C1,h1⟩ ⟨C2,h2⟩
  refine ⟨max C0 (max C1 C2),?_⟩
  intro n perfect single c3 start n61 n31 odd _ skip large
  let a := padicValNat 2 n
  have layers := odd_order_layer_budget perfect single c3 odd
  have forbidden := checked_divisors perfect single c3 odd
  have a0 : a≠0 := by obtain ⟨j,hj⟩ := odd; change a=2*j+1 at hj;omega
  have no27 : ¬(27:ℕ)∣a := by
    rintro ⟨k,hk⟩
    change Odd a at odd
    have ok : Odd k := (Nat.odd_mul.mp (hk ▸ odd)).2
    obtain ⟨j,hj⟩ := ok
    have bad := skip 27 (by decide) (by decide) (by decide)
    apply bad
    change a%54=27
    rw [hk,hj]
    omega
  have exp_cap : a.factorization 3≤2 := by
    by_contra! high
    exact no27 ((Nat.prime_three.pow_dvd_iff_le_factorization a0).mpr high)
  change (∑ r∈a.primeFactors.filter (fun p=>p%3=2), a.factorization r)+a.factorization 3≤4 at layers
  have fit {t : ℕ} (he : a.factorization 3=t) :
      (∑ r∈a.primeFactors.filter (fun p=>p%3=2), a.factorization r)≤4-t := by omega
  by_cases is0 : a.factorization 3=0
  · exact (h0 n perfect single c3 start n61 n31 odd skip large is0 (fit is0) forbidden).trans
      (le_max_left ..)
  by_cases is1 : a.factorization 3=1
  · exact (h1 n perfect single c3 start n61 n31 odd skip large is1 (fit is1) forbidden).trans
      ((le_max_left ..).trans (le_max_right ..))
  have is2 : a.factorization 3=2 := by omega
  exact (h2 n perfect single c3 start n61 n31 odd skip large is2 (fit is2) forbidden).trans
    ((le_max_right ..).trans (le_max_right ..))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1
