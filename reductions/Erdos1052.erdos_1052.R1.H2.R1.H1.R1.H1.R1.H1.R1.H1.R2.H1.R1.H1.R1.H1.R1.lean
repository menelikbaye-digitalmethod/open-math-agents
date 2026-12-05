import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1

import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! Squarefree component obstruction in the odd two-exponent, 3^5 branch
of the unitary-divisor equation. -/
namespace OMA.E1052H1.Erdos1052OddSeedObstructions
open Nat Finset

private theorem cancel_prefix {r v a z : ℕ} (hr : r.Prime) (large : 5≤r)
    (dvd : r^v ∣ 2^(a+1)*243*z) : r^v∣z := by
  have cp : (r^v).Coprime (2^(a+1)*243) := by
    have c2 := (((coprime_primes hr prime_two).mpr (by omega)).pow_left v).pow_right (a+1)
    have c3 := (((coprime_primes hr prime_three).mpr (by omega)).pow_left v).pow_right 5
    exact c2.mul_right c3
  exact cp.dvd_of_dvd_mul_left dvd

private theorem product_squarefree {a : ℕ} {P : Finset ℕ} (ok : ((∀ p∈P, p.Prime ∧ 5≤p) ∧ (2^a+1)*244*(∏ p∈P,(p+1)) = 2^(a+1)*243*(∏ p∈P,p))) :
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

private theorem no_square {a r : ℕ} {P : Finset ℕ} (ok : ((∀ p∈P, p.Prime ∧ 5≤p) ∧ (2^a+1)*244*(∏ p∈P,(p+1)) = 2^(a+1)*243*(∏ p∈P,p))) (hr : r.Prime) (large : 5≤r)
    (dvd : r^2∣(2^a+1)*244*(∏ p ∈ P, (p+1))) : False := by
  rw [ok.2] at dvd
  have base := cancel_prefix hr large dvd
  have one : IsUnit r := product_squarefree ok r (by simpa [pow_two] using base)
  exact hr.ne_one (Nat.isUnit_iff.mp one)

private theorem in_support {a r : ℕ} {P : Finset ℕ} (ok : ((∀ p∈P, p.Prime ∧ 5≤p) ∧ (2^a+1)*244*(∏ p∈P,(p+1)) = 2^(a+1)*243*(∏ p∈P,p))) (hr : r.Prime) (large : 5≤r)
    (dvd : r∣(2^a+1)*244*(∏ p ∈ P, (p+1))) : r∈P := by
  rw [ok.2] at dvd
  have base : r∣∏ p ∈ P,p := by
    simpa only [pow_one] using cancel_prefix (v:=1) hr large (by simpa [pow_one] using dvd)
  obtain ⟨p,hp,rp⟩ := ((Nat.prime_iff.mp hr).dvd_finsetProd_iff id).mp base
  rwa [(prime_dvd_prime_iff_eq hr (ok.1 p hp).1).mp rp]

theorem seed_lift {a d r : ℕ} (od : Odd a) (da : d∣a) (initial : r∣2^d+1) : r∣2^a+1 := by
  obtain ⟨k,hk⟩ := da
  have odd_k : Odd k := (Nat.odd_mul.mp (hk ▸ od)).2
  have lift : 2^d+1∣2^a+1 := by
    rw [hk,pow_mul]
    simpa only [one_pow] using odd_k.nat_add_dvd_pow_add_pow (2^d) 1
  exact initial.trans lift

theorem seed_of_dvd {a d r : ℕ} {P : Finset ℕ} (ok : ((∀ p∈P, p.Prime ∧ 5≤p) ∧ (2^a+1)*244*(∏ p∈P,(p+1)) = 2^(a+1)*243*(∏ p∈P,p))) (od : Odd a) (da : d∣a)
    (hr : r.Prime) (large : 5≤r) (initial : r∣2^d+1) : r∈P :=
  in_support ok hr large (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (seed_lift od da initial) _) _)

theorem child {a p r : ℕ} {P : Finset ℕ} (ok : ((∀ p∈P, p.Prime ∧ 5≤p) ∧ (2^a+1)*244*(∏ p∈P,(p+1)) = 2^(a+1)*243*(∏ p∈P,p))) (hp : p∈P)
    (hr : r.Prime) (large : 5≤r) (dvd : r∣p+1) : r∈P :=
  in_support ok hr large (dvd_mul_of_dvd_right (dvd.trans (dvd_prod_of_mem (·+1) hp)) _)

private theorem two_factors {p q u v : ℕ} {P : Finset ℕ} (hp : p∈P) (hq : q∈P)
    (ne : p≠q) (left : u∣p+1) (right : v∣q+1) : u*v∣∏ t∈P,(t+1) := by
  have qmem : q∈P.erase p := mem_erase.mpr ⟨ne.symm,hq⟩
  have pr := dvd_prod_of_mem (·+1) qmem
  rw [←prod_erase_mul _ (·+1) hp,Nat.mul_comm u v]
  exact Nat.mul_dvd_mul (right.trans pr) left

theorem duplicate {a p q r : ℕ} {P : Finset ℕ} (ok : ((∀ p∈P, p.Prime ∧ 5≤p) ∧ (2^a+1)*244*(∏ p∈P,(p+1)) = 2^(a+1)*243*(∏ p∈P,p))) (hp : p∈P) (hq : q∈P)
    (ne : p≠q) (hr : r.Prime) (large : 5≤r) (left : r∣p+1) (right : r∣q+1) : False :=
  no_square ok hr large (dvd_mul_of_dvd_right (by simpa [pow_two] using two_factors hp hq ne left right) _)

theorem six_threes_impossible {a : ℕ} {P : Finset ℕ} (ok : ((∀ p∈P, p.Prime ∧ 5≤p) ∧ (2^a+1)*244*(∏ p∈P,(p+1)) = 2^(a+1)*243*(∏ p∈P,p)))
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

theorem term_square {a p r : ℕ} {P : Finset ℕ} (ok : ((∀ p∈P, p.Prime ∧ 5≤p) ∧ (2^a+1)*244*(∏ p∈P,(p+1)) = 2^(a+1)*243*(∏ p∈P,p))) (hp : p∈P)
    (hr : r.Prime) (large : 5≤r) (dvd : r^2∣p+1) : False :=
  no_square ok hr large (dvd_mul_of_dvd_right (dvd.trans (dvd_prod_of_mem (·+1) hp)) _)

theorem core {a : ℕ} {P : Finset ℕ} (ok : ((∀ p∈P, p.Prime ∧ 5≤p) ∧ (2^a+1)*244*(∏ p∈P,(p+1)) = 2^(a+1)*243*(∏ p∈P,p))) : 61∈P :=
  in_support ok (by norm_num) (by decide)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by decide : 61∣244) _) _)

end OMA.E1052H1.Erdos1052OddSeedObstructions

/-! Every prime-power layer of a two-exponent factor congruent to 2 mod 3
forces a different simple component that contributes a factor of three. -/
namespace OMA.E1052H1.Erdos1052ThreeAdicLayers
open Nat Finset
open OMA.E1052H1.Erdos1052OddSeedObstructions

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

private theorem threes_budget {a : ℕ} {P : Finset ℕ} (ok : ((∀ p∈P, p.Prime ∧ 5≤p) ∧ (2^a+1)*244*(∏ p∈P,(p+1)) = 2^(a+1)*243*(∏ p∈P,p))) (odd : Odd a) :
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

theorem layer_places {a : ℕ} {P excluded : Finset ℕ} (ok : ((∀ p∈P, p.Prime ∧ 5≤p) ∧ (2^a+1)*244*(∏ p∈P,(p+1)) = 2^(a+1)*243*(∏ p∈P,p))) (odd : Odd a)
    (avoid : ∀ p∈excluded, ¬p∣2^a+1) :
    (∑ r∈a.primeFactors.filter (fun p=>p%3=2), a.factorization r)≤
      ((P.filter fun p=>p%3=2) \ excluded).card := by
  let R := a.primeFactors.filter (fun p=>p%3=2)
  let Z := (P.filter fun p=>p%3=2) \ excluded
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
    have skip : q∉excluded := fun h => (avoid q h) (seed_lift odd div seed_dvd)
    exact ⟨q,mem_sdiff.mpr ⟨mem_filter.mpr ⟨seed_of_dvd ok odd div qp lq seed_dvd,qm⟩,skip⟩,ord⟩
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
  exact cards

theorem layer_budget {a : ℕ} {P : Finset ℕ} (ok : ((∀ p∈P, p.Prime ∧ 5≤p) ∧ (2^a+1)*244*(∏ p∈P,(p+1)) = 2^(a+1)*243*(∏ p∈P,p))) (odd : Odd a) :
    (∑ r∈a.primeFactors.filter (fun p=>p%3=2), a.factorization r)+a.factorization 3≤4 := by
  have count := layer_places (excluded:=∅) ok odd (by simp)
  rw [Finset.sdiff_empty] at count
  exact (Nat.add_le_add_right count _).trans (threes_budget ok odd)

end OMA.E1052H1.Erdos1052ThreeAdicLayers

/-! Translate the checked odd-exponent obstructions back to the original
unitary-perfect condition. -/
namespace OMA.E1052H1.Erdos1052OddSeedOriginal
open Nat Finset OMA.E1052H1.Erdos1052OddSeedObstructions
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul sum_udiv_of_isUnitaryPerfect)

private theorem balance {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (single : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (c3 : n.factorization 3=5) (odd_two : Odd (padicValNat 2 n)) :
    ((∀ p∈((n.primeFactors.erase 2).erase 3), p.Prime ∧ 5≤p) ∧ (2^(padicValNat 2 n)+1)*244*(∏ p∈((n.primeFactors.erase 2).erase 3),(p+1)) = 2^((padicValNat 2 n)+1)*243*(∏ p∈((n.primeFactors.erase 2).erase 3),p)) := by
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

end OMA.E1052H1.Erdos1052OddSeedOriginal

/-! Even a prime divisor of the dyadic exponent that is 1 modulo 3 consumes
a place in the three-adic budget, possibly through one additional edge. -/
namespace OMA.E1052H1.Erdos1052AllOddSeeds
open Nat Finset OMA.E1052H1.Erdos1052OddSeedObstructions

private theorem factor_three_mod_four {N : ℕ} (re : N%4=3) :
    ∃ p : ℕ, p.Prime ∧ p∣N ∧ p%4=3 := by
  by_contra! no
  have n0 : N≠0 := by omega
  have eq := congrArg (fun v : ℕ => (v:ZMod 4)) (prod_primeFactors_pow_factorization n0)
  push_cast at eq
  have each (p : ℕ) (hp : p∈N.primeFactors) : (p:ZMod 4)^N.factorization p=1 := by
    obtain ⟨pp,dvd,_⟩ := mem_primeFactors.mp hp
    have p2 : p≠2 := fun h => (by omega : ¬2∣N) (h ▸ dvd)
    have odd := Nat.odd_iff.mp (pp.odd_of_ne_two p2)
    have rem : p%4=1 := by have := no p pp dvd; omega
    have pc : (p:ZMod 4)=1 := by rw [←ZMod.natCast_mod p 4,rem,Nat.cast_one]
    rw [pc,one_pow]
  rw [Finset.prod_congr rfl each] at eq
  have val := congrArg ZMod.val eq
  have one : (1:ZMod 4).val=1 := by decide
  have impossible : (3:ℕ)=1 := by
    simpa only [Finset.prod_const_one,ZMod.val_natCast,re,one] using val
  omega

private theorem minus_two_power {p d : ℕ} (odd : Odd d) (seed : p∣2^d+1) :
    (-(2:ZMod p))^d=1 := by
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr seed
  push_cast at zero
  rw [odd.neg_pow]
  linear_combination -zero

theorem primitive_three_mod_eight {r : ℕ} (rp : r.Prime) (rl : 5≤r) :
    ∃ p : ℕ, p.Prime ∧ 5≤p ∧ p%8=3 ∧ p∣2^r+1 ∧ orderOf (-(2:ZMod p))=r := by
  let : Fact (Nat.Prime 3) := ⟨prime_three⟩
  have ro := rp.odd_of_ne_two (by omega)
  have h : 3∣2^r+1 := seed_lift (d:=1) ro (one_dvd _) (by decide)
  obtain ⟨M,fac⟩ := h
  have two : 4∣2^r := pow_dvd_pow 2 (by omega : 2≤r)
  have mod4 := Nat.mod_eq_zero_of_dvd two
  have mr : M%4=3 := by omega
  have rn : ¬3∣r := fun h => (by omega : (3:ℕ)≠r)
    ((prime_dvd_prime_iff_eq prime_three rp).mp h)
  have val := padicValNat.pow_add_pow (p:=3) (x:=2) (y:=1) (n:=r)
    (by decide : Odd 3) (by decide : 3∣2+1) (by decide : ¬3∣2) ro
  rw [one_pow,padicValNat.self prime_three.one_lt,←Nat.factorization_def r prime_three,
    factorization_eq_zero_of_not_dvd rn,add_zero] at val
  have no3 : ¬3∣M := by
    intro h
    have sq : 3^2∣2^r+1 := by rw [fac,pow_two]; exact Nat.mul_dvd_mul (dvd_refl 3) h
    have low := (padicValNat_dvd_iff_le (p:=3) (by positivity : 2^r+1≠0)).mp sq
    omega
  obtain ⟨p,pp,pm,p4⟩ := factor_three_mod_four mr
  have large : 5≤p := by have := pp.two_le; have : p≠3 := fun h => no3 (h ▸ pm); omega
  let : Fact p.Prime := ⟨pp⟩
  have seed : p∣2^r+1 := fac ▸ dvd_mul_of_dvd_right pm 3
  have yes := minus_two_power ro seed
  have square : IsSquare (-(2:ZMod p)) := by
    obtain ⟨k,hk⟩ := ro
    refine ⟨(-(2:ZMod p))^(k+1),?_⟩
    rw [←pow_add,show k+1+(k+1)=r+1 by omega,pow_succ,yes,one_mul]
  have residues := (ZMod.exists_sq_eq_neg_two_iff (by omega : p≠2)).mp square
  have p8 : p%8=3 := by omega
  have order := orderOf_dvd_of_pow_eq_one yes
  have one : (-(2:ZMod p))≠1 := by
    intro same
    have z : (3:ZMod p)=0 := by linear_combination -same
    have large' := Nat.le_of_dvd (by decide : 0<3) ((ZMod.natCast_eq_zero_iff 3 p).mp z)
    omega
  exact ⟨p,pp,large,p8,seed,(Nat.dvd_prime rp).mp order |>.resolve_left
    (fun h => one (by simpa [h] using pow_orderOf_eq_one (-(2:ZMod p))))⟩

private theorem charge_from_eight {a p : ℕ} {P : Finset ℕ} (ok : ((∀ p∈P, p.Prime ∧ 5≤p) ∧ (2^a+1)*244*(∏ p∈P,(p+1)) = 2^(a+1)*243*(∏ p∈P,p)))
    (pm : p∈P) (p8 : p%8=3) : ∃ q∈P, q%3=2 ∧ (q=p ∨ q∣p+1) := by
  obtain ⟨pp,pl⟩ := ok.1 p pm
  by_cases yes : p%3=2
  · exact ⟨p,pm,yes,Or.inl rfl⟩
  have p0 : p%3≠0 := fun h => (by omega : (3:ℕ)≠p)
    ((prime_dvd_prime_iff_eq prime_three pp).mp (Nat.dvd_of_mod_eq_zero h))
  have four : 4∣p+1 := by omega
  obtain ⟨M,form⟩ := four
  have m3 : M%3=2 := by omega
  have m2 : ¬2∣M := by omega
  obtain ⟨q,qp,qm,q3⟩ := OMA.E1052H1.Erdos1052ThreeAdicLayers.factor_two_mod_three m3
  have q2 : q≠2 := fun e => m2 (e ▸ qm)
  have large : 5≤q := by have := qp.two_le; omega
  have dvd : q∣p+1 := form ▸ dvd_mul_of_dvd_right qm 4
  exact ⟨q,child ok pm qp large dvd,q3,Or.inr dvd⟩

private theorem seed_cannot_be_child {a p q : ℕ} {P : Finset ℕ} (ok : ((∀ p∈P, p.Prime ∧ 5≤p) ∧ (2^a+1)*244*(∏ p∈P,(p+1)) = 2^(a+1)*243*(∏ p∈P,p)))
    (pm : p∈P) (qp : q.Prime) (ql : 5≤q) (seed : q∣2^a+1) (link : q∣p+1) : False := by
  apply OMA.E1052H1.Erdos1052OddSeedObstructions.no_square ok qp ql
  rw [pow_two]
  exact Nat.mul_dvd_mul (dvd_mul_of_dvd_left seed 244)
    (link.trans (Finset.dvd_prod_of_mem (fun r=>r+1) pm))

private theorem distinct_targets {a x y b c : ℕ} {P : Finset ℕ} (ok : ((∀ p∈P, p.Prime ∧ 5≤p) ∧ (2^a+1)*244*(∏ p∈P,(p+1)) = 2^(a+1)*243*(∏ p∈P,p)))
    (xm : x∈P) (ym : y∈P) (distinct : x≠y)
    (xs : x∣2^a+1) (ys : y∣2^a+1) (bm : b∈P)
    (xb : b=x ∨ b∣x+1) (yc : c=y ∨ c∣y+1) : b≠c := by
  rintro rfl
  obtain ⟨bp,bl⟩ := ok.1 b bm
  rcases xb with eq|left <;> rcases yc with same|right
  · exact distinct (eq.symm.trans same)
  · exact seed_cannot_be_child ok ym bp bl (eq.symm ▸ xs) right
  · exact seed_cannot_be_child ok xm bp bl (same.symm ▸ ys) left
  · exact duplicate ok xm ym distinct bp bl left right

/-- Every exceptional seed needs its own three-adic place, regardless of
whether it uses a direct or one-step contribution. -/
theorem exceptional_budget {a : ℕ} {P S : Finset ℕ} (ok : ((∀ p∈P, p.Prime ∧ 5≤p) ∧ (2^a+1)*244*(∏ p∈P,(p+1)) = 2^(a+1)*243*(∏ p∈P,p))) (odd : Odd a)
    (seeds : ∀ p∈S, p.Prime ∧ 5≤p ∧ p∣2^a+1 ∧ (p%3=2 ∨ p%8=3)) :
    S.card+a.factorization 3≤4 := by
  classical
  let Z := P.filter (fun q=>q%3=2)
  have eligible {p : ℕ} (pm : p∈S) : p∈P := by
    obtain ⟨pp,pl,ps,_⟩ := seeds p pm
    exact seed_of_dvd ok odd (dvd_refl a) pp pl ps
  have paths (p : ℕ) (pm : p∈S) : ∃ q∈Z, q=p ∨ q∣p+1 := by
    rcases (seeds p pm).2.2.2 with p3|p8
    · exact ⟨p,mem_filter.mpr ⟨eligible pm,p3⟩,Or.inl rfl⟩
    · obtain ⟨q,qm,q3,route⟩ := charge_from_eight ok (eligible pm) p8
      exact ⟨q,mem_filter.mpr ⟨qm,q3⟩,route⟩
  let f (p : ℕ) := if h:p∈S then Classical.choose (paths p h) else 0
  have uses {p : ℕ} (pm : p∈S) : f p∈Z ∧ (f p=p ∨ f p∣p+1) := by
    simpa only [f,dif_pos pm] using Classical.choose_spec (paths p pm)
  have inject : Set.InjOn f S := by
    intro p pm q qm eq
    by_contra ne
    have le := distinct_targets ok (eligible pm) (eligible qm) ne (seeds p pm).2.2.1
      (seeds q qm).2.2.1 (mem_filter.mp (uses pm).1).1 (uses pm).2 (uses qm).2
    exact le eq
  have count := Finset.card_le_card_of_injOn f (fun _ pm=> (uses pm).1) inject
  have bound := OMA.E1052H1.Erdos1052ThreeAdicLayers.threes_budget ok odd
  exact (Nat.add_le_add_right count _).trans bound

private theorem dyadic_budget {a k : ℕ} {P : Finset ℕ} (ok : ((∀ p∈P, p.Prime ∧ 5≤p) ∧ (2^a+1)*244*(∏ p∈P,(p+1)) = 2^(a+1)*243*(∏ p∈P,p)))
    (powers : 2^k∣∏ p∈P,(p+1)) : k+2≤a+1 := by
  by_contra! excess
  have first : 2^2∣(2^a+1)*244 := dvd_mul_of_dvd_right (by decide : 2^2∣244) _
  have left : 2^(2+k)∣(2^a+1)*244*(∏ p∈P,(p+1)) := by
    simpa only [←pow_add] using Nat.mul_dvd_mul first powers
  have impossible := (pow_dvd_pow 2 (show a+2≤2+k by omega)).trans left
  rw [ok.2] at impossible
  have odd_product (U : Finset ℕ) (included : U⊆P) : Odd (∏ p∈U,p) := by
    classical
    induction U using Finset.induction_on with
    | empty => simp
    | @insert p U fresh ih =>
      rw [prod_insert fresh]
      obtain ⟨pp,pl⟩ := ok.1 p (included (mem_insert_self p U))
      exact (pp.odd_of_ne_two (by omega)).mul (ih fun _ h=>included (mem_insert_of_mem h))
  have tail : Odd (243*(∏ p∈P,p)) := (by decide : Odd 243).mul (odd_product P Subset.rfl)
  have d : 2∣243*(∏ p∈P,p) := by
    apply (Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos (a+1)))
    rw [←pow_succ, ←mul_assoc]
    exact impossible
  exact (Nat.not_even_iff_odd.mpr tail) (even_iff_two_dvd.mpr d)

end OMA.E1052H1.Erdos1052AllOddSeeds

/-! One factor of three in the dyadic exponent leaves space for at most one
other prime divisor: each odd prime `r` forces seeds of orders `r` and `3r`. -/
namespace OMA.E1052H1.Erdos1052OneThree
open Nat Finset OMA.E1052H1.Erdos1052OddSeedObstructions OMA.E1052H1.Erdos1052AllOddSeeds

private theorem seed_of_order_dvd {p d : ℕ} (odd : Odd d)
    (ord : orderOf (-(2:ZMod p))∣d) : p∣2^d+1 := by
  have one := orderOf_dvd_iff_pow_eq_one.mp ord
  rw [odd.neg_pow] at one
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  linear_combination -one

private theorem full_order {r s o : ℕ} (rp : r.Prime) (sp : s.Prime)
    (ord : o∣r*s) (not_r : ¬o∣r) (not_s : ¬o∣s) : o=r*s := by
  obtain ⟨m,eq⟩ := ord
  by_contra improper
  have nontrivial : m≠1 := fun one=>improper (by simpa [one] using eq.symm)
  obtain ⟨q,qp,qm⟩ := Nat.exists_prime_and_dvd nontrivial
  have qr : q∣r*s := eq ▸ dvd_mul_of_dvd_right qm o
  rcases qp.dvd_mul.mp qr with first|second
  · have qeq := (prime_dvd_prime_iff_eq qp rp).mp first
    obtain ⟨k,hk⟩ := qm
    subst q
    have cancel : r*s=r*(o*k) := by rw [eq,hk]; ring
    exact not_s ⟨k,Nat.eq_of_mul_eq_mul_left rp.pos cancel⟩
  · have qeq := (prime_dvd_prime_iff_eq qp sp).mp second
    obtain ⟨k,hk⟩ := qm
    subst q
    have cancel : s*r=s*(o*k) := by rw [mul_comm s r,eq,hk]; ring
    exact not_r ⟨k,Nat.eq_of_mul_eq_mul_left sp.pos cancel⟩

theorem order_budget {a : ℕ} {P D : Finset ℕ} (ok : ((∀ p∈P, p.Prime ∧ 5≤p) ∧ (2^a+1)*244*(∏ p∈P,(p+1)) = 2^(a+1)*243*(∏ p∈P,p))) (odd : Odd a)
    (orders : ∀ d∈D, (∃ carrier, carrier.Prime ∧ 5≤carrier ∧ carrier∣2^a+1 ∧ (carrier%3=2 ∨ carrier%8=3) ∧ orderOf (-(2:ZMod carrier))=d)) : D.card+a.factorization 3≤4 := by
  classical
  let f (d : ℕ) := if h:d∈D then Classical.choose (orders d h) else 0
  have property {d : ℕ} (m : d∈D) : (f d).Prime ∧ 5≤f d ∧ f d∣2^a+1 ∧
      (f d%3=2 ∨ f d%8=3) ∧ orderOf (-(2:ZMod (f d)))=d := by
    have chosen : f d=Classical.choose (orders d m) := by simp only [f,dif_pos m]
    rw [chosen]
    exact Classical.choose_spec (orders d m)
  have inject : Set.InjOn f D := by
    intro d dm e em eq
    exact ((property dm).2.2.2.2.symm.trans (congrArg (fun p=>orderOf (-(2:ZMod p))) eq)).trans
      (property em).2.2.2.2
  have bound := exceptional_budget ok odd (S:=D.image f) (by
    intro p pm
    obtain ⟨d,dm,rfl⟩ := mem_image.mp pm
    obtain ⟨prime,large,div,residue,_⟩ := property dm
    exact ⟨prime,large,div,residue⟩)
  simpa only [Finset.card_image_of_injOn inject] using bound

private theorem first_order {a r : ℕ} (odd : Odd a) (rp : r.Prime) (rl : 5≤r) (rd : r∣a) :
    (∃ carrier, carrier.Prime ∧ 5≤carrier ∧ carrier∣2^a+1 ∧ (carrier%3=2 ∨ carrier%8=3) ∧ orderOf (-(2:ZMod carrier))=r) := by
  obtain ⟨x,xp,xl,x8,xd,xo⟩ := primitive_three_mod_eight rp rl
  exact ⟨x,xp,xl,seed_lift odd rd xd,Or.inr x8,xo⟩

end OMA.E1052H1.Erdos1052OneThree

/-! Mixed products of distinct primes force further exceptional seed orders.
This bounds the number of primes in the odd dyadic exponent. -/
namespace OMA.E1052H1.Erdos1052PrimeSupport
open Nat Finset OMA.E1052H1.Erdos1052OddSeedObstructions OMA.E1052H1.Erdos1052OneThree

private theorem divide_three {d : ℕ} (odd : Odd d) (large : 2≤d) (nd : ¬3∣d) :
    ∃ A, 2^d+1=3*A ∧ A%4=3 ∧ ¬3∣A := by
  obtain ⟨A,form⟩ := seed_lift (d:=1) odd (one_dvd _) (by decide : 3∣2^1+1)
  have d4 : 4∣2^d := pow_dvd_pow 2 large
  have mod4 := Nat.mod_eq_zero_of_dvd d4
  have val := padicValNat.pow_add_pow (p:=3) (x:=2) (y:=1) (n:=d)
    (by decide : Odd 3) (by decide : 3∣2+1) (by decide : ¬3∣2) odd
  rw [one_pow,padicValNat.self prime_three.one_lt,←Nat.factorization_def d prime_three,
    factorization_eq_zero_of_not_dvd nd,add_zero] at val
  refine ⟨A,form,by omega,?_⟩
  intro bad
  have sq : 3^2∣2^d+1 := by rw [form,pow_two]; exact Nat.mul_dvd_mul (dvd_refl 3) bad
  have low := (padicValNat_dvd_iff_le (p:=3) (by positivity : 2^d+1≠0)).mp sq
  omega

private theorem coprime_quotients {r s A B : ℕ} (rp : r.Prime) (sp : s.Prime) (rs : r≠s)
    (ro : Odd r) (so : Odd s) (af : 2^r+1=3*A) (bf : 2^s+1=3*B)
    (a4 : A%4=3) (an : ¬3∣A) : A.Coprime B := by
  by_contra bad
  change A.gcd B≠1 at bad
  obtain ⟨q,qp,div⟩ := Nat.exists_prime_and_dvd bad
  have da := div.trans (Nat.gcd_dvd_left A B)
  have db := div.trans (Nat.gcd_dvd_right A B)
  have q2 : q≠2 := by rintro rfl; omega
  have q3 : q≠3 := by rintro rfl; exact an da
  have ql : 5≤q := by have := qp.two_le; have := Nat.odd_iff.mp (qp.odd_of_ne_two q2); omega
  have first := orderOf_dvd_of_pow_eq_one (OMA.E1052H1.Erdos1052AllOddSeeds.minus_two_power ro
    (af ▸ dvd_mul_of_dvd_right da 3))
  have second := orderOf_dvd_of_pow_eq_one (OMA.E1052H1.Erdos1052AllOddSeeds.minus_two_power so
    (bf ▸ dvd_mul_of_dvd_right db 3))
  have rgcd : r.gcd s=1 := (coprime_primes rp sp).mpr rs
  have one : orderOf (-(2:ZMod q))∣1 := by
    have common := Nat.dvd_gcd first second
    rwa [rgcd] at common
  have too_small := Nat.le_of_dvd (by decide : 0<(2:ℕ)^1+1)
    (OMA.E1052H1.Erdos1052OneThree.seed_of_order_dvd (by decide : Odd 1) one)
  omega

theorem mixed_order {a r s : ℕ} {P : Finset ℕ} (ok : ((∀ p∈P, p.Prime ∧ 5≤p) ∧ (2^a+1)*244*(∏ p∈P,(p+1)) = 2^(a+1)*243*(∏ p∈P,p))) (odd : Odd a)
    (rp : r.Prime) (sp : s.Prime) (rl : 5≤r) (sl : 5 ≤ s) (rs : r≠s) (rd : r*s∣a) :
    (∃ carrier, carrier.Prime ∧ 5≤carrier ∧ carrier∣2^a+1 ∧ (carrier%3=2 ∨ carrier%8=3) ∧ orderOf (-(2:ZMod carrier))=(r*s)) := by
  have ro := rp.odd_of_ne_two (by omega)
  have so := sp.odd_of_ne_two (by omega)
  have r3 : ¬3∣r := fun d => (by omega : (3:ℕ)≠r) ((prime_dvd_prime_iff_eq prime_three rp).mp d)
  have s3 : ¬3∣s := fun d => (by omega : (3:ℕ)≠s) ((prime_dvd_prime_iff_eq prime_three sp).mp d)
  obtain ⟨A,af,a4,an⟩ := divide_three ro (by omega) r3
  obtain ⟨B,bf,b4,_⟩ := divide_three so (by omega) s3
  have total_odd := ro.mul so
  have minimum : 2≤r*s := (by decide : 2≤5*5).trans (Nat.mul_le_mul rl sl)
  obtain ⟨U,uf,u4,un⟩ := divide_three total_odd minimum (fun d=>(prime_three.dvd_mul.mp d).elim r3 s3)
  have AU : A∣U := by
    have h := seed_lift total_odd (dvd_mul_right r s) (dvd_refl (2^r+1))
    rw [af,uf] at h
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) h
  have BU : B∣U := by
    have h := seed_lift total_odd (dvd_mul_left s r) (dvd_refl (2^s+1))
    rw [bf,uf] at h
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0<3) h
  obtain ⟨M,hM⟩ := (coprime_quotients rp sp rs ro so af bf a4 an).mul_dvd_of_dvd_of_dvd AU BU
  have ab : (A*B)%4=1 := by rw [Nat.mul_mod,a4,b4]
  rw [hM,Nat.mul_mod,ab,one_mul,Nat.mod_mod] at u4
  obtain ⟨p,pp,pM,p4⟩ := OMA.E1052H1.Erdos1052AllOddSeeds.factor_three_mod_four u4
  have pU : p∣U := hM ▸ dvd_mul_of_dvd_right pM (A*B)
  have p3 : p≠3 := by rintro rfl; exact un pU
  have pl : 5≤p := by have := pp.two_le; omega
  have seed : p∣2^(r*s)+1 := uf ▸ dvd_mul_of_dvd_right pU 3
  let o := orderOf (-(2:ZMod p))
  have power := OMA.E1052H1.Erdos1052AllOddSeeds.minus_two_power total_odd seed
  have ord := orderOf_dvd_of_pow_eq_one power
  have not_two (square : p^2∣U) : False := OMA.E1052H1.Erdos1052OddSeedObstructions.no_square ok pp pl
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (seed_lift odd rd (uf ▸ dvd_mul_of_dvd_right square 3)) 244) _)
  have not_r : ¬o∣r := by
    intro d
    have source := OMA.E1052H1.Erdos1052OneThree.seed_of_order_dvd ro d
    rw [af] at source
    have pA := (pp.dvd_mul.mp source).resolve_left (fun d3=>p3 ((prime_dvd_prime_iff_eq pp prime_three).mp d3))
    apply not_two
    rw [hM,pow_two]
    exact Nat.mul_dvd_mul (dvd_mul_of_dvd_left pA B) pM
  have not_s : ¬o∣s := by
    intro d
    have source := OMA.E1052H1.Erdos1052OneThree.seed_of_order_dvd so d
    rw [bf] at source
    have pB := (pp.dvd_mul.mp source).resolve_left (fun d3=>p3 ((prime_dvd_prime_iff_eq pp prime_three).mp d3))
    apply not_two
    rw [hM,pow_two]
    exact Nat.mul_dvd_mul (dvd_mul_of_dvd_right pB A) pM
  let : Fact p.Prime := ⟨pp⟩
  have square : IsSquare (-(2:ZMod p)) := by
    obtain ⟨k,hk⟩ := total_odd
    refine ⟨(-(2:ZMod p))^(k+1),?_⟩
    rw [←pow_add,show k+1+(k+1)=r*s+1 by omega,pow_succ,power,one_mul]
  have residue := (ZMod.exists_sq_eq_neg_two_iff (by omega : p≠2)).mp square
  exact ⟨p,pp,pl,seed_lift odd rd seed,Or.inr (by omega),
    OMA.E1052H1.Erdos1052OneThree.full_order rp sp ord not_r not_s⟩

private theorem prime_not_product {p r s : ℕ} (pp : p.Prime) (rp : r.Prime) (sp : s.Prime) : p≠r*s := by
  intro eq
  exact not_prime_of_mul_eq rfl rp.ne_one sp.ne_one (eq ▸ pp)

/-- The mixed order uses a fifth type of place: it costs one in addition to
all the prime-power layers that were already counted for each of the two
base primes. -/
theorem mixed_budget {a r s : ℕ} {P : Finset ℕ} (ok : ((∀ p∈P, p.Prime ∧ 5≤p) ∧ (2^a+1)*244*(∏ p∈P,(p+1)) = 2^(a+1)*243*(∏ p∈P,p))) (odd : Odd a)
    (rp : r.Prime) (sp : s.Prime) (rl : 5≤r) (sl : 5 ≤ s) (rs : r≠s) (rd : r∣a) (sd : s∣a) :
    (if r%3=2 then a.factorization r else 1)+(if s%3=2 then a.factorization s else 1)+a.factorization 3≤3 := by
  let weights (p : ℕ) := if p%3=2 then a.factorization p else 1
  let orders (p : ℕ) := (Icc 1 (weights p)).image (p^·)
  let X := orders r
  let Y := orders s
  have mult := ((coprime_primes rp sp).mpr rs).mul_dvd_of_dvd_of_dvd rd sd
  have card {p : ℕ} (pp : p.Prime) : (orders p).card=weights p := by
    unfold orders
    rw [Finset.card_image_of_injOn (pow_right_injective₀ pp.pos pp.ne_one).injOn,
      Nat.card_Icc,Nat.add_sub_cancel]
  have disjoint : Disjoint X Y := by
    refine Finset.disjoint_left.mpr ?_
    intro d dx dy
    obtain ⟨i,im,hi⟩ := mem_image.mp dx
    obtain ⟨j,_,hj⟩ := mem_image.mp dy
    have ip : 0 < i := (mem_Icc.mp im).1
    have div : r∣s^j := (hi.trans hj.symm) ▸ dvd_pow_self r ip.ne'
    exact rs ((prime_dvd_prime_iff_eq rp sp).mp (rp.dvd_of_dvd_pow div))
  have distinct : r*s∉X∪Y := by
    intro mem
    rcases mem_union.mp mem with mem|mem
    · obtain ⟨j,_,hj⟩ := mem_image.mp mem
      have div : s∣r^j := hj.symm ▸ dvd_mul_left s r
      exact rs.symm ((prime_dvd_prime_iff_eq sp rp).mp (sp.dvd_of_dvd_pow div))
    · obtain ⟨j,_,hj⟩ := mem_image.mp mem
      have div : r∣s^j := hj.symm ▸ dvd_mul_right r s
      exact rs ((prime_dvd_prime_iff_eq rp sp).mp (rp.dvd_of_dvd_pow div))
  have eligible {p d : ℕ} (pp : p.Prime) (pl : 5≤p) (pd : p∣a) (dm : d∈orders p) :
      (∃ carrier, carrier.Prime ∧ 5≤carrier ∧ carrier∣2^a+1 ∧ (carrier%3=2 ∨ carrier%8=3) ∧ orderOf (-(2:ZMod carrier))=d) := by
    obtain ⟨j,jm,rfl⟩ := mem_image.mp dm
    obtain ⟨j1,limit⟩ := mem_Icc.mp jm
    change j≤(if p%3=2 then a.factorization p else 1) at limit
    by_cases p3 : p%3=2
    · rw [if_pos p3] at limit
      have pow_d : p^j∣a := (pp.pow_dvd_iff_le_factorization odd.pos.ne').mpr limit
      obtain ⟨x,xp,xl,x3,xd,xo⟩ := OMA.E1052H1.Erdos1052ThreeAdicLayers.primitive pp
        (pp.odd_of_ne_two (by omega)) pl p3 (by omega : 0<j)
      exact ⟨x,xp,xl,seed_lift odd pow_d xd,Or.inl x3,xo⟩
    · rw [if_neg p3] at limit
      have one : j=1 := by omega
      simpa only [one,pow_one] using OMA.E1052H1.Erdos1052OneThree.first_order odd pp pl pd
  let D := insert (r*s) (X∪Y)
  have total : D.card=weights r+weights s+1 := by
    change (insert (r*s) (X∪Y)).card=_
    rw [Finset.card_insert_of_notMem distinct,Finset.card_union_of_disjoint disjoint,card rp,card sp]
  have count := order_budget ok odd (D:=D) (by
    intro d dm
    rcases mem_insert.mp dm with same|dm
    · subst d
      exact mixed_order ok odd rp sp rl sl rs mult
    · exact (mem_union.mp dm).elim (eligible rp rl rd) (eligible sp sl sd))
  change weights r+weights s+a.factorization 3≤3
  omega

theorem at_most_two {a : ℕ} {P : Finset ℕ} (ok : ((∀ p∈P, p.Prime ∧ 5≤p) ∧ (2^a+1)*244*(∏ p∈P,(p+1)) = 2^(a+1)*243*(∏ p∈P,p))) (odd : Odd a) (no3 : ¬3∣a) :
    a.primeFactors.card≤2 := by
  by_contra! large
  obtain ⟨r,rm⟩ := Finset.card_pos.mp (show 0<a.primeFactors.card by omega)
  have more := Finset.card_erase_add_one rm
  obtain ⟨s,sm,t,tm,st⟩ := Finset.one_lt_card.mp (show 1<(a.primeFactors.erase r).card by omega)
  obtain ⟨sr,sm⟩ := mem_erase.mp sm
  obtain ⟨tr,tm⟩ := mem_erase.mp tm
  have info {p : ℕ} (pm : p∈a.primeFactors) : p.Prime ∧ 5≤p ∧ p∣a := by
    obtain ⟨pp,pd,_⟩ := mem_primeFactors.mp pm
    have p3 : p≠3 := fun eq => no3 (eq ▸ pd)
    have po := Nat.odd_iff.mp (odd.of_dvd_nat pd)
    exact ⟨pp,by have := pp.two_le;omega,pd⟩
  obtain ⟨rp,rl,rd⟩ := info rm
  obtain ⟨sp,sl,sd⟩ := info sm
  obtain ⟨tp,tl,td⟩ := info tm
  have prod_div {p : ℕ} (pp : p.Prime) (ne : r≠p) (pd : p∣a) : r*p∣a :=
    ((coprime_primes rp pp).mpr ne).mul_dvd_of_dvd_of_dvd rd pd
  have separated : r*s≠r*t := fun eq=>st (Nat.eq_of_mul_eq_mul_left rp.pos eq)
  let D : Finset ℕ := {r,s,t,r*s,r*t}
  have card : D.card=5 := by
    simp [D,sr.symm,tr.symm,st,separated,prime_not_product rp rp sp,prime_not_product rp rp tp,
      prime_not_product sp rp sp,prime_not_product sp rp tp,prime_not_product tp rp sp,prime_not_product tp rp tp]
  have count := order_budget ok odd (D:=D) (by
    intro d m
    simp only [D,mem_insert,mem_singleton] at m
    rcases m with h|h|h|h|h <;> subst d
    · exact OMA.E1052H1.Erdos1052OneThree.first_order odd rp rl rd
    · exact OMA.E1052H1.Erdos1052OneThree.first_order odd sp sl sd
    · exact OMA.E1052H1.Erdos1052OneThree.first_order odd tp tl td
    · exact mixed_order ok odd rp sp rl sl sr.symm (prod_div sp sr.symm sd)
    · exact mixed_order ok odd rp tp rl tl tr.symm (prod_div tp tr.symm td))
  omega

/-- The zero-three branch has either one odd prime power or a product of
two. In the latter case the mixed-order budget constrains their exponents. -/
theorem original_without_three {n : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (single : ∀ p, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=3)
    (c3 : n.factorization 3=5) (odd : Odd (padicValNat 2 n))
    (start : 2≤padicValNat 2 n) (no3 : ¬3∣padicValNat 2 n) :
    let a := padicValNat 2 n
    (∃ p e : ℕ, p.Prime ∧ 5≤p ∧ 0<e ∧ a=p^e ∧ (p%3=2 → e≤4)) ∨
    (∃ p q e f : ℕ, p.Prime ∧ q.Prime ∧ 5≤p ∧ 5≤q ∧ p≠q ∧ 0<e ∧ 0<f ∧ a=p^e*q^f ∧
      (if p%3=2 then e else 1)+(if q%3=2 then f else 1)≤3) := by
  let a := padicValNat 2 n
  have a0 : a≠0 := odd.pos.ne'
  have a2 : 2≤a := start
  have ok := OMA.E1052H1.Erdos1052OddSeedOriginal.balance perfect single c3 odd
  have v3 : a.factorization 3=0 := factorization_eq_zero_of_not_dvd no3
  have info {p : ℕ} (pm : p∈a.primeFactors) : p.Prime ∧ 5≤p ∧ p∣a ∧ 0<a.factorization p := by
    obtain ⟨pp,pd,_⟩ := mem_primeFactors.mp pm
    have p3 : p≠3 := fun eq=>no3 (eq ▸ pd)
    have po := Nat.odd_iff.mp (odd.of_dvd_nat pd)
    exact ⟨pp,by have := pp.two_le; omega,pd,pp.factorization_pos_of_dvd a0 pd⟩
  have nonempty : a.primeFactors.Nonempty := by
    apply Finset.nonempty_iff_ne_empty.mpr
    intro complete
    have empty := primeFactors_eq_empty.mp complete
    omega
  have lo := Finset.card_pos.mpr nonempty
  have hi : a.primeFactors.card≤2 := at_most_two ok odd no3
  have form := prod_primeFactors_pow_factorization a0
  change (∃ p e : ℕ, p.Prime ∧ 5≤p ∧ 0<e ∧ a=p^e ∧ (p%3=2 → e≤4)) ∨ _
  by_cases one : a.primeFactors.card=1
  · left
    obtain ⟨p,only⟩ := Finset.card_eq_one.mp one
    have pm : p∈a.primeFactors := by simp [only]
    obtain ⟨pp,pl,pd,hp⟩ := info pm
    rw [only,prod_singleton] at form
    refine ⟨p,a.factorization p,pp,pl,hp,form,?_⟩
    intro p3
    have layer := OMA.E1052H1.Erdos1052ThreeAdicLayers.layer_budget (a:=a) ok odd
    change (∑ r∈a.primeFactors.filter (fun r=>r%3=2),a.factorization r)+a.factorization 3≤4 at layer
    have keep : ({p}:Finset ℕ).filter (fun r=>r%3=2)={p} := by
      apply Finset.filter_eq_self.mpr
      intro r rm
      obtain rfl := mem_singleton.mp rm
      exact p3
    rw [only,keep,sum_singleton,v3,add_zero] at layer
    exact layer
  · right
    obtain ⟨p,q,pq,only⟩ := Finset.card_eq_two.mp (show a.primeFactors.card=2 by omega)
    have pm : p∈a.primeFactors := by simp [only]
    have qm : q∈a.primeFactors := by simp [only]
    obtain ⟨pp,pl,pd,hp⟩ := info pm
    obtain ⟨qp,ql,qd,hq⟩ := info qm
    rw [only,prod_insert (notMem_singleton.mpr pq),prod_singleton] at form
    have cap := mixed_budget (a:=a) ok odd pp qp pl ql pq pd qd
    rw [v3,add_zero] at cap
    exact ⟨p,q,a.factorization p,a.factorization q,pp,qp,pl,ql,pq,hp,hq,form,cap⟩

end OMA.E1052H1.Erdos1052PrimeSupport

/-! In the zero-three branch there are at most two distinct base primes in
the dyadic exponent, with a separate budget for the mixed product. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1
open Nat Finset

def H1 : Prop :=
  ∃ A : ℕ, ∀ n p e : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ r, r.Prime ∧ r≠2 ∧ r^2∣n ↔ r=3) → n.factorization 3=5 →
    let a := padicValNat 2 n
    262≤a → 61∣n → 31∣n → Odd a →
    (∀ d, 10≤d → d≤257 → d∉({11,13}:Finset ℕ) → a%(2*d)≠d) →
    (∀ r∈a.primeFactors, r∈({3,5,7,11,13}:Finset ℕ) ∨ 258≤r) →
    (∀ d∈({263,283,293,337,367,397,443,449}:Finset ℕ), ¬d∣a) →
    p.Prime → 5≤p → 0<e → a=p^e → (p%3=2 → e≤4) →
    (n.primeFactors.filter (fun r=>r%12=1)).card≤A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n p q e f : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ r, r.Prime ∧ r≠2 ∧ r^2∣n ↔ r=3) → n.factorization 3=5 →
    let a := padicValNat 2 n
    262≤a → 61∣n → 31∣n → Odd a →
    (∀ d, 10≤d → d≤257 → d∉({11,13}:Finset ℕ) → a%(2*d)≠d) →
    (∀ r∈a.primeFactors, r∈({3,5,7,11,13}:Finset ℕ) ∨ 258≤r) →
    (∀ d∈({263,283,293,337,367,397,443,449}:Finset ℕ), ¬d∣a) →
    p.Prime → q.Prime → 5≤p → 5≤q → p≠q → 0<e → 0<f → a=p^e*q^f →
    (if p%3=2 then e else 1)+(if q%3=2 then f else 1)≤3 →
    (n.primeFactors.filter (fun r=>r%12=1)).card≤A

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1.H1 := by
  rintro ⟨A,one⟩ ⟨B,two⟩
  refine ⟨max A B,?_⟩
  intro n perfect support c3 a lower n61 n31 odd skip large v3 _ forbidden
  have a0 : a≠0 := odd.pos.ne'
  have no3 : ¬3∣a := by
    intro d
    have positive := prime_three.factorization_pos_of_dvd a0 d
    omega
  have lo : 2≤a := by omega
  rcases OMA.E1052H1.Erdos1052PrimeSupport.original_without_three perfect support c3 odd lo no3 with
    ⟨p,e,pp,pl,ep,form,cap⟩|⟨p,q,e,f,pp,qp,pl,ql,pq,ep,fp,form,cap⟩
  · exact (one n p e perfect support c3 lower n61 n31 odd skip large forbidden pp pl ep form cap).trans (le_max_left ..)
  · exact (two n p q e f perfect support c3 lower n61 n31 odd skip large forbidden pp qp pl ql pq ep fp form cap).trans (le_max_right ..)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1