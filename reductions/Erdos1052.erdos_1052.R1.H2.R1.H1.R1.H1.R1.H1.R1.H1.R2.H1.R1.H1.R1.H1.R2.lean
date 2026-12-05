import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! Pure-prime chains and branching half-successors in the exponent-five case. The unitary balance and valuation budget are adapted from @JaviSoto's #53035. The squarefree pairing is from @intellicoins1's f27af12f06. The direct and one-step seed assignments are adapted from @JaviSoto's #60788. Combining the disjoint demands gives the sharper bound in this branch. -/

namespace OMA.Erdos1052PureSuccessors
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

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (exists_prime_mod3 kernel_balance_one)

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


/- A squarefree half-successor needs two marked factors. From f27af12f06, by @intellicoins1. -/
lemma second_prime {k r : ℕ} (square : Squarefree k) (mod : k%3=1)
    (hr : r∈k.primeFactors) (res : r%3=2) :
    ∃ s∈k.primeFactors, s%3=2 ∧ s≠r := by
  have div := Nat.dvd_of_mem_primeFactors hr
  have eq := Nat.mul_div_cancel' div
  have em := congrArg (fun z : ℕ => z%3) eq
  change (r*(k/r))%3=k%3 at em
  rw [Nat.mul_mod,res,mod] at em
  have rem : (k/r)%3=2 := by omega
  obtain ⟨s,pr,d,m⟩ := (exists_prime_mod3 _ rem)
  have ds : s∣k := d.trans ⟨r,by simpa only [Nat.mul_comm] using eq.symm⟩
  refine ⟨s,Nat.mem_primeFactors.mpr ⟨pr,ds,by omega⟩,m,?_⟩
  rintro rfl
  exact Nat.squarefree_iff_prime_squarefree.mp square s pr (eq ▸ mul_dvd_mul_left s d)


/- Allocation for binary seeds, adapted from PR #60788 by @JaviSoto. -/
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
  obtain ⟨q,qp,qm,q3⟩ := (exists_prime_mod3 _ m3)
  have q2 : q≠2 := fun e => m2 (e ▸ qm)
  have large : 5≤q := by have := qp.two_le; omega
  have dvd : q∣p+1 := form ▸ dvd_mul_of_dvd_right qm 4
  exact ⟨q,child ok pm qp large dvd,q3,Or.inr dvd⟩

private theorem seed_cannot_be_child {a p q : ℕ} {P : Finset ℕ} (ok : ((∀ p∈P, p.Prime ∧ 5≤p) ∧ (2^a+1)*244*(∏ p∈P,(p+1)) = 2^(a+1)*243*(∏ p∈P,p)))
    (pm : p∈P) (qp : q.Prime) (ql : 5≤q) (seed : q∣2^a+1) (link : q∣p+1) : False := by
  apply no_square ok qp ql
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

/-- If three divides the binary seed exactly once, its quotient by three is 3 modulo 4. -/
theorem seed_nonempty {a : ℕ} (odd : Odd a) (large : 3 ≤ a) (hz : a.factorization 3 = 0) :
    ∃ p : ℕ, p.Prime ∧ 5 ≤ p ∧ p ∣ 2^a+1 ∧ p%8=3 := by
  let : Fact (Nat.Prime 3) := ⟨prime_three⟩
  have dv : 3 ∣ 2^a+1 := by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow 2 1
  obtain ⟨M, fac⟩ := dv
  have two : 4 ∣ 2^a := pow_dvd_pow 2 (by omega : 2≤a)
  have md := mod_eq_zero_of_dvd two
  have mr : M%4=3 := by omega
  have val := padicValNat.pow_add_pow (p:=3) (x:=2) (y:=1) (n:=a)
    (by decide : Odd 3) (by decide : 3∣2+1) (by decide : ¬3∣2) odd
  rw [one_pow,padicValNat.self prime_three.one_lt,←Nat.factorization_def a prime_three,hz,add_zero] at val
  have no3 : ¬3∣M := by
    intro h
    have sq : 3^2∣2^a+1 := by rw [fac,pow_two]; exact Nat.mul_dvd_mul (dvd_refl 3) h
    have low := (padicValNat_dvd_iff_le (p:=3) (by positivity : 2^a+1≠0)).mp sq
    omega
  obtain ⟨p,pp,pm,p4⟩ := factor_three_mod_four mr
  have pl : 5≤p := by have := pp.two_le; have : p≠3 := fun h => no3 (h ▸ pm); omega
  let : Fact p.Prime := ⟨pp⟩
  have seed : p∣2^a+1 := fac ▸ dvd_mul_of_dvd_right pm 3
  have yes := minus_two_power odd seed
  have sq : IsSquare (-(2:ZMod p)) := by
    obtain ⟨k,hk⟩ := odd
    refine ⟨(-(2:ZMod p))^(k+1),?_⟩
    rw [←pow_add,show k+1+(k+1)=a+1 by omega,pow_succ,yes,one_mul]
  have re := (ZMod.exists_sq_eq_neg_two_iff (by omega : p≠2)).mp sq
  exact ⟨p,pp,pl,seed,by omega⟩

/-- Half-successor children are ordinary, and their multiplicities are one. -/
private theorem half_data {a p : ℕ} {P : Finset ℕ} (ok : ((∀ x∈P, x.Prime ∧ 5≤x) ∧
      (2^a+1)*244*(∏ q∈P,(q+1))=2^(a+1)*243*(∏ q∈P,q))) (pm : p∈P) (res : p%12=1) :
    Squarefree ((p+1)/2) ∧ ∀ r∈((p+1)/2).primeFactors, r∈P := by
  have half : (p+1)/2 ∣ p+1 := ⟨2,by omega⟩
  have big {r : ℕ} (pr : r.Prime) (hd : r∣(p+1)/2) : 5≤r := by
    have n2 : r≠2 := by rintro rfl; omega
    have n3 : r≠3 := by rintro rfl; omega
    have := pr.two_le
    have := Nat.odd_iff.mp (pr.odd_of_ne_two n2)
    omega
  constructor
  · refine Nat.squarefree_iff_prime_squarefree.mpr fun r pr d => ?_
    exact term_square ok pm pr (big pr ((dvd_mul_right r r).trans d)) (by simpa only [pow_two] using d.trans half)
  · intro r hr
    obtain ⟨pr,d,_⟩ := mem_primeFactors.mp hr
    exact child ok pm pr (big pr d) (d.trans half)

/-- Demand from marked half-successors and binary seed primes draws on disjoint primes. -/
theorem joint_budget {a : ℕ} {P : Finset ℕ} (ok : ((∀ p∈P, p.Prime ∧ 5≤p) ∧
      (2^a+1)*244*(∏ p∈P,(p+1))=2^(a+1)*243*(∏ p∈P,p))) (odd : Odd a)
    (S : Finset ℕ) (seeds : ∀ s∈S, s.Prime ∧ 5 ≤ s ∧ s ∣ 2^a+1 ∧ (s%3=2 ∨ s%8=3)) :
    let J := P.filter (fun p => p%12=1 ∧ ∃ q∈((p+1)/2).primeFactors, q%3=2)
    2*J.card+S.card+a.factorization 3≤4 := by
  classical
  let J := P.filter (fun p => p%12=1 ∧ ∃ q∈((p+1)/2).primeFactors, q%3=2)
  let Z := P.filter (fun q => q%3=2)
  let C := fun p : ℕ => ((p+1)/2).primeFactors.filter (fun q => q%3=2)
  have eligible {s : ℕ} (hs : s∈S) : s∈P := by
    obtain ⟨pr,large,sd,_⟩ := seeds _ hs
    exact seed_of_dvd ok odd (dvd_refl a) pr large sd
  have marked {p r : ℕ} (hp : p∈J) (hr : r∈((p+1)/2).primeFactors) :
      r.Prime ∧ 5 ≤ r ∧ r ∣ p+1 ∧ r∈P := by
    obtain ⟨pm,mod,_⟩ := mem_filter.mp hp
    have rm := (half_data ok pm mod).2 r hr
    exact ⟨(ok.1 r rm).1,(ok.1 r rm).2,(Nat.dvd_of_mem_primeFactors hr).trans ⟨2,by omega⟩,rm⟩
  have double {p : ℕ} (hp : p∈J) : 2≤(C p).card := by
    obtain ⟨pm,mod,r,hr,hres⟩ := mem_filter.mp hp
    have sq := (half_data ok pm mod).1
    obtain ⟨s,hs,sres,ne⟩ := second_prime sq (by omega) hr hres
    exact one_lt_card.mpr ⟨s,mem_filter.mpr ⟨hs,sres⟩,r,mem_filter.mpr ⟨hr,hres⟩,ne⟩
  have unique : (J : Set ℕ).PairwiseDisjoint C := by
    intro p hp t ht ne
    apply disjoint_left.mpr
    intro r hr hrt
    have br := marked hp (mem_filter.mp hr).1
    have bt := marked ht (mem_filter.mp hrt).1
    exact duplicate ok (mem_filter.mp hp).1 (mem_filter.mp ht).1 ne br.1 br.2.1 br.2.2.1 bt.2.2.1
  have existsCharge (s : ℕ) (hs : s∈S) : ∃ q∈Z, q=s ∨ s%8=3 ∧ q∣s+1 := by
    rcases (seeds _ hs).2.2.2 with mod3|mod8
    · exact ⟨s,mem_filter.mpr ⟨eligible hs,mod3⟩,Or.inl rfl⟩
    obtain ⟨q,qm,modq,route⟩ := charge_from_eight ok (eligible hs) mod8
    exact ⟨q,mem_filter.mpr ⟨qm,modq⟩,route.imp_right (fun h => ⟨mod8,h⟩)⟩
  let f (s : ℕ) := if h:s∈S then Classical.choose (existsCharge s h) else 0
  have route {s : ℕ} (hs : s∈S) : f s∈Z ∧ (f s=s ∨ s%8=3 ∧ f s∣s+1) := by
    simpa only [f,dif_pos hs] using (Classical.choose_spec (existsCharge s hs))
  have injective : Set.InjOn f S := by
    intro x hx y hy he
    by_contra ne
    exact distinct_targets ok (eligible hx) (eligible hy) ne (seeds _ hx).2.2.1 (seeds _ hy).2.2.1
      (mem_filter.mp (route hx).1).1 ((route hx).2.imp_right And.right) ((route hy).2.imp_right And.right) he
  have disjoint : Disjoint (S.image f) (J.biUnion C) := by
    apply disjoint_left.mpr
    intro r hr hJ
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hr
    obtain ⟨p,hp,hc⟩ := mem_biUnion.mp hJ
    have mr := marked hp (mem_filter.mp hc).1
    obtain ⟨pm,p12,_⟩ := mem_filter.mp hp
    rcases (route hs).2 with same|⟨s8,dvd⟩
    · exact seed_cannot_be_child ok pm mr.1 mr.2.1 (by rw [same]; exact (seeds _ hs).2.2.1) mr.2.2.1
    · exact duplicate ok pm (eligible hs) (by omega) mr.1 mr.2.1 mr.2.2.1 dvd
  have bound : (S.image f ∪ J.biUnion C).card ≤ Z.card := by
    apply card_le_card
    intro q hq
    rcases mem_union.mp hq with hi|hj
    · obtain ⟨s,hs,rfl⟩ := mem_image.mp hi
      exact (route hs).1
    · obtain ⟨p,hp,hc⟩ := mem_biUnion.mp hj
      have h := mem_filter.mp hc
      exact mem_filter.mpr ⟨(marked hp h.1).2.2.2,h.2⟩
  rw [card_union_of_disjoint disjoint, Finset.card_image_of_injOn injective, card_biUnion unique] at bound
  have hsum := sum_le_sum (s:=J) (f:=fun _ => 2) (g:=fun p => (C p).card) (fun p hp => double hp)
  simp only [sum_const,nsmul_eq_mul] at hsum
  change J.card*2 ≤ ∑ p∈J, (C p).card at hsum
  have hZ := threes_budget ok odd
  change Z.card+a.factorization 3 ≤ 4 at hZ
  change 2*J.card+S.card+a.factorization 3 ≤ 4
  omega

/-- The zero-three branch always has a seed using a place outside the bad half-successors. -/
theorem at_most_one_marked {a : ℕ} {P : Finset ℕ} (ok : ((∀ p∈P, p.Prime ∧ 5≤p) ∧
      (2^a+1)*244*(∏ p∈P,(p+1))=2^(a+1)*243*(∏ p∈P,p))) (odd : Odd a)
    (large : 3≤a) (zero : a.factorization 3=0) :
    (P.filter (fun p => p%12=1 ∧ ∃ q∈((p+1)/2).primeFactors, q%3=2)).card≤1 := by
  obtain ⟨p,pr,ge,dvd,res⟩ := seed_nonempty odd large zero
  have h := joint_budget ok odd {p} (by simpa only [mem_singleton,forall_eq] using
    (show p.Prime ∧ 5≤p ∧ p∣2^a+1 ∧ (p%3=2 ∨ p%8=3) from ⟨pr,ge,dvd,Or.inr res⟩))
  dsimp only at h
  rw [card_singleton,zero] at h
  omega

end OMA.Erdos1052PureSuccessors

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2
open Nat Finset
open OMA.Erdos1052PureSuccessors

/-- Count the incoming links of the form q ↦ 2q−1 inside the actual odd prime support. -/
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
    (n.primeFactors.filter (fun q => q%3=1 ∧ 2*q-1∈n.primeFactors)).card≤A

/-- Count the forks supported entirely on primes 1 modulo 3. Each half-successor here
has two or more distinct prime divisors. -/
def H2 : Prop :=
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
    ((n.primeFactors.filter (fun p => p%12=1)).filter fun p =>
      2≤((p+1)/2).primeFactors.card ∧ ∀ r∈((p+1)/2).primeFactors, r%3=1).card≤A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1.H1 := by
  rintro ⟨K,hK⟩ ⟨L,hL⟩
  refine ⟨K+L+1,?_⟩
  intro n hn rep h5 a ha61 d61 d31 odd skip allowed zero layers veto
  have links := hK n hn rep h5 ha61 d61 d31 odd skip allowed zero layers veto
  have forks := hL n hn rep h5 ha61 d61 d31 odd skip allowed zero layers veto
  let P := (n.primeFactors.erase 2).erase 3
  let T := n.primeFactors.filter (fun p => p%12=1)
  let J := P.filter (fun p => p%12=1 ∧ ∃ r∈((p+1)/2).primeFactors, r%3=2)
  let U := T.filter (fun p => ((p+1)/2).Prime)
  let W := T.filter (fun p => 2≤((p+1)/2).primeFactors.card ∧ ∀ r∈((p+1)/2).primeFactors, r%3=1)
  have ok := balance hn rep h5 odd
  have cap : J.card ≤ 1 := at_most_one_marked ok odd (by omega) zero
  have ordinary {p : ℕ} (hp : p∈T) : p∈P := by
    obtain ⟨pm,mod⟩ := mem_filter.mp hp
    exact mem_erase.mpr ⟨by omega,mem_erase.mpr ⟨by omega,pm⟩⟩
  have countLinks : U.card ≤ K := by
    apply le_trans _ links
    apply Finset.card_le_card_of_injOn (fun p : ℕ => (p+1)/2)
    · intro p hp
      obtain ⟨pt,ph⟩ := mem_filter.mp hp
      obtain ⟨pm,mod⟩ := mem_filter.mp pt
      have child := (half_data ok (ordinary pt) mod).2 _ (Nat.mem_primeFactors.mpr ⟨ph,dvd_rfl,ph.ne_zero⟩)
      have cp : (p+1)/2 ∈ n.primeFactors := mem_of_mem_erase (mem_of_mem_erase child)
      change (p+1)/2 ∈ n.primeFactors.filter (fun q => q%3=1 ∧ 2*q-1∈n.primeFactors)
      exact mem_filter.mpr ⟨cp,by omega,(by simpa only [show 2*((p+1)/2)-1=p by omega] using pm)⟩
    · intro p hp q hq heq
      have h1 := (mem_filter.mp (mem_filter.mp hp).1).2
      have h2 := (mem_filter.mp (mem_filter.mp hq).1).2
      change (p+1)/2=(q+1)/2 at heq
      omega
  have cover : T ⊆ (U∪W)∪J := by
    intro p hp
    have mod := (mem_filter.mp hp).2
    by_cases prime : ((p+1)/2).Prime
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp,prime⟩))
    by_cases bad : ∃ r∈((p+1)/2).primeFactors, r%3=2
    · exact mem_union_right _ (mem_filter.mpr ⟨ordinary hp,mod,bad⟩)
    have low := (ok.1 p (ordinary hp)).2
    have data := half_data ok (ordinary hp) mod
    have num : 2 ≤ ((p+1)/2).primeFactors.card := by
      by_contra! small
      have pos := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega : 1<(p+1)/2))
      obtain ⟨r,er⟩ := Finset.card_eq_one.mp (by omega : ((p+1)/2).primeFactors.card=1)
      have prod := Nat.prod_primeFactors_of_squarefree data.1
      rw [er,Finset.prod_singleton] at prod
      have pr : r.Prime := Nat.prime_of_mem_primeFactors (by rw [er]; exact mem_singleton_self _)
      exact prime (prod ▸ pr)
    have pure : ∀ r∈((p+1)/2).primeFactors, r%3=1 := by
      intro r hr
      have no2 : r%3≠2 := fun h => bad ⟨r,hr,h⟩
      obtain ⟨pr,hd,_⟩ := mem_primeFactors.mp hr
      have no0 : r%3≠0 := by
        intro z
        have three := (Nat.dvd_of_mod_eq_zero z).trans hd
        omega
      omega
    exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hp,num,pure⟩))
  have size := Finset.card_le_card cover
  have outer := Finset.card_union_le (U∪W) J
  have inner := Finset.card_union_le U W
  change W.card≤L at forks
  change T.card≤K+L+1
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R2
