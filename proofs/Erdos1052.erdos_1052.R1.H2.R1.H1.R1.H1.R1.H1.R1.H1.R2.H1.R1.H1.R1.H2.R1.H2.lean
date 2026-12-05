import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R1

namespace OMA.Round19

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (B_step B_anti one_add_le_B two_mul_le)

abbrev abund (p : ℕ) : ℚ := 1 + 1 / (p : ℚ)
abbrev env (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)

def weight (s t p : ℕ) : ℚ :=
  if p = s then abund p * env t
  else if p = 5 then 4/3
  else if p = 7 then (8/7)*(14/13)*(104/102)
  else if p = 11 then 8/7
  else if p = 13 then (14/13)*(104/102)
  else if p = 31 then 64/61
  else if p = 61 then 62/61
  else env p

private theorem amOne (p : ℕ) : 1 ≤ abund p := by
  have h : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
  linarith

theorem weight_bounds {s t p : ℕ} (hp : 2 ≤ p) (ht : 2 ≤ t)
    (hst : 2*s ≤ t+1) : abund p ≤ weight s t p ∧ weight s t p ≤ env p := by
  by_cases h : p=s
  · subst p
    simp only [weight]
    exact ⟨by
      simpa using mul_le_mul_of_nonneg_left ((amOne t).trans (one_add_le_B ht))
        (show 0 ≤ abund s by positivity), B_step hp hst⟩
  · simp only [weight, if_neg h]
    split_ifs with h5 h7 h11 h13 h31 h61
    · subst p; norm_num [abund,env]
    · subst p; norm_num [abund,env]
    · subst p; norm_num [abund,env]
    · subst p; norm_num [abund,env]
    · subst p; norm_num [abund,env]
    · subst p; norm_num [abund,env]
    · exact ⟨one_add_le_B hp,le_rfl⟩

theorem weight_one {s t p : ℕ} (hp : 2 ≤ p) (ht : 2 ≤ t) (hst : 2*s ≤ t+1) :
    1 ≤ weight s t p := (amOne p).trans (weight_bounds hp ht hst).1

private theorem large5 {p : ℕ} (hp : p.Prime) (h2 : p≠2) (hd : 5∣p+1) : 19 ≤ p := by
  have hb := two_mul_le (by decide : Nat.Prime 5) (by decide : 5≠2) hp h2 hd
  have od := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
  by_contra! hn
  have ee : p=9 := by omega
  exact (by decide : ¬Nat.Prime 9) (ee ▸ hp)

private theorem large11 {p : ℕ} (hp : p.Prime) (h2 : p≠2) (hd : 11∣p+1) : 43 ≤ p := by
  have hb := two_mul_le (by decide : Nat.Prime 11) (by decide : 11≠2) hp h2 hd
  have od := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
  by_contra! hn
  have ee : p=21 := by omega
  exact (by decide : ¬Nat.Prime 21) (ee ▸ hp)

private theorem large7 {p : ℕ} (hp : p.Prime) (h2 : p≠2) (h13 : p≠13)
    (hd : 7∣p+1) : 41 ≤ p := by
  have hb := two_mul_le (by decide : Nat.Prime 7) (by decide : 7≠2) hp h2 hd
  have od := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
  by_contra! hn
  have ee : p=27 := by omega
  exact (by decide : ¬Nat.Prime 27) (ee ▸ hp)

private theorem large13 {p : ℕ} (hp : p.Prime) (h2 : p≠2) (hd : 13∣p+1) : 103 ≤ p := by
  have hb := two_mul_le (by decide : Nat.Prime 13) (by decide : 13≠2) hp h2 hd
  have od := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
  by_contra! hn
  have ee : p=25 ∨ p=51 ∨ p=77 := by omega
  rcases ee with h|h|h
  · exact (by decide : ¬Nat.Prime 25) (h ▸ hp)
  · exact (by decide : ¬Nat.Prime 51) (h ▸ hp)
  · exact (by decide : ¬Nat.Prime 77) (h ▸ hp)

theorem weight_step {s t p c : ℕ} (hs : s%3=2) (hp : p.Prime) (hp2 : p≠2)
    (hc : c.Prime) (hc2 : c≠2) (ht : 2 ≤ t) (hst : 2*s ≤ t+1)
    (hd : c∣p+1) (ownerS : c=s → p=t) (owner31 : c=31 → p=61)
    (no61 : c≠61) : abund c * weight s t p ≤ weight s t c := by
  have wup := (weight_bounds hp.two_le ht hst).2
  have wup' {N : ℕ} (hN : 2 ≤ N) (ph : N ≤ p) :
      abund c * weight s t p ≤ abund c * env N :=
    mul_le_mul_of_nonneg_left (wup.trans (B_anti hN ph)) (by positivity)
  by_cases eqS : c=s
  · subst c
    have e := ownerS rfl
    subst p
    have eq : weight s t s = abund s * env t := by simp [weight]
    rw [eq]
    exact mul_le_mul_of_nonneg_left wup (by positivity)
  · conv_rhs => simp only [weight, if_neg eqS]
    split_ifs with h5 h7 h11 h13 h31
    · subst c
      exact (wup' (by decide : 2≤19) (large5 hp hp2 hd)).trans (by norm_num [abund,env])
    · subst c
      by_cases e : p=13
      · subst p
        have ne : (13 : ℕ)≠s := by omega
        norm_num [weight,ne,abund,env]
      · exact (wup' (by decide : 2≤41) (large7 hp hp2 e hd)).trans (by norm_num [abund,env])
    · subst c
      exact (wup' (by decide : 2≤43) (large11 hp hp2 hd)).trans (by norm_num [abund,env])
    · subst c
      exact (wup' (by decide : 2≤103) (large13 hp hp2 hd)).trans (by norm_num [abund,env])
    · subst c
      have e := owner31 rfl
      subst p
      have ne : (61 : ℕ)≠s := by omega
      norm_num [weight,ne,abund,env]
    · exact (mul_le_mul_of_nonneg_left wup (by positivity)).trans
        (B_step hc.two_le (two_mul_le hc hc2 hp hp2 hd))

theorem except_cap {s t p : ℕ} (_hs : s%3=2) (hp : 5 ≤ p) (hprime : p.Prime) (hm : p%3=2)
    (hps : p≠s) (ht : 2 ≤ t) (hst : 2*s ≤ t+1) :
    weight s t p ≤ 4/3 ∧ (p≠5 → weight s t p ≤ 8/7) := by
  by_cases p5 : p=5
  · subst p; norm_num [weight,hps]
  by_cases p11 : p=11
  · subst p; norm_num [weight,hps]
  have ph : 17 ≤ p := by
    by_contra! pl
    have e : p=8 ∨ p=14 := by omega
    rcases e with h|h
    · exact (by decide : ¬Nat.Prime 8) (h ▸ hprime)
    · exact (by decide : ¬Nat.Prime 14) (h ▸ hprime)
  have h := (weight_bounds (show 2 ≤ p by omega) ht hst).2.trans
    (B_anti (by decide : 2≤17) ph)
  exact ⟨h.trans (by norm_num [env]),fun _ => h.trans (by norm_num [env])⟩

private theorem amAnti {q p : ℕ} (hq : 0 < q) (hqp : q ≤ p) : abund p ≤ abund q := by
  have eq := one_div_le_one_div_of_le (show (0:ℚ) < q by exact_mod_cast hq)
    (show (q:ℚ) ≤ p by exact_mod_cast hqp)
  simpa [abund,add_comm] using add_le_add_left eq 1

private theorem posEnv {t : ℕ} (ht : 2 ≤ t) : 0 ≤ env t :=
  zero_le_one.trans ((amOne t).trans (one_add_le_B ht))

theorem rare_product {q s t r : ℕ} {P L : Finset ℕ} (hP : ∀ p∈P, p.Prime ∧ 5 ≤ p)
    (hsub : L⊆P) (hr : 258 ≤ r) (hq : 2*r+1 ≤ q) (ht : 6*r+1 ≤ t)
    (hs : s%3=2) (hq3 : q%3=2) (nqs : q≠s) (hqP : q∈P) (hsP : s∈P)
    (hst : 2*s ≤ t+1) (cap : (P.filter fun p=>p%3=2).card≤3) :
    ∏ p∈L.filter (fun p=>p%3=2), weight s t p ≤ ((259/258)*(775/774)*(16/11) : ℚ) := by
  classical
  let Z := P.filter (fun p=>p%3=2)
  let D := (Z.erase q).erase s
  have ht2 : 2 ≤ t := by omega
  have wPos {p : ℕ} (hp : p∈P) : 1 ≤ weight s t p :=
    weight_one (by have := (hP p hp).2; omega) ht2 hst
  have qZ : q∈Z := mem_filter.mpr ⟨hqP,hq3⟩
  have sZ : s∈Z.erase q := mem_erase.mpr ⟨nqs.symm,mem_filter.mpr ⟨hsP,hs⟩⟩
  have count : D.card≤1 := by
    dsimp only [D]
    rw [card_erase_of_mem sZ, card_erase_of_mem qZ]
    change Z.card≤3 at cap
    omega
  have part : ∏ p∈Z, weight s t p = weight s t q * (weight s t s * ∏p∈D,weight s t p) := by
    rw [←mul_prod_erase Z (weight s t) qZ, ←mul_prod_erase (Z.erase q) (weight s t) sZ]
  have DJ : ∀p∈D, p∈Z ∧ p≠s := by
    intro p hp
    have h := mem_erase.mp hp
    exact ⟨(mem_erase.mp h.2).2,h.1⟩
  have hqc : weight s t q≤(259/258:ℚ) :=
    ((weight_bounds (by omega : 2 ≤ q) ht2 hst).2.trans
      (B_anti (by norm_num : 2≤517) (by omega : 517 ≤ q))).trans (by norm_num [env])
  have htc : env t≤(775/774:ℚ) :=
    (B_anti (by norm_num : 2≤1549) (by omega : 1549 ≤ t)).trans (by norm_num [env])
  have dCap : ∏ p∈D,weight s t p ≤ (if s=5 then (8/7:ℚ) else 4/3) := by
    by_cases hD : D.Nonempty
    · have hc : D.card=1 := by have := card_pos.mpr hD; omega
      obtain ⟨p,hp⟩ := card_eq_one.mp hc
      have pm : p∈D := hp.symm ▸ mem_singleton_self p
      obtain ⟨pZ,pne⟩ := DJ p pm
      obtain ⟨pP,p3⟩ := mem_filter.mp pZ
      have H := except_cap hs (hP p pP).2 (hP p pP).1 p3 pne ht2 hst
      rw [hp,prod_singleton]
      by_cases s5 : s=5
      · rw [if_pos s5]
        exact H.2 (s5 ▸ pne)
      · rw [if_neg s5]
        exact H.1
    · rw [not_nonempty_iff_eq_empty.mp hD,prod_empty]
      split_ifs <;> norm_num
  have dNonneg : 0≤∏ p∈D,weight s t p :=
    prod_nonneg (fun p hp => zero_le_one.trans (wPos (mem_filter.mp (DJ p hp).1).1))
  have sCap : weight s t s * (∏ p∈D,weight s t p) ≤ (775/774:ℚ)*(16/11) := by
    have seq : weight s t s = abund s*env t := by simp [weight]
    rw [seq]
    have henv := posEnv ht2
    have hsPos : 0 ≤ abund s := by positivity
    have hsLim : abund s * (∏p∈D,weight s t p)≤(16/11:ℚ) := by
      by_cases s5 : s=5
      · rw [if_pos s5] at dCap
        have a5 : abund s = 6/5 := by rw [s5]; norm_num [abund]
        rw [a5]
        exact (mul_le_mul_of_nonneg_left dCap (by norm_num)).trans (by norm_num)
      · rw [if_neg s5] at dCap
        have sb : 11 ≤ s := by
          by_contra! hm
          have p8 : s=8 := by have := (hP s hsP).2; omega
          exact (by decide : ¬Nat.Prime 8) (p8 ▸ (hP s hsP).1)
        have ac : abund s ≤ (12/11:ℚ) :=
          (amAnti (by decide : 0<11) sb).trans (by norm_num [abund])
        exact (mul_le_mul ac dCap dNonneg (by norm_num)).trans (by norm_num)
    calc
      abund s * env t * (∏p∈D,weight s t p) = env t * (abund s * ∏p∈D,weight s t p) := by ring
      _ ≤ (775/774:ℚ)*(16/11) :=
        mul_le_mul htc hsLim (mul_nonneg hsPos dNonneg) (by norm_num)
  have thin : L.filter (fun p=>p%3=2)⊆Z := by
    intro p hp
    have H := mem_filter.mp hp
    exact mem_filter.mpr ⟨hsub H.1,H.2⟩
  have hle := prod_le_prod_of_subset_of_one_le (f:=weight s t) thin
    (fun p hp => zero_le_one.trans (wPos (mem_filter.mp (thin hp)).1))
    (fun p hp _ => wPos (mem_filter.mp hp).1)
  rw [part] at hle
  have hh := mul_le_mul hqc sCap
    (mul_nonneg (zero_le_one.trans (wPos hsP)) dNonneg) (by norm_num : (0:ℚ)≤259/258)
  exact hle.trans (hh.trans_eq (by ring))

end OMA.Round19


namespace OMA.Round19.Bridges
open Nat Finset

private theorem fermatZMod {p : ℕ} (hp : p.Prime) {a : ZMod p} (ha : a≠0) : a^(p-1)=1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let u : (ZMod p)ˣ := Units.mk0 a ha
  have H : u ^ Fintype.card (ZMod p)ˣ = 1 := pow_card_eq_one
  rw [ZMod.card_units_eq_totient p, Nat.totient_prime hp] at H
  have h' : ((u ^ (p-1) : (ZMod p)ˣ) : ZMod p) = 1 :=
    congrArg (fun v : (ZMod p)ˣ => (v : ZMod p)) H
  simpa [u] using h' 

theorem prime_order_dvd {p : ℕ} (hp : p.Prime) (hp2 : p≠2) :
    orderOf (-(2:ZMod p)) ∣ p-1 := by
  have nz : (2:ZMod p)≠0 := by
    intro z
    have h : p∣2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using z)
    exact hp2 ((prime_dvd_prime_iff_eq hp prime_two).mp h)
  exact orderOf_dvd_of_pow_eq_one (fermatZMod hp (neg_ne_zero.mpr nz))

private theorem two_pow_half_eq_one {p : ℕ} (hp : p.Prime) (p8 : p%8=7) :
    (2:ZMod p)^(p/2)=1 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let m := p/2
  have ps : p=2*m+1 := by dsimp [m]; omega
  let I := Icc 1 m
  let f (x : ℕ) := if 2*x ≤ m then 2*x else p-2*x
  have iffI (x : ℕ) : x∈I ↔ 1 ≤ x ∧ x ≤ m := mem_Icc
  have fm {x : ℕ} (hx : x∈I) : f x∈I := by
    have h := (iffI x).mp hx
    apply (iffI _).mpr
    dsimp [f]
    split_ifs <;> omega
  have fi : Set.InjOn f ↑I := by
    intro x hx y hy eq
    have L := (iffI x).mp hx
    have R := (iffI y).mp hy
    dsimp only [f] at eq
    split_ifs at eq <;> omega
  have fI : I.image f = I := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      exact fm hj
    · rw [Finset.card_image_of_injOn fi]
  let g (x : ℕ) : ZMod p := if 2*x ≤ m then 1 else -1
  have eval {x : ℕ} (hx : x∈I) : (f x : ZMod p)=g x*((2:ZMod p)*(x:ZMod p)) := by
    have h := (iffI x).mp hx
    by_cases sp : 2*x ≤ m
    · simp [f,g,sp]
    · have dx : 2*x ≤ p := by omega
      simp only [f,g,if_neg sp,Nat.cast_sub dx, Nat.cast_mul, Nat.cast_ofNat]
      simp
  let J := I.filter (fun x=>2*x ≤ m)
  let K := I.filter (fun x=>¬2*x ≤ m)
  have Kshape : K = Icc (m/2+1) m := by
    ext x
    simp only [K,I,mem_filter,mem_Icc]
    omega
  have KK : Even K.card := by
    rw [Kshape,Nat.card_Icc]
    refine ⟨p/8+1,?_⟩
    dsimp [m]
    omega
  have gprod : ∏ x∈I,g x=1 := by
    have H := prod_filter_mul_prod_filter_not I (fun x=>2*x ≤ m) g
    change (∏ x∈J,g x)*(∏ x∈K,g x)=∏x∈I,g x at H
    rw [←H]
    have JA : ∏ x∈J,g x=1 := by
      rw [←Finset.prod_const_one]
      refine prod_congr rfl (fun x hx=> ?_)
      exact if_pos (mem_filter.mp hx).2
    have KA : ∏ x∈K,g x=1 := by
      calc
        _ = ∏ x∈K,(-1:ZMod p) := prod_congr rfl (fun x hx=>if_neg (mem_filter.mp hx).2)
        _ = 1 := by rw [Finset.prod_const, KK.neg_pow, one_pow]
    rw [JA,KA,mul_one]
  have pH : ∏ x∈I,(f x:ZMod p) = ∏ x∈I,(x:ZMod p) := by
    calc
      _ = ∏ x∈I.image f,(x:ZMod p) := (Finset.prod_image fi).symm
      _ = _ := by rw [fI]
  have nz : (∏ x∈I,(x:ZMod p))≠0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro x hx he
    have xd := (ZMod.natCast_eq_zero_iff _ _).mp he
    have J0 := (iffI x).mp hx
    have le := Nat.le_of_dvd (by omega : 0 < x) xd
    omega
  have size : I.card=m := by dsimp only [I]; rw [Nat.card_Icc]; omega
  have evprod : ∏ x∈I,(f x:ZMod p) = (2 : ZMod p)^m * ∏ x∈I,(x:ZMod p) := by
    calc
      _ = ∏ x∈I,g x*((2:ZMod p)*(x:ZMod p)) := prod_congr rfl (fun _ hx=>eval hx)
      _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,gprod,one_mul,Finset.prod_const,size]
  rw [evprod] at pH
  apply mul_right_cancel₀ nz
  simpa only [one_mul] using pH

theorem sq_neg_two_residue {p : ℕ} (hp : p.Prime) (hp2 : p≠2) (p4 : p%4=3)
    (hs : IsSquare (-(2 : ZMod p))) : p%8=3 := by
  let : Fact p.Prime := ⟨hp⟩
  by_contra! bad
  have p8 : p%8=7 := by omega
  have pHalf := two_pow_half_eq_one hp p8
  have od : Odd (p/2) := Nat.odd_iff.mpr (by omega)
  have minus : (-(2:ZMod p))^(p/2)=-1 := by rw [od.neg_pow,pHalf]
  obtain ⟨x,hx⟩ := hs
  have dn : (2:ZMod p)≠0 := by
    intro z
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using z)))
  have xn : x≠0 := by
    intro he
    rw [he,mul_zero] at hx
    exact dn (neg_eq_zero.mp hx)
  have tx := fermatZMod hp xn
  have whole : (-(2:ZMod p))^(p/2)=1 := by
    rw [hx,←sq,←pow_mul,show 2*(p/2)=p-1 by omega,tx]
  have eq : (2:ZMod p)=0 := by linear_combination minus-whole
  exact dn eq

end OMA.Round19.Bridges


namespace OMA.Round19

open Nat Finset

theorem factor_res3 {N : ℕ} (h : N%3=2) :
    ∃ p, p.Prime ∧ p∣N ∧ p%3=2 := by
  by_contra! no
  have nz : N≠0 := by omega
  have eq := congrArg (fun v : ℕ => (v:ZMod 3)) (prod_primeFactors_pow_factorization nz)
  push_cast at eq
  have each (p : ℕ) (hp : p∈N.primeFactors) : (p:ZMod 3)^N.factorization p=1 := by
    obtain ⟨pp,dvd,_⟩ := mem_primeFactors.mp hp
    have neither := no p pp dvd
    have noZero : p%3≠0 := by
      intro e
      have d := Nat.mod_eq_zero_of_dvd ((dvd_of_mod_eq_zero e).trans dvd)
      omega
    have rem : p%3=1 := by omega
    have pc : (p:ZMod 3)=1 := by rw [←ZMod.natCast_mod p 3,rem,Nat.cast_one]
    rw [pc,one_pow]
  rw [Finset.prod_congr rfl each] at eq
  have val := congrArg ZMod.val eq
  have impossible : (2:ℕ)=1 := by
    simpa only [Finset.prod_const_one,ZMod.val_natCast,h,ZMod.val_one] using val
  omega

theorem factor_res4 {N : ℕ} (h : N%4=3) :
    ∃ p, p.Prime ∧ p∣N ∧ p%4=3 := by
  by_contra! no
  have nz : N≠0 := by omega
  have eq := congrArg (fun v : ℕ => (v:ZMod 4)) (prod_primeFactors_pow_factorization nz)
  push_cast at eq
  have each (p : ℕ) (hp : p∈N.primeFactors) : (p:ZMod 4)^N.factorization p=1 := by
    obtain ⟨pp,dvd,_⟩ := mem_primeFactors.mp hp
    have p2 : p≠2 := fun e => (by omega : ¬2∣N) (e ▸ dvd)
    have odd := Nat.odd_iff.mp (pp.odd_of_ne_two p2)
    have rem : p%4=1 := by have := no p pp dvd; omega
    have pc : (p:ZMod 4)=1 := by rw [←ZMod.natCast_mod p 4,rem,Nat.cast_one]
    rw [pc,one_pow]
  rw [Finset.prod_congr rfl each] at eq
  have val := congrArg ZMod.val eq
  have one : (1:ZMod 4).val=1 := by decide
  have impossible : (3:ℕ)=1 := by
    simpa only [Finset.prod_const_one,ZMod.val_natCast,h,one] using val
  omega

theorem minus2_for {p d : ℕ} (h : Odd d) (dvd : p∣2^d+1) :
    (-(2:ZMod p))^d=1 := by
  have zero := (ZMod.natCast_eq_zero_iff _ _).mpr dvd
  push_cast at zero
  rw [h.neg_pow]
  linear_combination -zero

theorem seed_from_order {p d : ℕ} (odd : Odd d)
    (ord : orderOf (-(2:ZMod p))∣d) : p∣2^d+1 := by
  have one := orderOf_dvd_iff_pow_eq_one.mp ord
  rw [odd.neg_pow] at one
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  linear_combination -one

theorem fullOrder {r s o : ℕ} (rp : r.Prime) (sp : s.Prime)
    (ord : o∣r*s) (not_r : ¬o∣r) (not_s : ¬o∣s) : o=r*s := by
  obtain ⟨m,eq⟩ := ord
  by_contra improper
  have hm : m≠1 := fun one=>improper (by simpa [one] using eq.symm)
  obtain ⟨q,qp,qm⟩ := Nat.exists_prime_and_dvd hm
  have qr : q∣r*s := eq ▸ dvd_mul_of_dvd_right qm o
  rcases qp.dvd_mul.mp qr with h|h
  · obtain ⟨k,hk⟩ := qm
    have qeq := (prime_dvd_prime_iff_eq qp rp).mp h
    subst q
    have cancel : r*s=r*(o*k) := by rw [eq,hk]; ring
    exact not_s ⟨k,Nat.eq_of_mul_eq_mul_left rp.pos cancel⟩
  · obtain ⟨k,hk⟩ := qm
    have qeq := (prime_dvd_prime_iff_eq qp sp).mp h
    subst q
    have cancel : s*r=s*(o*k) := by rw [mul_comm s r,eq,hk]; ring
    exact not_r ⟨k,Nat.eq_of_mul_eq_mul_left sp.pos cancel⟩

theorem first_root {r : ℕ} (rp : r.Prime) (rl : 258 ≤ r) (r3 : r%3=2) :
    ∃ q, q.Prime ∧ q%3=2 ∧ 2*r+1 ≤ q ∧ q∣2^r+1 := by
  have ro := rp.odd_of_ne_two (by omega)
  have rem : r%6=5 := by have := Nat.odd_iff.mp ro; omega
  have cyc : 2^r ≡ 2^(r%6) [MOD 9] := calc
    _ = (2^6)^(r/6)*2^(r%6) := by rw [←pow_mul,←pow_add,Nat.div_add_mod]
    _ ≡ 1^(r/6)*2^(r%6) [MOD 9] :=
      ((show 2^6 ≡ 1 [MOD 9] by decide).pow _).mul_right _
    _ = _ := by simp
  have x9 : 2^r%9=5 := by
    change 2^r%9=2^(r%6)%9 at cyc
    rw [rem] at cyc
    norm_num at cyc
    exact cyc
  let M := (2^r+1)/3
  have hM : 2^r+1=3*M := by dsimp [M]; omega
  have modM : M%3=2 := by omega
  have d2 : 2∣2^r := dvd_pow_self 2 (by omega)
  obtain ⟨q,qp,dq,q3⟩ := factor_res3 modM
  have q2 : q≠2 := by
    intro h
    subst q
    omega
  have div : q∣2^r+1 := hM ▸ dvd_mul_of_dvd_right dq 3
  have yes := minus2_for ro div
  have od := orderOf_dvd_of_pow_eq_one yes
  have order : orderOf (-(2:ZMod q))=r := by
    rcases (Nat.dvd_prime rp).mp od with h|h
    · have eq : (-(2:ZMod q))=1 := by simpa [h] using pow_orderOf_eq_one (-(2:ZMod q))
      have z : (3:ZMod q)=0 := by linear_combination -eq
      have d := (ZMod.natCast_eq_zero_iff 3 q).mp z
      have he := (prime_dvd_prime_iff_eq qp prime_three).mp d
      omega
    · exact h
  have d := OMA.Round19.Bridges.prime_order_dvd qp q2
  rw [order] at d
  have ev : 2∣q-1 := by have := Nat.odd_iff.mp (qp.odd_of_ne_two q2); omega
  have cop := (Nat.coprime_primes prime_two rp).mpr (by omega)
  have dv := cop.mul_dvd_of_dvd_of_dvd ev d
  have lb := Nat.le_of_dvd (by have := qp.two_le; omega : 0 < q-1) dv
  exact ⟨q,qp,q3,by have := qp.two_le; omega,div⟩

theorem ternary_child {t : ℕ} (ht : t%3=1) (h8 : t%8=3) :
    ∃ s, s.Prime ∧ 5 ≤ s ∧ s%3=2 ∧ s∣t+1 := by
  let M := (t+1)/4
  have f : t+1=4*M := by dsimp [M]; omega
  have m3 : M%3=2 := by omega
  obtain ⟨s,sp,sd,s3⟩ := factor_res3 m3
  have s2 : s≠2 := by rintro rfl; omega
  exact ⟨s,sp,by have := sp.two_le; omega,s3,f ▸ dvd_mul_of_dvd_right sd 4⟩

private theorem cubic_quot (x : ℕ) (x3 : x%3=2) (x4 : x%4=0) :
    ∃ M : ℕ, M%3=1 ∧ M%4=3 ∧ x*x+1=x+3*M ∧ x^3+1=(x+1)*(3*M) := by
  let u := x/3
  let M := 3*u*(u+1)+1
  have xform : x=3*u+2 := by dsimp only [u]; omega
  have gel : x*x+1=x+3*M := by
    dsimp only [M]
    calc
      x*x+1 = (3*u+2)*(3*u+2)+1 := by rw [←xform]
      _ = 3*u+2+3*(3*u*(u+1)+1) := by ring
      _ = _ := by rw [←xform]
  have fx : x^3+1=(x+1)*(3*M) := by
    dsimp only [M]
    calc
      x^3+1 = (3*u+2)^3+1 := by rw [←xform]
      _ = ((3*u+2)+1)*(3*(3*u*(u+1)+1)) := by ring
      _ = _ := by rw [←xform]
  have lhs : (x^3+1)%4=1 := by rw [Nat.add_mod,Nat.pow_mod,x4]
  have base : (x+1)%4=1 := by omega
  rw [fx,Nat.mul_mod,base,one_mul,Nat.mod_mod] at lhs
  have M4 : M%4=3 := by omega
  have M3 : M%3=1 := by dsimp only [M]; rw [mul_assoc]; omega
  exact ⟨M,M3,M4,gel,fx⟩

theorem second_root_core
    (primeOrder : ∀ {p : ℕ}, p.Prime → p≠2 → orderOf (-(2:ZMod p))∣p-1)
    (residueLaw : ∀ {p : ℕ}, p.Prime → p≠2 → p%4=3 → IsSquare (-(2:ZMod p)) → p%8=3)
    {r : ℕ} (rp : r.Prime) (rl : 258 ≤ r) :
    ∃ t, t.Prime ∧ t%3=1 ∧ t%8=3 ∧ 6*r+1 ≤ t ∧ t∣2^(3*r)+1 := by
  have ro := rp.odd_of_ne_two (by omega)
  have oddTriple := (show Odd (3:ℕ) by decide).mul ro
  let x := 2^r
  have x3d : 3∣x+1 := by
    simpa only [one_pow] using ro.nat_add_dvd_pow_add_pow 2 1
  have x3 : x%3=2 := by omega
  have x4 : x%4=0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 (by omega : 2 ≤ r))
  obtain ⟨M,M3,M4,gel,fx⟩ := cubic_quot x x3 x4
  obtain ⟨t,tp,tm,t4⟩ := factor_res4 M4
  have t2 : t≠2 := by omega
  have t3 : t≠3 := by rintro rfl; omega
  have div : t∣2^(3*r)+1 := by
    rw [mul_comm 3 r,pow_mul]
    change t∣x^3+1
    rw [fx]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right tm 3) _
  have yes := minus2_for oddTriple div
  have noR : ¬orderOf (-(2:ZMod t))∣r := by
    intro h
    have dx := seed_from_order ro h
    have xd : (x:ZMod t)+1=0 := by
      change t∣x+1 at dx
      have h := (ZMod.natCast_eq_zero_iff _ _).mpr dx
      push_cast at h
      exact h
    have no : (3:ZMod t)≠0 := by
      intro eq
      exact t3 ((prime_dvd_prime_iff_eq tp prime_three).mp ((ZMod.natCast_eq_zero_iff 3 t).mp (by simpa using eq)))
    have me : (M:ZMod t)=0 := (ZMod.natCast_eq_zero_iff M t).mpr tm
    have mol := congrArg (Nat.cast : ℕ→ZMod t) gel
    push_cast at mol
    rw [me,mul_zero,add_zero] at mol
    have p : (x:ZMod t)=-1 := eq_neg_of_add_eq_zero_left xd
    rw [p] at mol
    apply no
    linear_combination mol
  have no3 : ¬orderOf (-(2:ZMod t))∣3 := by
    intro h
    have d := seed_from_order (show Odd (3:ℕ) by decide) h
    exact t3 ((prime_dvd_prime_iff_eq tp prime_three).mp (tp.dvd_of_dvd_pow (show t∣3^2 from d)))
  have ord := fullOrder prime_three rp (orderOf_dvd_of_pow_eq_one yes) no3 noR
  have d := primeOrder tp t2
  rw [ord] at d
  have ev : 2∣t-1 := by have := Nat.odd_iff.mp (tp.odd_of_ne_two t2); omega
  have cop : Nat.Coprime 2 (3*r) :=
    ((Nat.coprime_primes Nat.prime_two Nat.prime_three).mpr (by decide)).mul_right
      ((Nat.coprime_primes Nat.prime_two rp).mpr (by omega))
  have dvd := cop.mul_dvd_of_dvd_of_dvd ev d
  have low := Nat.le_of_dvd (by have := tp.two_le; omega : 0 < t-1) dvd
  have sq : IsSquare (-(2:ZMod t)) := by
    obtain ⟨b,hb⟩ := oddTriple
    refine ⟨(-(2:ZMod t))^(b+1),?_⟩
    rw [←pow_add,show b+1+(b+1)=3*r+1 by rw [hb]; omega,pow_succ,yes,one_mul]
  have residue := residueLaw tp t2 t4 sq
  have d3 : 3∣t-1 := (dvd_mul_right 3 r).trans d
  exact ⟨t,tp,by have := tp.two_le; omega,residue,by have := tp.two_le; omega,div⟩


theorem second_root {r : ℕ} (rp : r.Prime) (rl : 258 ≤ r) :
    ∃ t, t.Prime ∧ t%3=1 ∧ t%8=3 ∧ 6*r+1 ≤ t ∧ t∣2^(3*r)+1 :=
  second_root_core OMA.Round19.Bridges.prime_order_dvd OMA.Round19.Bridges.sq_neg_two_residue rp rl

end OMA.Round19


namespace OMA.Round19
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (tail_bound mersenne_small)

theorem mersenne_fixed_cap {M : Finset ℕ} {β : ℕ → ℚ}
    (hprime : ∀ p ∈ M, p.Prime ∧ 5 ≤ p)
    (hpow : ∀ p ∈ M, ∃ k : ℕ, p + 1 = 2^k)
    (hβ : ∀ p ∈ M, 1 ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1))
    (h7 : β 7 = (8/7)*(14/13)*(104/102))
    (h31 : β 31 = 64/61)
    (h127 : β 127 = 64/63) :
    (∏ p ∈ M, β p) ≤ (8/7)*(14/13)*(104/102)*(64/61)*(64/63)*(1536/1535) := by
  let S := M.filter (fun q => q < 8191)
  let T := M.filter (fun q => 8191 ≤ q)
  have hsmall : S ⊆ ({7,31,127} : Finset ℕ) := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨hm, hlt⟩
    rcases hpow q hm with ⟨k, hk⟩
    rcases mersenne_small (hprime q hm).1 hk hlt with h3 | hseven | hthirty | hlast
    · have := (hprime q hm).2; omega
    · simp [hseven]
    · simp [hthirty]
    · simp [hlast]
  have hsmallprod : (∏ q ∈ S, β q) ≤ (8/7)*(14/13)*(104/102)*(64/61)*(64/63) := by
    calc
      _ ≤ ∏ q ∈ ({7,31,127}:Finset ℕ), β q :=
        Finset.prod_le_prod_of_subset_of_one_le hsmall
          (fun q hq => zero_le_one.trans (hβ q (Finset.mem_filter.mp hq).1).1)
          (by
            intro q hq _
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq
            rcases hq with h | h | h <;> subst q <;> norm_num [h7,h31,h127])
      _ = _ := by norm_num [Finset.prod_insert, h7,h31,h127, mul_assoc]
  have hgap : ∀ q ∈ T, ∀ p ∈ T, q < p → 2*q+1 ≤ p := by
    intro q hq p hp hqp
    rcases hpow q (Finset.mem_filter.mp hq).1 with ⟨j,hj⟩
    rcases hpow p (Finset.mem_filter.mp hp).1 with ⟨k,hk⟩
    have hjk : j < k := by
      by_contra! hn
      have hle : (2:ℕ)^k ≤ 2^j := Nat.pow_le_pow_right (by norm_num) hn
      omega
    have hle : (2:ℕ)^(j+1) ≤ 2^k := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ] at hle
    omega
  have htailprod : (∏ q ∈ T, β q) ≤ 1536/1535 := by
    calc
      _ ≤ ∏ q ∈ T, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
        Finset.prod_le_prod
          (fun q hq => zero_le_one.trans (hβ q (Finset.mem_filter.mp hq).1).1)
          (fun q hq => (hβ q (Finset.mem_filter.mp hq).1).2)
      _ ≤ (((8191 : ℕ) : ℚ) + 1) / (((8191 : ℕ) : ℚ) - 3) :=
        tail_bound T.card T 8191 rfl (by norm_num)
          (fun _ h => (Finset.mem_filter.mp h).2) hgap
      _ ≤ _ := by norm_num
  have hnonneg : 0 ≤ ∏ q ∈ T, β q :=
    Finset.prod_nonneg (fun q hq => zero_le_one.trans (hβ q (Finset.mem_filter.mp hq).1).1)
  calc
    _ = (∏ q ∈ S, β q) * ∏ q ∈ T, β q := by
      simpa [S,T,not_lt] using (Finset.prod_filter_mul_prod_filter_not M (fun q : ℕ => q < 8191) β).symm
    _ ≤ _ := mul_le_mul hsmallprod htailprod hnonneg (by norm_num)

end OMA.Round19


namespace OMA.Round19

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (two_mul_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts master_gen kernel_balance_one prime_dvd_three_pow)
open OMA.E1052H2.Erdos1052OddSeedObstructions (seed_lift six_threes_impossible)

private theorem ternary_cap {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p∈P, p.Prime ∧ 5 ≤ p)
    (bal : (2^a+1)*244*(∏p∈P,(p+1))=2^(a+1)*243*(∏p∈P,p))
    (odd : Odd a) (d3 : 3∣a) : (P.filter (fun q=>q%3=2)).card≤3 := by
  classical
  let Z := P.filter (fun q=>q%3=2)
  have dv : (3:ℕ)^Z.card∣∏ p∈P,(p+1) := by
    have h : (∏ p∈Z,(3:ℕ))∣∏ p∈Z,(p+1) :=
      Finset.prod_dvd_prod_of_dvd (s:=Z) (fun _ : ℕ => (3:ℕ)) (fun p => p+1) (fun p hp => Nat.dvd_of_mod_eq_zero (by
        have h := (mem_filter.mp hp).2
        omega))
    rw [Finset.prod_const] at h
    exact h.trans (Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset ..))
  change Z.card≤3
  by_contra! too
  have d9 : (3:ℕ)^2∣2^a+1 := seed_lift odd d3 (by decide)
  have d4 : (3:ℕ)^4∣∏ p∈P,(p+1) := (pow_dvd_pow 3 (by omega)).trans dv
  have both := Nat.mul_dvd_mul (dvd_mul_of_dvd_left d9 244) d4
  exact six_threes_impossible (a:=a) (P:=P) ⟨hP,bal⟩ (by simpa only [←pow_add] using both)

variable (firstRoot : ∀ {r : ℕ}, r.Prime → 258 ≤ r → r%3=2 →
  ∃ q, q.Prime ∧ q%3=2 ∧ 2*r+1 ≤ q ∧ q∣2^r+1)
variable (secondRoot : ∀ {r : ℕ}, r.Prime → 258 ≤ r →
  ∃ t, t.Prime ∧ t%3=1 ∧ t%8=3 ∧ 6*r+1 ≤ t ∧ t∣2^(3*r)+1)
variable (ternaryChild : ∀ {t : ℕ}, t%3=1 → t%8=3 →
  ∃ s, s.Prime ∧ 5 ≤ s ∧ s%3=2 ∧ s∣t+1)
include firstRoot secondRoot ternaryChild in
private theorem contradiction_balance {a r e : ℕ} {P : Finset ℕ}
    (hP : ∀p∈P,p.Prime ∧ 5 ≤ p)
    (bal : (2^a+1)*244*(∏p∈P,(p+1))=2^(a+1)*243*(∏p∈P,p))
    (ha : 262 ≤ a) (odd : Odd a) (rp : r.Prime) (rl : 258 ≤ r) (ee : 0 < e)
    (form : a=3*r^e) (r3 : r%3=2) : False := by
  classical
  have da : r∣a := form ▸ dvd_mul_of_dvd_right (dvd_pow_self r (by omega : e≠0)) 3
  have d3 : 3∣a := form ▸ dvd_mul_right 3 (r^e)
  have d3r : 3*r∣a := form ▸ Nat.mul_dvd_mul_left 3 (dvd_pow_self r (by omega : e≠0))
  obtain ⟨q,qp,q3,ql,qd⟩ := firstRoot rp rl r3
  obtain ⟨t,tp,t3,t8,tl,td⟩ := secondRoot rp rl
  obtain ⟨s,sp,sl,s3,sd⟩ := ternaryChild t3 t8
  have qdA := seed_lift odd da qd
  have tdA := seed_lift odd d3r td
  have hp' : ∀p∈P,p.Prime ∧ p≠2 := fun p hm =>
    ⟨(hP p hm).1,by have := (hP p hm).2; omega⟩
  have hK : ∀ c : ℕ, c.Prime → c∣243 → c∈({3}:Finset ℕ) := prime_dvd_three_pow (e:=5)
  obtain ⟨children,seeds,unique,noseed,_,_,core,nocore⟩ := facts hp' hK bal
  have N {z : ℕ} (hz : z≠3) : z∉({3}:Finset ℕ) := fun m => hz (mem_singleton.mp m)
  have q2 : q≠2 := by omega
  have t2 : t≠2 := by omega
  have s2 : s≠2 := by omega
  have sN := N (by omega : s≠3)
  have qN := N (by omega : q≠3)
  have tN := N (by omega : t≠3)
  have qpP := seeds q qp q2 qN qdA
  have tpP := seeds t tp t2 tN tdA
  have spP := children s sp s2 sN t tpP sd
  have nqs : q≠s := fun h => (noseed q qp q2 qN qdA t tpP) (h.symm ▸ sd)
  have hst := two_mul_le sp s2 tp t2 sd
  have ht : 2 ≤ t := by omega
  have p61 := core 61 (by decide) (by decide) (by decide) (by decide : (61:ℕ)∣244)
  have step {p c : ℕ} (hp : p∈P) (hc : c∈P) (dc : c∣p+1) :
      abund c * weight s t p ≤ weight s t c := by
    refine weight_step s3 (hp' p hp).1 (hp' p hp).2 (hp' c hc).1 (hp' c hc).2
      ht hst dc ?_ ?_ ?_
    · intro he; subst c
      exact unique s sp s2 sN p hp t tpP dc sd
    · intro he; subst c
      exact unique 31 (by decide) (by decide) (by decide) p hp 61 p61 dc (by decide)
    · intro he; subst c
      exact nocore 61 (by decide) (by decide) (by decide) (by decide : (61:ℕ)∣244) p hp dc
  obtain ⟨L,sub,leaf,mass⟩ := master_gen hp' hK (by decide) bal (weight s t)
    (fun p hp => weight_bounds (hp' p hp).1.two_le ht hst)
    (fun _ hp _ hc dc _ _ => step hp hc dc)
  let M := L.filter (fun p=>¬p%3=2)
  let U := L.filter (fun p=>p%3=2)
  have sum_prod : (∏ p∈U,weight s t p)*(∏ p∈M,weight s t p)=∏p∈L,weight s t p :=
    prod_filter_mul_prod_filter_not L (fun p=>p%3=2) _
  have share : M⊆P := (filter_subset _ _).trans sub
  have shape : ∀ p∈M, ∃ j, p+1=2^j := by
    intro p pm
    have eq := Nat.eq_prime_pow_of_unique_prime_dvd (p:=2) (by omega : p+1≠0) (fun {c} cp cd => by
      by_contra! c2
      have c3 := mem_singleton.mp (leaf p (mem_filter.mp pm).1 c cp c2 cd)
      subst c
      exact (mem_filter.mp pm).2 (by omega))
    exact ⟨_,eq⟩
  have sparse := rare_product hP sub rl ql tl s3 q3 nqs qpP spP hst (ternary_cap hP bal odd d3)
  have nonneg {p : ℕ} (hp : p∈P) : 0 ≤ weight s t p :=
    zero_le_one.trans (weight_one (hp' p hp).1.two_le ht hst)
  have negM : 0≤∏ p∈M,weight s t p := prod_nonneg fun _ pm=>nonneg (share pm)
  have negU : 0≤∏ p∈U,weight s t p := prod_nonneg fun _ pu=>nonneg (sub (mem_filter.mp pu).1)
  have bin : (1+1/(2:ℚ)^a)≤257/256 := by
    have low : (256:ℚ)≤2^a := by
      change (2:ℚ)^8≤2^a
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h := one_div_le_one_div_of_le (by norm_num : (0:ℚ)<256) low
    linarith
  have mw7 : weight s t 7=(8/7:ℚ)*(14/13)*(104/102) := by
    have ne : (7:ℕ)≠s := by omega
    norm_num [weight,ne]
  have mw31 : weight s t 31=(64/61:ℚ) := by
    have ne : (31:ℕ)≠s := by omega
    norm_num [weight,ne]
  have mw127 : weight s t 127=(64/63:ℚ) := by
    have ne : (127:ℕ)≠s := by omega
    norm_num [weight,ne,env]
  have mers := mersenne_fixed_cap (M:=M) (β:=weight s t)
    (fun p pm => hP p (share pm)) shape
    (fun p pm => ⟨weight_one (hp' p (share pm)).1.two_le ht hst,
        (weight_bounds (hp' p (share pm)).1.two_le ht hst).2⟩) mw7 mw31 mw127
  change (2:ℚ)≤(1+1/(2:ℚ)^a)*(244/243)*(∏p∈L,weight s t p) at mass
  rw [←sum_prod] at mass
  have h12 := mul_le_mul bin (show (244/243:ℚ)≤244/243 from le_rfl)
    (by norm_num) (by norm_num : (0:ℚ)≤(257/256))
  have h34 := mul_le_mul sparse mers negM
    (by norm_num : (0:ℚ)≤(259/258)*(775/774)*(16/11))
  have h := mul_le_mul h12 h34
    (mul_nonneg negU negM)
    (by norm_num : (0:ℚ)≤(257/256)*(244/243))
  have endNum : (257/256:ℚ)*(244/243)*
       (((259/258)*(775/774)*(16/11))*(((8/7)*(14/13)*(104/102))*(64/61)*(64/63)*(1536/1535))) < 2 := by
    norm_num
  exact (not_lt_of_ge (mass.trans h)) endNum

end OMA.Round19

theorem OMA.Round19.mergedStatement_from_roots
  (firstRoot : ∀ {r : ℕ}, r.Prime → 258 ≤ r → r%3=2 →
    ∃ q, q.Prime ∧ q%3=2 ∧ 2*r+1 ≤ q ∧ q∣2^r+1)
  (secondRoot : ∀ {r : ℕ}, r.Prime → 258 ≤ r →
    ∃ t, t.Prime ∧ t%3=1 ∧ t%8=3 ∧ 6*r+1 ≤ t ∧ t∣2^(3*r)+1)
  (ternaryChild : ∀ {t : ℕ}, t%3=1 → t%8=3 →
    ∃ s, s.Prime ∧ 5 ≤ s ∧ s%3=2 ∧ s∣t+1) : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R1.H2 := by
  classical
  refine ⟨0, ?_⟩
  intro n r e hU hSingle h3 a ha _ _ odd _ rp rl ep form r3 _
  let P := (n.primeFactors.erase 2).filter (fun z=>z∉({3}:Finset ℕ))
  have n0 := hU.2.ne'
  have h3n : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,
    Nat.dvd_of_factorization_pos (by omega : n.factorization 3≠0),n0⟩
  have single (p : ℕ) (pm : p∈n.primeFactors) (p2 : p≠2) (p3 : p≠3) : n.factorization p=1 := by
    have pp := Nat.prime_of_mem_primeFactors pm
    have low := pp.factorization_pos_of_dvd n0 (Nat.dvd_of_mem_primeFactors pm)
    by_contra! no
    exact p3 ((hSingle p).mp ⟨pp,p2,(pp.pow_dvd_iff_le_factorization n0).mpr (by omega)⟩)
  have ok := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one hU h3n (by decide) single
  rw [h3,Nat.factorization_def n Nat.prime_two] at ok
  change (∀p∈P,p.Prime ∧ p≠2) ∧ (2^a+1)*244*(∏p∈P,(p+1))=2^(a+1)*243*(∏p∈P,p) at ok
  have hP (p : ℕ) (pm : p∈P) : p.Prime ∧ 5 ≤ p := by
    obtain ⟨pp,p2⟩ := ok.1 p pm
    refine ⟨pp,?_⟩
    have p3 : p≠3 := fun h => (Finset.mem_filter.mp pm).2 (Finset.mem_singleton.mpr h)
    by_contra! low
    have pe : p=4 := by have := pp.two_le; omega
    exact (by decide : ¬Nat.Prime 4) (pe ▸ pp)
  exact (OMA.Round19.contradiction_balance firstRoot secondRoot ternaryChild hP ok.2 ha odd rp rl ep form r3).elim

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H2_R1.H2 :=
  OMA.Round19.mergedStatement_from_roots OMA.Round19.first_root OMA.Round19.second_root OMA.Round19.ternary_child

