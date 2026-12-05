import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R2

-- uses note #349107
-- uses note #349119

/-! The three cofactors and their primality certificates were identified in desk
notes 349107 and 349119. Binary powers below are verified by folding over the
digits of the exponent. The new order certificates also exclude 17 as a second
source and locate the only possible contribution from the binary seed. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R2_H1_R1
private theorem checked_power (m g e v : ℕ) (P : ZMod m → Prop)
    (checked : (Nat.digits 2 e).reverse.foldl
      (fun (s : ℕ × ℕ) b => (s.1*2+b,(s.2*s.2*g^b)%m)) (0,1) = (e,v)) (at_value : P (v : ZMod m)) :
    P ((g : ZMod m)^e) := by
  let step (s : ℕ × ℕ) (b : ℕ) := (s.1*2+b,(s.2*s.2*g^b)%m)
  have sound (bits : List ℕ) (st : ℕ × ℕ) (hs : (g : ZMod m)^st.1 = (st.2 : ZMod m)) :
      (g : ZMod m)^(bits.foldl step st).1 = ((bits.foldl step st).2 : ZMod m) := by
    induction bits generalizing st with
    | nil => exact hs
    | cons b bs ih =>
      apply ih
      simp only [step,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,pow_add,pow_mul,hs,pow_two]
  have hc := sound (Nat.digits 2 e).reverse (0,1) (by simp)
  change (Nat.digits 2 e).reverse.foldl step (0,1) = (e,v) at checked
  rw [checked] at hc
  exact hc.symm ▸ at_value

private theorem prime_options {n : ℕ} (fs : List ℕ) (prod : fs.prod = n)
    (prime : ∀ f ∈ fs, Nat.Prime f) {p : ℕ} (pp : p.Prime) (dv : p∣n) :
    p ∈ fs := by
  rw [←prod] at dv
  obtain ⟨x,mem,d⟩ := (Prime.dvd_prod_iff pp.prime).mp dv
  have xp := prime x mem
  exact ((Nat.prime_dvd_prime_iff_eq pp xp).mp d) ▸ mem

private theorem seed_class {p d g : ℕ} (hd : 0 < d)
    (order : orderOf (g : ZMod p) = 2*d) (neg : (g : ZMod p)^d+1=0) (a : ℕ) :
    p ∣ g^a+1 ↔ a%(2*d)=d := by
  have finite : IsOfFinOrder (g : ZMod p) := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨2*d,by omega,order ▸ pow_orderOf_eq_one _⟩
  rw [←ZMod.natCast_eq_zero_iff]
  push_cast
  have equiv := @IsOfFinOrder.pow_eq_pow_iff_modEq _ _ (g : ZMod p) a d finite
  rw [order] at equiv
  change ((g : ZMod p)^a+1=0) ↔ a%(2*d)=d
  change ((g : ZMod p)^a=(g : ZMod p)^d ↔ a%(2*d)=d%(2*d)) at equiv
  rw [Nat.mod_eq_of_lt (by omega : d<2*d)] at equiv
  exact (show (g : ZMod p)^a+1=0 ↔ (g : ZMod p)^a=(g : ZMod p)^d by
    constructor
    · intro h; linear_combination h - neg
    · intro h; rw [h]; exact neg).trans equiv

private theorem prime_17 : Nat.Prime 17 := by norm_num

private theorem prime_3833 : Nat.Prime 3833 := by norm_num

private theorem prime_11489 : Nat.Prime 11489 := by norm_num

private theorem prime_17273021 : Nat.Prime 17273021 := by
  apply lucas_primality 17273021 (2 : ZMod 17273021)
  · exact checked_power 17273021 2 17273020 1 (fun x => x = 1) (by decide +kernel) (by decide)
  · intro x px dv
    have good : ∀ y ∈ ([2,2,5,17,101,503]:List ℕ), Nat.Prime y := by
      intro y mem
      simp at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl <;> norm_num
    have opts := prime_options (n:=17273020) [2,2,5,17,101,503] (by decide) good px dv
    simp at opts
    rcases opts with rfl | rfl | rfl | rfl | rfl
    · change (2:ZMod 17273021)^8636510≠1
      exact checked_power 17273021 2 8636510 17273020 (fun x => x ≠ 1) (by decide +kernel) (by decide)
    · change (2:ZMod 17273021)^3454604≠1
      exact checked_power 17273021 2 3454604 7395446 (fun x => x ≠ 1) (by decide +kernel) (by decide)
    · change (2:ZMod 17273021)^1016060≠1
      exact checked_power 17273021 2 1016060 7903576 (fun x => x ≠ 1) (by decide +kernel) (by decide)
    · change (2:ZMod 17273021)^171020≠1
      exact checked_power 17273021 2 171020 7087786 (fun x => x ≠ 1) (by decide +kernel) (by decide)
    · change (2:ZMod 17273021)^34340≠1
      exact checked_power 17273021 2 34340 15852186 (fun x => x ≠ 1) (by decide +kernel) (by decide)

private theorem prime_89455004423659313 : Nat.Prime 89455004423659313 := by
  apply lucas_primality 89455004423659313 (3 : ZMod 89455004423659313)
  · exact checked_power 89455004423659313 3 89455004423659312 1 (fun x => x = 1) (by decide +kernel) (by decide)
  · intro x px dv
    have good : ∀ y ∈ ([2,2,2,2,97,1279,2609,17273021]:List ℕ), Nat.Prime y := by
      intro y mem
      simp at mem
      rcases mem with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_17273021 | norm_num
    have opts := prime_options (n:=89455004423659312) [2,2,2,2,97,1279,2609,17273021] (by decide) good px dv
    simp at opts
    rcases opts with rfl | rfl | rfl | rfl | rfl
    · change (3:ZMod 89455004423659313)^44727502211829656≠1
      exact checked_power 89455004423659313 3 44727502211829656 89455004423659312 (fun x => x ≠ 1) (by decide +kernel) (by decide)
    · change (3:ZMod 89455004423659313)^922216540450096≠1
      exact checked_power 89455004423659313 3 922216540450096 11909115951920229 (fun x => x ≠ 1) (by decide +kernel) (by decide)
    · change (3:ZMod 89455004423659313)^69941363896528≠1
      exact checked_power 89455004423659313 3 69941363896528 31376424272303293 (fun x => x ≠ 1) (by decide +kernel) (by decide)
    · change (3:ZMod 89455004423659313)^34287084869168≠1
      exact checked_power 89455004423659313 3 34287084869168 68836373755902500 (fun x => x ≠ 1) (by decide +kernel) (by decide)
    · change (3:ZMod 89455004423659313)^5178885872≠1
      exact checked_power 89455004423659313 3 5178885872 71597973445021142 (fun x => x ≠ 1) (by decide +kernel) (by decide)

private theorem seed_2_11489 (a : ℕ) : 11489 ∣ 2^a+1 ↔ a%5744=2872 := by
  refine seed_class (p:=11489) (g:=2) (d:=2872) (by decide) ?_ ?_ a
  · apply orderOf_eq_of_pow_and_pow_div_prime (n:=5744) (by decide)
    · exact checked_power 11489 2 5744 1 (fun x => x = 1) (by decide +kernel) (by decide)
    · intro x px dv
      have good : ∀ y ∈ ([2,2,2,2,359]:List ℕ), Nat.Prime y := by
        intro y mem
        simp at mem
        rcases mem with rfl | rfl <;> first | exact prime_17273021 | norm_num
      have opts := prime_options (n:=5744) [2,2,2,2,359] (by decide) good px dv
      simp at opts
      rcases opts with rfl | rfl
      · change (2:ZMod 11489)^2872≠1
        exact checked_power 11489 2 2872 11488 (fun x => x ≠ 1) (by decide +kernel) (by decide)
      · change (2:ZMod 11489)^16≠1
        exact checked_power 11489 2 16 8091 (fun x => x ≠ 1) (by decide +kernel) (by decide)
  · exact checked_power 11489 2 2872 11488 (fun x => x + 1 = 0) (by decide +kernel) (by decide)

private theorem seed_2_3833 (a : ℕ) : 3833 ∣ 2^a+1 ↔ a%958=479 := by
  refine seed_class (p:=3833) (g:=2) (d:=479) (by decide) ?_ ?_ a
  · apply orderOf_eq_of_pow_and_pow_div_prime (n:=958) (by decide)
    · exact checked_power 3833 2 958 1 (fun x => x = 1) (by decide +kernel) (by decide)
    · intro x px dv
      have good : ∀ y ∈ ([2,479]:List ℕ), Nat.Prime y := by
        intro y mem
        simp at mem
        rcases mem with rfl | rfl <;> first | exact prime_17273021 | norm_num
      have opts := prime_options (n:=958) [2,479] (by decide) good px dv
      simp at opts
      rcases opts with rfl | rfl
      · change (2:ZMod 3833)^479≠1
        exact checked_power 3833 2 479 3832 (fun x => x ≠ 1) (by decide +kernel) (by decide)
      · change (2:ZMod 3833)^2≠1
        exact checked_power 3833 2 2 4 (fun x => x ≠ 1) (by decide +kernel) (by decide)
  · exact checked_power 3833 2 479 3832 (fun x => x + 1 = 0) (by decide +kernel) (by decide)

private theorem seed_2_89455004423659313 (a : ℕ) : 89455004423659313 ∣ 2^a+1 ↔ a%44727502211829656=22363751105914828 := by
  refine seed_class (p:=89455004423659313) (g:=2) (d:=22363751105914828) (by decide) ?_ ?_ a
  · apply orderOf_eq_of_pow_and_pow_div_prime (n:=44727502211829656) (by decide)
    · exact checked_power 89455004423659313 2 44727502211829656 1 (fun x => x = 1) (by decide +kernel) (by decide)
    · intro x px dv
      have good : ∀ y ∈ ([2,2,2,97,1279,2609,17273021]:List ℕ), Nat.Prime y := by
        intro y mem
        simp at mem
        rcases mem with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_17273021 | norm_num
      have opts := prime_options (n:=44727502211829656) [2,2,2,97,1279,2609,17273021] (by decide) good px dv
      simp at opts
      rcases opts with rfl | rfl | rfl | rfl | rfl
      · change (2:ZMod 89455004423659313)^22363751105914828≠1
        exact checked_power 89455004423659313 2 22363751105914828 89455004423659312 (fun x => x ≠ 1) (by decide +kernel) (by decide)
      · change (2:ZMod 89455004423659313)^461108270225048≠1
        exact checked_power 89455004423659313 2 461108270225048 43883276092451244 (fun x => x ≠ 1) (by decide +kernel) (by decide)
      · change (2:ZMod 89455004423659313)^34970681948264≠1
        exact checked_power 89455004423659313 2 34970681948264 43027279661452179 (fun x => x ≠ 1) (by decide +kernel) (by decide)
      · change (2:ZMod 89455004423659313)^17143542434584≠1
        exact checked_power 89455004423659313 2 17143542434584 46921131798919038 (fun x => x ≠ 1) (by decide +kernel) (by decide)
      · change (2:ZMod 89455004423659313)^2589442936≠1
        exact checked_power 89455004423659313 2 2589442936 19132570869144068 (fun x => x ≠ 1) (by decide +kernel) (by decide)
  · exact checked_power 89455004423659313 2 22363751105914828 89455004423659312 (fun x => x + 1 = 0) (by decide +kernel) (by decide)

private theorem seed_17_11489 (a : ℕ) : 11489 ∣ 17^a+1 ↔ a%11488=5744 := by
  refine seed_class (p:=11489) (g:=17) (d:=5744) (by decide) ?_ ?_ a
  · apply orderOf_eq_of_pow_and_pow_div_prime (n:=11488) (by decide)
    · exact checked_power 11489 17 11488 1 (fun x => x = 1) (by decide +kernel) (by decide)
    · intro x px dv
      have good : ∀ y ∈ ([2,2,2,2,2,359]:List ℕ), Nat.Prime y := by
        intro y mem
        simp at mem
        rcases mem with rfl | rfl <;> first | exact prime_17273021 | norm_num
      have opts := prime_options (n:=11488) [2,2,2,2,2,359] (by decide) good px dv
      simp at opts
      rcases opts with rfl | rfl
      · change (17:ZMod 11489)^5744≠1
        exact checked_power 11489 17 5744 11488 (fun x => x ≠ 1) (by decide +kernel) (by decide)
      · change (17:ZMod 11489)^32≠1
        exact checked_power 11489 17 32 9465 (fun x => x ≠ 1) (by decide +kernel) (by decide)
  · exact checked_power 11489 17 5744 11488 (fun x => x + 1 = 0) (by decide +kernel) (by decide)

private theorem seed_17_3833 (a : ℕ) : 3833 ∣ 17^a+1 ↔ a%958=479 := by
  refine seed_class (p:=3833) (g:=17) (d:=479) (by decide) ?_ ?_ a
  · apply orderOf_eq_of_pow_and_pow_div_prime (n:=958) (by decide)
    · exact checked_power 3833 17 958 1 (fun x => x = 1) (by decide +kernel) (by decide)
    · intro x px dv
      have good : ∀ y ∈ ([2,479]:List ℕ), Nat.Prime y := by
        intro y mem
        simp at mem
        rcases mem with rfl | rfl <;> first | exact prime_17273021 | norm_num
      have opts := prime_options (n:=958) [2,479] (by decide) good px dv
      simp at opts
      rcases opts with rfl | rfl
      · change (17:ZMod 3833)^479≠1
        exact checked_power 3833 17 479 3832 (fun x => x ≠ 1) (by decide +kernel) (by decide)
      · change (17:ZMod 3833)^2≠1
        exact checked_power 3833 17 2 289 (fun x => x ≠ 1) (by decide +kernel) (by decide)
  · exact checked_power 3833 17 479 3832 (fun x => x + 1 = 0) (by decide +kernel) (by decide)

private theorem seed_17_89455004423659313 (a : ℕ) : 89455004423659313 ∣ 17^a+1 ↔ a%22363751105914828=11181875552957414 := by
  refine seed_class (p:=89455004423659313) (g:=17) (d:=11181875552957414) (by decide) ?_ ?_ a
  · apply orderOf_eq_of_pow_and_pow_div_prime (n:=22363751105914828) (by decide)
    · exact checked_power 89455004423659313 17 22363751105914828 1 (fun x => x = 1) (by decide +kernel) (by decide)
    · intro x px dv
      have good : ∀ y ∈ ([2,2,97,1279,2609,17273021]:List ℕ), Nat.Prime y := by
        intro y mem
        simp at mem
        rcases mem with rfl | rfl | rfl | rfl | rfl <;> first | exact prime_17273021 | norm_num
      have opts := prime_options (n:=22363751105914828) [2,2,97,1279,2609,17273021] (by decide) good px dv
      simp at opts
      rcases opts with rfl | rfl | rfl | rfl | rfl
      · change (17:ZMod 89455004423659313)^11181875552957414≠1
        exact checked_power 89455004423659313 17 11181875552957414 89455004423659312 (fun x => x ≠ 1) (by decide +kernel) (by decide)
      · change (17:ZMod 89455004423659313)^230554135112524≠1
        exact checked_power 89455004423659313 17 230554135112524 7548792268240543 (fun x => x ≠ 1) (by decide +kernel) (by decide)
      · change (17:ZMod 89455004423659313)^17485340974132≠1
        exact checked_power 89455004423659313 17 17485340974132 69229581741943994 (fun x => x ≠ 1) (by decide +kernel) (by decide)
      · change (17:ZMod 89455004423659313)^8571771217292≠1
        exact checked_power 89455004423659313 17 8571771217292 23456845374039741 (fun x => x ≠ 1) (by decide +kernel) (by decide)
      · change (17:ZMod 89455004423659313)^1294721468≠1
        exact checked_power 89455004423659313 17 1294721468 4499636078603854 (fun x => x ≠ 1) (by decide +kernel) (by decide)
  · exact checked_power 89455004423659313 17 11181875552957414 89455004423659312 (fun x => x + 1 = 0) (by decide +kernel) (by decide)

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)

private theorem one_valuation {r b c : ℕ} (pr : r.Prime) (br : b = r * c)
    (hc : c≠0) (small : ¬r ∣ c) : padicValNat r b = 1 := by
  let _ : Fact r.Prime := ⟨pr⟩
  rw [br,padicValNat.mul pr.ne_zero hc,padicValNat.self pr.one_lt,
    padicValNat.eq_zero_of_not_dvd small,Nat.add_zero]

private theorem lift_sup {q r k e c : ℕ} (pr : r.Prime) (odd : r ≠ 2)
    (hk : 0 < k) (eq : e = k*(e/k)) (par : Odd (e/k)) (kr : ¬r∣k)
    (hc : c≠0) (hbase : q^k+1=r*c) (nq : ¬r∣q^k) (large : ¬r∣c) :
    (1+q^e).factorization r = 1+e.factorization r := by
  let _ : Fact r.Prime := ⟨pr⟩
  have d : r ∣ q^k+1 := ⟨c,hbase⟩
  have l := padicValNat.pow_add_pow (p:=r) (x:=q^k) (y:=1) (pr.odd_of_ne_two odd) d nq par
  rw [one_pow,←pow_mul,←eq,one_valuation pr hbase hc large] at l
  have ve : padicValNat r e = padicValNat r (e/k) := by
    conv_lhs => rw [eq,padicValNat.mul hk.ne' par.pos.ne',padicValNat.eq_zero_of_not_dvd kr,zero_add]
  rw [Nat.factorization_def _ pr,Nat.factorization_def _ pr,add_comm 1 (q^e),l,ve]

private theorem another_source {n q r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (pr : r.Prime)
    (r2 : r ≠ 2) (hq : q ∈ n.primeFactors) (even : n.factorization r % 2 = 0)
    (source : (1+q^n.factorization q).factorization r = 1+(n.factorization q).factorization r)
    (ne : ¬Odd ((n.factorization q).factorization r)) :
    ∃ t ∈ n.primeFactors, t ≠ q ∧ Odd ((1+t^n.factorization t).factorization r) := by
  classical
  have no2 : ¬r∣2 := fun h => r2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h)
  have v := congrArg (fun x : Nat => x.factorization r) (prod_eq_two_mul hn)
  change (∏ t ∈ n.primeFactors, (1+t^n.factorization t)).factorization r = (2*n).factorization r at v
  rw [Nat.factorization_prod_apply (fun t _ => by positivity),Nat.factorization_mul (by decide) hn.2.ne',
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd no2,zero_add] at v
  rw [←Finset.sum_erase_add _ _ hq,source] at v
  by_contra! no
  have h := Finset.even_sum (s:=n.primeFactors.erase q)
    (f:=fun t => (1+t^n.factorization t).factorization r)
    (fun t ht => Nat.not_odd_iff_even.mp (no t (mem_of_mem_erase ht) (ne_of_mem_erase ht)))
  rw [Nat.even_iff] at h
  rw [Nat.odd_iff] at ne
  omega

private theorem no_self {r e : ℕ} (pr : r.Prime) (he : 0 < e) :
    ¬r ∣ 1+r^e := by
  have dr : r ∣ r^e := dvd_pow_self r he.ne'
  exact fun h => pr.not_dvd_one ((Nat.dvd_add_left dr).mp h)

private theorem cutoff {r B : ℕ} (pr : r.Prime) (r2 : r ≠ 2) (t : ℕ) (tp : t.Prime)
    (t2 : t ≠ 2) (t3 : t%3=1) (d : r∣t+1)
    (exclude : ∀ k : Fin B, (2*k.val*r-1)%3=1 → 2 ≤ 2*k.val*r-1 →
      ∃ f, 1<f ∧ f<2*k.val*r-1 ∧ f∣2*k.val*r-1) :
    2*B*r-1 ≤ t := by
  have htwo : 2 ∣ t+1 := Nat.dvd_of_mod_eq_zero (by have := Nat.odd_iff.mp (tp.odd_of_ne_two t2); omega)
  obtain ⟨k,hk⟩ := ((Nat.coprime_primes Nat.prime_two pr).mpr r2.symm).mul_dvd_of_dvd_of_dvd htwo d
  have form : 2*k*r-1=t := by rw [mul_right_comm]; omega
  by_cases ld : B ≤ k
  · exact form ▸ Nat.sub_le_sub_right (Nat.mul_le_mul_right r (Nat.mul_le_mul_left 2 ld)) 1
  obtain ⟨f,lo,hi,dv⟩ := exclude ⟨k,by omega⟩ (form ▸ t3) (form ▸ tp.two_le)
  rw [form] at hi dv
  exact ((Nat.not_prime_of_dvd_of_lt dv lo hi) tp).elim

private theorem trace {n q r B : ℕ} {S : Finset ℕ} {E : Prop}
    (hn : Erdos1052.IsUnitaryPerfect n) (sdef : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (simple : ∀ t ∈ n.primeFactors, t ≠ 2 → n.factorization t=1 → t%3=1)
    (par : ∀ t ∈ n.primeFactors, t%3=2 → n.factorization t%2=0)
    (qm : q ∈ S) (rp : r.Prime) (r2 : r ≠ 2) (r3 : r%3=2)
    (vq : (1+q^n.factorization q).factorization r=1+(n.factorization q).factorization r)
    (seed : r∣1+2^n.factorization 2 → E) (no17 : ¬r∣1+17^n.factorization 17)
    (bound : ∀ t, t.Prime → t ≠ 2 → t%3=1 → r∣t+1 → 2*B*r-1 ≤ t) :
    r ∈ S ∧ (Odd ((n.factorization q).factorization r) ∨ E ∨
      ∃ t ∈ n.primeFactors, t ≠ 2 ∧ t ≠ 17 ∧ t ≠ q ∧ t ≠ r ∧
        Odd ((1+t^n.factorization t).factorization r) ∧
        (t ∈ S ∨ (n.factorization t=1 ∧ 2*B*r-1 ≤ t))) := by
  have qf : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨((sdef q).mp qm).1,
    (dvd_pow_self q (by decide : 2 ≠ 0)).trans ((sdef q).mp qm).2.2,hn.2.ne'⟩
  have srcD (t : ℕ) (h : 0 < (1+t^n.factorization t).factorization r) : r ∣ 1+t^n.factorization t := by
    by_contra no
    rw [Nat.factorization_eq_zero_of_not_dvd no] at h
    omega
  have rn : r ∣ n := ((Nat.coprime_primes rp Nat.prime_two).mpr r2).dvd_of_dvd_mul_left
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.dvd_two_mul_of_src hn qf
      (srcD q (by rw [vq]; omega)))
  have rf := Nat.mem_primeFactors.mpr ⟨rp,rn,hn.2.ne'⟩
  have re := par r rf r3
  have rpos := rp.factorization_pos_of_dvd hn.2.ne' rn
  refine ⟨(sdef r).mpr ⟨rp,r2,(rp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩,?_⟩
  by_cases vv : Odd ((n.factorization q).factorization r)
  · exact Or.inl vv
  obtain ⟨t,tf,tq,vo⟩ := another_source hn rp r2 qf re vq vv
  have div := srcD t vo.pos
  by_cases t2 : t=2
  · exact Or.inr (Or.inl (seed (t2 ▸ div)))
  have t17 : t ≠ 17 := fun h => no17 (h ▸ div)
  have tr : t ≠ r := fun h => no_self rp rpos (h ▸ div)
  refine Or.inr (Or.inr ⟨t,tf,t2,t17,tq,tr,vo,?_⟩)
  have tp := Nat.prime_of_mem_primeFactors tf
  by_cases one : n.factorization t=1
  · exact Or.inr ⟨one,bound t tp t2 (simple t tf t2 one) (by simpa only [one,pow_one,Nat.add_comm 1] using div)⟩
  have positive := tp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors tf)
  exact Or.inl ((sdef t).mpr ⟨tp,t2,(tp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)


private theorem period17 {q k e : ℕ} (hk : 0 < k)
    (period : (q : ZMod 17) ^ (2 * k) = 1)
    (unique_residue : ∀ r : Fin (2*k), 1 + (q : ZMod 17)^r.val = 0 → r.val = k)
    (hd : 17 ∣ 1 + q^e) : e % (2*k) = k := by
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have hpow : (q : ZMod 17)^e = (q : ZMod 17)^(e%(2*k)) := by
    conv_lhs => rw [← Nat.mod_add_div e (2*k)]
    rw [pow_add, pow_mul, period, one_pow, mul_one]
  rw [hpow] at hz
  exact unique_residue ⟨_, Nat.mod_lt _ (by omega)⟩ hz

private theorem small_composite {B r : ℕ} (fs : List ℕ)
    (ok : ∀ k : Fin B, (2*k.val*r-1)%3=1 → 2 ≤ 2*k.val*r-1 →
      1 < fs[k.val]?.getD 0 ∧ fs[k.val]?.getD 0 < 2*k.val*r-1 ∧ (2*k.val*r-1)%(fs[k.val]?.getD 0)=0) :
    ∀ k : Fin B, (2*k.val*r-1)%3=1 → 2 ≤ 2*k.val*r-1 →
      ∃ f, 1<f ∧ f<2*k.val*r-1 ∧ f∣2*k.val*r-1 := by
  intro k m lo
  obtain ⟨a,b,c⟩ := ok k m lo
  exact ⟨_,a,b,Nat.dvd_of_mod_eq_zero c⟩

theorem source_5 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (sdef : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (simple : ∀ t ∈ n.primeFactors, t ≠ 2 → n.factorization t=1 → t%3=1)
    (par : ∀ t ∈ n.primeFactors, t%3=2 → n.factorization t%2=0)
    (ha : padicValNat 2 n % 8 = 4) (e17 : n.factorization 17 % 8 = 4)
    (qm : 5 ∈ S) (div : 17 ∣ 1+5^n.factorization 5) :
    n.factorization 5 % 16 = 8 ∧ 11489 ∈ S ∧
    (1+5^n.factorization 5).factorization 17 = 1+(n.factorization 5).factorization 17 ∧
    (1+5^n.factorization 5).factorization 11489 = 1+(n.factorization 5).factorization 11489 ∧
    (Odd ((n.factorization 5).factorization 11489) ∨ (∃ t ∈ n.primeFactors, t ≠ 2 ∧ t ≠ 17 ∧ t ≠ 5 ∧ t ≠ 11489 ∧
        Odd ((1+t^n.factorization t).factorization 11489) ∧
        (t ∈ S ∨ (n.factorization t=1 ∧ 114889 ≤ t)))) := by
  have res : n.factorization 5 % 16 = 8 :=
    period17 (k:=8) (by decide) (by decide) (by decide) div
  have eq : n.factorization 5=8*(n.factorization 5/8) := by omega
  have parQ : Odd (n.factorization 5/8) := ⟨n.factorization 5/16,by omega⟩
  have v1 := lift_sup (q:=5) (r:=17) (k:=8) (c:=22978) prime_17 (by decide)
    (by decide) eq parQ (by decide) (by decide) (by decide) (by decide) (by decide)
  have v2 := lift_sup (q:=5) (r:=11489) (k:=8) (c:=34) prime_11489 (by decide)
    (by decide) eq parQ (by decide) (by decide) (by decide) (by decide) (by decide)
  have seed (h : 11489∣1+2^n.factorization 2) : False := by
    rw [Nat.factorization_def n Nat.prime_two,add_comm] at h
    have ar := (seed_2_11489 _).mp h
    omega
  have no17 (h : 11489∣1+17^n.factorization 17) : False := by
    rw [add_comm] at h
    have ar := (seed_17_11489 _).mp h
    omega
  have bounds := cutoff (r:=11489) (B:=5) prime_11489 (by decide)
  have cut := small_composite (r:=11489) (B:=5) [0,0,5,0,0] (by decide +kernel)
  obtain ⟨mem,alt⟩ := trace (r:=11489) (B:=5) hn sdef simple par qm prime_11489 (by decide)
    (by decide) v2 seed no17 (fun t tp ne mod dvd => bounds t tp ne mod dvd cut)
  refine ⟨res,mem,v1,v2,?_⟩
  exact alt.imp_right (fun h => h.elim False.elim id)

theorem source_19 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (sdef : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (simple : ∀ t ∈ n.primeFactors, t ≠ 2 → n.factorization t=1 → t%3=1)
    (par : ∀ t ∈ n.primeFactors, t%3=2 → n.factorization t%2=0)
    (ha : padicValNat 2 n % 8 = 4) (e17 : n.factorization 17 % 8 = 4)
    (qm : 19 ∈ S) (div : 17 ∣ 1+19^n.factorization 19) :
    n.factorization 19 % 8 = 4 ∧ 3833 ∈ S ∧
    (1+19^n.factorization 19).factorization 17 = 1+(n.factorization 19).factorization 17 ∧
    (1+19^n.factorization 19).factorization 3833 = 1+(n.factorization 19).factorization 3833 ∧
    (Odd ((n.factorization 19).factorization 3833) ∨ (∃ t ∈ n.primeFactors, t ≠ 2 ∧ t ≠ 17 ∧ t ≠ 19 ∧ t ≠ 3833 ∧
        Odd ((1+t^n.factorization t).factorization 3833) ∧
        (t ∈ S ∨ (n.factorization t=1 ∧ 15331 ≤ t)))) := by
  have res : n.factorization 19 % 8 = 4 :=
    period17 (k:=4) (by decide) (by decide) (by decide) div
  have eq : n.factorization 19=4*(n.factorization 19/4) := by omega
  have parQ : Odd (n.factorization 19/4) := ⟨n.factorization 19/8,by omega⟩
  have v1 := lift_sup (q:=19) (r:=17) (k:=4) (c:=7666) prime_17 (by decide)
    (by decide) eq parQ (by decide) (by decide) (by decide) (by decide) (by decide)
  have v2 := lift_sup (q:=19) (r:=3833) (k:=4) (c:=34) prime_3833 (by decide)
    (by decide) eq parQ (by decide) (by decide) (by decide) (by decide) (by decide)
  have seed (h : 3833∣1+2^n.factorization 2) : False := by
    rw [Nat.factorization_def n Nat.prime_two,add_comm] at h
    have ar := (seed_2_3833 _).mp h
    omega
  have no17 (h : 3833∣1+17^n.factorization 17) : False := by
    rw [add_comm] at h
    have ar := (seed_17_3833 _).mp h
    omega
  have bounds := cutoff (r:=3833) (B:=2) prime_3833 (by decide)
  have cut := small_composite (r:=3833) (B:=2) [0,0] (by decide +kernel)
  obtain ⟨mem,alt⟩ := trace (r:=3833) (B:=2) hn sdef simple par qm prime_3833 (by decide)
    (by decide) v2 seed no17 (fun t tp ne mod dvd => bounds t tp ne mod dvd cut)
  refine ⟨res,mem,v1,v2,?_⟩
  exact alt.imp_right (fun h => h.elim False.elim id)

theorem source_41761 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (sdef : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (simple : ∀ t ∈ n.primeFactors, t ≠ 2 → n.factorization t=1 → t%3=1)
    (par : ∀ t ∈ n.primeFactors, t%3=2 → n.factorization t%2=0)
    (_ha : padicValNat 2 n % 8 = 4) (e17 : n.factorization 17 % 8 = 4)
    (qm : 41761 ∈ S) (div : 17 ∣ 1+41761^n.factorization 41761) :
    n.factorization 41761 % 8 = 4 ∧ 89455004423659313 ∈ S ∧
    (1+41761^n.factorization 41761).factorization 17 = 1+(n.factorization 41761).factorization 17 ∧
    (1+41761^n.factorization 41761).factorization 89455004423659313 = 1+(n.factorization 41761).factorization 89455004423659313 ∧
    (Odd ((n.factorization 41761).factorization 89455004423659313) ∨ padicValNat 2 n % 44727502211829656 = 22363751105914828 ∨ (∃ t ∈ n.primeFactors, t ≠ 2 ∧ t ≠ 17 ∧ t ≠ 41761 ∧ t ≠ 89455004423659313 ∧
        Odd ((1+t^n.factorization t).factorization 89455004423659313) ∧
        (t ∈ S ∨ (n.factorization t=1 ∧ 7872040389282019543 ≤ t)))) := by
  have res : n.factorization 41761 % 8 = 4 :=
    period17 (k:=4) (by decide) (by decide) (by decide) div
  have eq : n.factorization 41761=4*(n.factorization 41761/4) := by omega
  have parQ : Odd (n.factorization 41761/4) := ⟨n.factorization 41761/8,by omega⟩
  have v1 := lift_sup (q:=41761) (r:=17) (k:=4) (c:=178910008847318626) prime_17 (by decide)
    (by decide) eq parQ (by decide) (by decide) (by decide) (by decide) (by decide)
  have v2 := lift_sup (q:=41761) (r:=89455004423659313) (k:=4) (c:=34) prime_89455004423659313 (by decide)
    (by decide) eq parQ (by decide) (by decide) (by decide) (by decide) (by decide)
  have seed (h : 89455004423659313∣1+2^n.factorization 2) : (padicValNat 2 n % 44727502211829656 = 22363751105914828) := by
    rw [Nat.factorization_def n Nat.prime_two,add_comm] at h
    have ar := (seed_2_89455004423659313 _).mp h
    exact ar
  have no17 (h : 89455004423659313∣1+17^n.factorization 17) : False := by
    rw [add_comm] at h
    have ar := (seed_17_89455004423659313 _).mp h
    omega
  have bounds := cutoff (r:=89455004423659313) (B:=44) prime_89455004423659313 (by decide)
  have cut := small_composite (r:=89455004423659313) (B:=44) [0,0,13,0,0,7,0,0,498551,0,0,5,0,0,354432773,0,0,41761,0,0,1627111,0,0,29,0,0,5,0,0,317,0,0,1464959663,0,0,305180471,0,0,11,0,0,5,0,0] (by decide +kernel)
  obtain ⟨mem,alt⟩ := trace (r:=89455004423659313) (B:=44) hn sdef simple par qm prime_89455004423659313 (by decide)
    (by decide) v2 seed no17 (fun t tp ne mod dvd => bounds t tp ne mod dvd cut)
  refine ⟨res,mem,v1,v2,?_⟩
  exact alt



/-- Bound the binary exponent when 5 supplies 17. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ 3 ∣ n → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    (¬ 17 ∣ padicValNat 2 n) →
    (¬ ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 17 ∧ n.factorization q = 1 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    (∃ q ∈ S, q ≠ 17 ∧ n.factorization q % 16 ≠ 0 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    n.factorization 17 % 8 = 4 → 41761 ∈ n.primeFactors →
    5 ∈ S →
    n.factorization 5 % 16 = 8 → 11489 ∈ S →
    (1+5^n.factorization 5).factorization 17 = 1+(n.factorization 5).factorization 17 →
    (1+5^n.factorization 5).factorization 11489 = 1+(n.factorization 5).factorization 11489 →
    (Odd ((n.factorization 5).factorization 11489) ∨ (∃ t ∈ n.primeFactors, t ≠ 2 ∧ t ≠ 17 ∧ t ≠ 5 ∧ t ≠ 11489 ∧
        Odd ((1+t^n.factorization t).factorization 11489) ∧
        (t ∈ S ∨ (n.factorization t=1 ∧ 114889 ≤ t)))) →
    padicValNat 2 n ≤ A

/-- Bound the binary exponent when 19 supplies 17. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ 3 ∣ n → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    (¬ 17 ∣ padicValNat 2 n) →
    (¬ ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 17 ∧ n.factorization q = 1 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    (∃ q ∈ S, q ≠ 17 ∧ n.factorization q % 16 ≠ 0 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    n.factorization 17 % 8 = 4 → 41761 ∈ n.primeFactors →
    19 ∈ S →
    n.factorization 19 % 8 = 4 → 3833 ∈ S →
    (1+19^n.factorization 19).factorization 17 = 1+(n.factorization 19).factorization 17 →
    (1+19^n.factorization 19).factorization 3833 = 1+(n.factorization 19).factorization 3833 →
    (Odd ((n.factorization 19).factorization 3833) ∨ (∃ t ∈ n.primeFactors, t ≠ 2 ∧ t ≠ 17 ∧ t ≠ 19 ∧ t ≠ 3833 ∧
        Odd ((1+t^n.factorization t).factorization 3833) ∧
        (t ∈ S ∨ (n.factorization t=1 ∧ 15331 ≤ t)))) →
    padicValNat 2 n ≤ A

/-- Bound the binary exponent when 41761 supplies 17. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ 3 ∣ n → 125 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 8 = 4 → 17 ∈ S →
    (¬ 17 ∣ padicValNat 2 n) →
    (¬ ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ 17 ∧ n.factorization q = 1 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    (∃ q ∈ S, q ≠ 17 ∧ n.factorization q % 16 ≠ 0 ∧
      Odd ((1 + q ^ n.factorization q).factorization 17)) →
    n.factorization 17 % 8 = 4 → 41761 ∈ n.primeFactors →
    41761 ∈ S →
    n.factorization 41761 % 8 = 4 → 89455004423659313 ∈ S →
    (1+41761^n.factorization 41761).factorization 17 = 1+(n.factorization 41761).factorization 17 →
    (1+41761^n.factorization 41761).factorization 89455004423659313 = 1+(n.factorization 41761).factorization 89455004423659313 →
    (Odd ((n.factorization 41761).factorization 89455004423659313) ∨ padicValNat 2 n % 44727502211829656 = 22363751105914828 ∨ (∃ t ∈ n.primeFactors, t ≠ 2 ∧ t ≠ 17 ∧ t ≠ 41761 ∧ t ≠ 89455004423659313 ∧
        Odd ((1+t^n.factorization t).factorization 89455004423659313) ∧
        (t ∈ S ∨ (n.factorization t=1 ∧ 7872040389282019543 ≤ t)))) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R2.H1 := by

  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max A (max B C),?_⟩
  intro n hn S sdef card admiss three even lower simple par seed odd paired ha ms not17 noSimple rep e17 fp belongs supplier
  obtain ⟨q,qm,choice,div,_⟩ := supplier
  rcases choice with rfl | rfl | rfl
  · obtain ⟨eq,mem,v17,vr,alt⟩ := source_5 hn sdef simple par ha e17 qm div
    exact (hA n hn S sdef three lower simple par seed odd paired ha ms not17 noSimple rep e17 fp qm eq mem v17 vr alt).trans (le_max_left _ _)
  · obtain ⟨eq,mem,v17,vr,alt⟩ := source_19 hn sdef simple par ha e17 qm div
    exact (hB n hn S sdef three lower simple par seed odd paired ha ms not17 noSimple rep e17 fp qm eq mem v17 vr alt).trans ((le_max_left _ _).trans (le_max_right _ _))
  · obtain ⟨eq,mem,v17,vr,alt⟩ := source_41761 hn sdef simple par ha e17 qm div
    exact (hC n hn S sdef three lower simple par seed odd paired ha ms not17 noSimple rep e17 fp qm eq mem v17 vr alt).trans ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R2_H1_R1
