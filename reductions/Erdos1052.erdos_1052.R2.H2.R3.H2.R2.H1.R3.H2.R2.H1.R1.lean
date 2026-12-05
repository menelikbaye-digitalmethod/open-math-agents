import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R3_H2_R2
import Mathlib

/-! A finite-depth sieve for the odd prime divisors of shifted primes. The balance and valuation estimates are from the reductions of ubuwaits and tsik2011-dev. goncalomsdias identified the unique supplier on this desk. -/
-- uses note #344718
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R3_H2_R2_H1_R1
open Finset
open scoped BigOperators Classical

lemma demands {c : ℕ} {S : Finset ℕ} {d : ℕ → ℕ} (c0 : c≠0)
    (pr : ∀s∈S,s.Prime) (out : ∀s∈S,¬s∣c) (pos : ∀s∈S,d s≠0)
    (div : (∏s∈S,d s)∣c*∏s∈S,s) :
    (∀x∈S,∀p,p.Prime → p∣d x → p∣c ∨ p∈S) ∧
    (∀x∈S,∀p∈S,¬p*p∣d x) ∧
    (c.primeFactors.biUnion (fun p => S.filter (fun x => p∣d x))).card ≤
      ∑p∈c.primeFactors,c.factorization p := by
  classical
  have nz := prod_ne_zero_iff.mpr (fun s hs => (pr s hs).ne_zero)
  have all (x : ℕ) (hx : x∈S) := (dvd_prod_of_mem d hx).trans div
  refine ⟨?_,?_,?_⟩
  · intro x hx p pp dv
    rcases pp.dvd_mul.mp (dv.trans (all x hx)) with h|h
    · exact Or.inl h
    · obtain ⟨s,hs,sd⟩ := (pp.prime.dvd_finsetProd_iff id).mp h
      exact Or.inr (((Nat.prime_dvd_prime_iff_eq pp (pr s hs)).mp sd) ▸ hs)
  · intro x hx p hp twice
    have pp := pr p hp
    have count : (∏s∈S,s).factorization p=1 := by
      rw [Nat.factorization_prod_apply (fun s hs => (pr s hs).ne_zero)]
      calc (∑s∈S,s.factorization p) = ∑s∈S,if s=p then 1 else 0 := sum_congr rfl
             (fun s hs => by rw [(pr s hs).factorization]; simp [Finsupp.single_apply])
           _ = 1 := by simp [hp]
    have t : p^2 ∣ c*∏s∈S,s := by simpa [pow_two] using twice.trans (all x hx)
    have val := (pp.pow_dvd_iff_le_factorization (mul_ne_zero c0 nz)).mp t
    rw [Nat.factorization_mul c0 nz,Finsupp.add_apply,count,Nat.factorization_eq_zero_of_not_dvd (out p hp)] at val
    omega
  · apply card_biUnion_le.trans
    apply sum_le_sum
    intro p hp
    have pc := Nat.dvd_of_mem_primeFactors hp
    have ns : p∉S := fun h => out p h pc
    simpa [ns] using OMA.R_Erdos1052_erdos_1052_R2_H2_R3.demand_budget c0 pr pos div
      (Nat.prime_of_mem_primeFactors hp)

lemma unary_coprime {x y v : ℕ} (xp : x.Prime) (hy : 1<y) (vpos : 0<v)
    (eq : 2^v*y=1+x) : Nat.Coprime (2^v-1) (y-1) := by
  let g := Nat.gcd (2^v-1) (y-1)
  have ha : g∣2^v-1 := Nat.gcd_dvd_left _ _
  have hb : g∣y-1 := Nat.gcd_dvd_right _ _
  have id : (2^v-1)*y+(y-1)=x := by
    rw [Nat.sub_mul,one_mul]
    have h := Nat.le_mul_of_pos_left y (pow_pos (by decide : 0<2) v)
    omega
  have div := id ▸ dvd_add (ha.mul_right y) hb
  have vv := Nat.one_lt_pow vpos.ne' (by decide : 1<2)
  have sz := Nat.le_of_dvd (by omega : 0<2^v-1) ha
  have lo := Nat.mul_le_mul_left (2^v) hy
  have lt : g<x := by omega
  exact (Nat.dvd_prime xp).mp div |>.resolve_right lt.ne

lemma backward_residue {x y v : ℕ} (xp : x.Prime) (xl : 3<x)
    (y3 : y%3=1) (eq : 2^v*y=1+x) : x%3=1 ∧ Odd v := by
  have xy := congrArg (fun n : ℕ => n%3) eq
  change (2^v*y)%3=(1+x)%3 at xy
  rw [Nat.mul_mod,y3,mul_one,Nat.mod_mod] at xy
  have nd : ¬3∣x := fun h => (by omega : x≠3) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three xp).mp h).symm
  have evenPow (j : ℕ) : (2^(2*j):ℕ)%3=1 := by
    rw [pow_mul,Nat.pow_mod]
    norm_num
  have oddv : Odd v := by
    by_contra h
    obtain ⟨j,hj⟩ := Nat.not_odd_iff_even.mp h
    rw [show v=2*j by omega,evenPow] at xy
    omega
  obtain ⟨j,hj⟩ := oddv
  rw [hj,pow_succ,Nat.mul_mod,evenPow] at xy
  exact ⟨by omega,⟨j,hj⟩⟩
lemma test_mem {p : ℕ → Prop} {S : Finset ℕ} {x : ℕ} :
    x∈@Finset.filter ℕ p (fun _ => Classical.propDecidable _) S ↔ x∈S ∧ p x :=
  @Finset.mem_filter ℕ p (fun _ => Classical.propDecidable _) S x

lemma charge_to_child {A B : Finset ℕ} {E : ℕ → ℕ → Prop}
    (witness : ∀x∈A,∃y∈B,E x y) (unique : ∀x∈A,∀z∈A,∀y∈B,E x y → E z y → x=z) :
    A.card≤B.card := by
  classical
  let f := fun x => if h : x∈A then (witness x h).choose else 0
  have good (x : ℕ) (h : x∈A) : f x∈B ∧ E x (f x) := by
    simpa [f,h] using (witness x h).choose_spec
  apply card_le_card_of_injOn (f:=f) (fun x h => (good x h).1)
  intro x hx z hz eq
  exact unique x hx z hz (f x) (good x hx).1 (good x hx).2 (eq ▸ (good z hz).2)

/-- A child has at most one parent. Moving the boundary out by one generation therefore
costs at most one more copy of the original exceptional set, even at a fork. -/
lemma depth_sieve (S D : Finset ℕ) (C : ℕ → Finset ℕ) (P : ℕ → Prop)
    (safe : ∀x∈S,x∉D → P x ∧ C x ⊆ S)
    (unique : ∀x∈S,∀z∈S,∀y∈S,y∈C x → y∈C z → x=z) :
    let G : ℕ → ℕ → Prop := Nat.rec (motive:=fun _ => ℕ → Prop) P (fun _ prev x => P x ∧ ∀s∈C x,prev s)
    ∀k : ℕ, (@Finset.filter ℕ (fun x => ¬G k x) (fun _ => Classical.propDecidable _) S).card ≤ (k+1)*D.card := by
  classical
  intro G k
  induction k with
  | zero =>
    simpa only [Nat.zero_add,one_mul] using (card_le_card (show @Finset.filter ℕ (fun x => ¬G 0 x) (fun _ => Classical.propDecidable _) S ⊆ D from by
      intro x hx
      by_contra out
      exact (test_mem.mp hx).2 (safe x (test_mem.mp hx).1 out).1))
  | succ k ih =>
    let A := @Finset.filter ℕ (fun x => ¬G (k+1) x) (fun _ => Classical.propDecidable _) S
    let B := @Finset.filter ℕ (fun x => ¬G k x) (fun _ => Classical.propDecidable _) S
    have small : (A \ D).card≤B.card := by
      apply charge_to_child (E:=fun x y => y∈C x)
      · intro x hx
        obtain ⟨ha,hd⟩ := mem_sdiff.mp hx
        obtain ⟨xs,fail⟩ := test_mem.mp ha
        obtain ⟨px,sub⟩ := safe x xs hd
        by_contra! all
        exact fail ⟨px,fun y yc => by
          by_contra bad
          exact all y (test_mem.mpr ⟨sub yc,bad⟩) yc⟩
      · intro x hx z hz y hy
        exact unique x (test_mem.mp (mem_sdiff.mp hx).1).1 z (test_mem.mp (mem_sdiff.mp hz).1).1
          y (test_mem.mp hy).1
    have cover : A ⊆ D ∪ (A \ D) := fun x hx => by
      by_cases hd : x∈D
      · exact mem_union_left _ hd
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,hd⟩)
    calc
      A.card ≤ D.card+(A \ D).card := (card_le_card cover).trans (card_union_le _ _)
      _ ≤ D.card+(k+1)*D.card := Nat.add_le_add_left (small.trans ih) _
      _ = (k+1+1)*D.card := by ring

/-- Uniformly over balanced supports, only linearly many roots can fail a fixed-depth arithmetic sieve. -/
lemma sieve {c : ℕ} (S : Finset ℕ) (h : ℕ) (h3 : 3≤h) (c0 : c≠0)
    (pr : ∀x∈S,x.Prime) (out : ∀x∈S,¬x∣c)
    (odiv : (∏x∈S,ordCompl[2] (1+x))∣c*∏x∈S,x) :
    let d := fun x : ℕ => ordCompl[2] (1+x)
    let P := fun x : ℕ => x.Prime ∧ h < x ∧ x%3=1 ∧ Squarefree (d x)
    let G : ℕ → ℕ → Prop := Nat.rec (motive:=fun _ => ℕ → Prop) P (fun _ prev x => P x ∧ ∀s∈(d x).primeFactors,prev s)
    ∀k : ℕ, (@Finset.filter ℕ (fun x => ¬G k x) (fun _ => Classical.propDecidable _) S).card ≤
      (k+1)*(h+1+(c.factorization 3+1)+(∑p∈c.primeFactors,c.factorization p)) := by
  classical
  intro d P G
  let core := c.primeFactors.biUnion (fun p => S.filter (fun x => p∣d x))
  let three := S.filter (fun x => 3∣d x)
  let D := (range (h+1) ∪ three) ∪ core
  have pos (x : ℕ) : d x≠0 := (Nat.ordCompl_pos 2 (by omega : 1+x≠0)).ne'
  obtain ⟨supply,single,invoice⟩ := demands (d:=d) c0 pr out (fun x _ => pos x) odiv
  have cost (p : ℕ) (pp : p.Prime) := OMA.R_Erdos1052_erdos_1052_R2_H2_R3.demand_budget
    c0 pr (fun x _ => pos x) odiv pp
  have tc : three.card≤c.factorization 3+1 := by
    have z := cost 3 Nat.prime_three
    dsimp only [three]
    split_ifs at z <;> omega
  have cap : D.card≤h+1+(c.factorization 3+1)+(∑p∈c.primeFactors,c.factorization p) := by
    apply (card_union_le _ _).trans
    apply Nat.add_le_add _ invoice
    exact (card_union_le _ _).trans (by simpa using Nat.add_le_add_left tc (h+1))
  have safe (x : ℕ) (xs : x∈S) (nd : x∉D) : P x ∧ (d x).primeFactors ⊆ S := by
    have large : h < x := by
      by_contra! le
      exact nd (mem_union_left _ (mem_union_left _ (mem_range.mpr (by omega))))
    have no3 : ¬3∣d x := fun h => nd (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨xs,h⟩)))
    have xc : x%3=1 := by
      have nd0 : ¬3∣x := fun dv => (by omega : x≠3) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (pr x xs)).mp dv).symm
      have nd1 : ¬3∣1+x := by
        intro dv
        have eq := Nat.ordProj_mul_ordCompl_eq_self (1+x) 2
        rw [←eq] at dv
        exact no3 ((Nat.prime_three.dvd_mul.mp dv).resolve_left (fun h =>
          (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow h)))
      omega
    have sub : (d x).primeFactors ⊆ S := by
      intro y hy
      have yp := Nat.prime_of_mem_primeFactors hy
      have yd := Nat.dvd_of_mem_primeFactors hy
      rcases supply x xs y yp yd with yc|ys
      · exact (nd (mem_union_right _ (mem_biUnion.mpr ⟨y,yp.mem_primeFactors yc c0,mem_filter.mpr ⟨xs,yd⟩⟩))).elim
      · exact ys
    refine ⟨⟨pr x xs,large,xc,Nat.squarefree_iff_prime_squarefree.mpr ?_⟩,sub⟩
    intro y yp twice
    have yd : y∣d x := (dvd_mul_right y y).trans twice
    exact single x xs y (sub (yp.mem_primeFactors yd (pos x))) twice
  have unique (x : ℕ) (xs : x∈S) (z : ℕ) (zs : z∈S) (y : ℕ) (ys : y∈S)
      (yx : y∈(d x).primeFactors) (yz : y∈(d z).primeFactors) : x=z := by
    have k := cost y (pr y ys)
    rw [Nat.factorization_eq_zero_of_not_dvd (out y ys),if_pos ys,zero_add] at k
    exact card_le_one.mp k x (mem_filter.mpr ⟨xs,Nat.dvd_of_mem_primeFactors yx⟩)
      z (mem_filter.mpr ⟨zs,Nat.dvd_of_mem_primeFactors yz⟩)
  intro k
  exact (depth_sieve S D (fun x => (d x).primeFactors) P safe unique k).trans (Nat.mul_le_mul_left _ cap)

lemma residue_product (n : ℕ) (nz : n≠0) (all : ∀p∈n.primeFactors,p%3=1) : n%3=1 := by
  induction n using Nat.recOnMul with
  | zero => contradiction
  | one => decide
  | prime p pp => exact all p (pp.mem_primeFactors dvd_rfl pp.ne_zero)
  | mul a b ha hb =>
    have a0 : a≠0 := left_ne_zero_of_mul nz
    have b0 : b≠0 := right_ne_zero_of_mul nz
    have pass {x} (dv : x∣a*b) (p : ℕ) (hm : p∈x.primeFactors) : p%3=1 :=
      all p ((Nat.prime_of_mem_primeFactors hm).mem_primeFactors ((Nat.dvd_of_mem_primeFactors hm).trans dv) nz)
    rw [Nat.mul_mod,ha a0 (pass (dvd_mul_right a b)),hb b0 (pass (dvd_mul_left b a))]

lemma head_ok (P : ℕ → Prop) (C : ℕ → Finset ℕ) (k x : ℕ) :
    (Nat.rec (motive:=fun _ => ℕ → Prop) P (fun _ (prev : ℕ → Prop) (r : ℕ) => P r ∧ ∀s∈C r,prev s) k) x → P x := by
  cases k with
  | zero => exact id
  | succ k => exact And.left

/-- The lower shift has exactly one or three powers of two once its children pass the residue sieve. -/
lemma two_steps {r q : ℕ} (rp : r.Prime) (qp : q.Prime) (lr : 17≤r) (rc : r%3=1)
    (low : ¬32∣1+r) (high : 32∣1+q) (donor : ordCompl[2] (1+q)=r)
    (kids : ∀s∈(ordCompl[2] (1+r)).primeFactors,s%3=1) :
    let t := ordCompl[2] (1+r)
    let v := (1+q).factorization 2
    1<t ∧ Odd t ∧ t%3=1 ∧
      ((1+r=2*t ∧ Nat.Coprime (2-1) (t-1)) ∨ (1+r=8*t ∧ Nat.Coprime (8-1) (t-1))) ∧
      Odd v ∧ 5≤v ∧ 1+q=2^v*r ∧ Nat.Coprime (2^v-1) (r-1) := by
  intro t v
  let k := (1+r).factorization 2
  have t0 : t≠0 := (Nat.ordCompl_pos 2 (by omega : 1+r≠0)).ne'
  have t3 : t%3=1 := residue_product t t0 kids
  have kfact : 2^k*t=1+r := Nat.ordProj_mul_ordCompl_eq_self _ _
  have below : k<5 := by
    by_contra! big
    exact low ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr big)
  have ko := (backward_residue rp (by omega) t3 kfact).2
  have kcases : k=1 ∨ k=3 := by obtain ⟨i,hi⟩ := ko; omega
  have tBig : 1<t := by rcases kcases with ek|ek <;> rw [ek] at kfact <;> norm_num at kfact <;> omega
  have tot : Odd t := Nat.not_even_iff_odd.mp (fun he => Nat.not_dvd_ordCompl Nat.prime_two
    (by omega : 1+r≠0) (even_iff_two_dvd.mp he))
  have vc : 5≤v := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp high
  have qfact : 2^v*r=1+q := donor ▸ Nat.ordProj_mul_ordCompl_eq_self (1+q) 2
  have q3 : 3<q := by
    have h := Nat.le_of_dvd (by omega : 0<1+q) high
    omega
  have vo := (backward_residue qp q3 rc qfact).2
  refine ⟨tBig,tot,t3,?_,vo,vc,qfact.symm,unary_coprime qp (by omega) (by omega) qfact⟩
  have kop : 0<k := by omega
  have cop := unary_coprime rp tBig kop kfact
  rcases kcases with ek|ek
  · exact Or.inl (by rw [ek] at kfact cop; norm_num at kfact cop ⊢; exact kfact.symm)
  · exact Or.inr (by rw [ek] at kfact cop; exact ⟨kfact.symm,cop⟩)

/-- Direct consequence for every balanced support, without any donor assumption. -/
lemma even_valuation {c : ℕ} (S : Finset ℕ) (c0 : c≠0) (pr : ∀x∈S,x.Prime)
    (out : ∀x∈S,¬x∣c) (odiv : (∏x∈S,ordCompl[2] (1+x))∣c*∏x∈S,x) :
    (S.filter (fun x => Even ((1+x).factorization 2))).card ≤
      2*(4+(c.factorization 3+1)+(∑p∈c.primeFactors,c.factorization p)) := by
  classical
  let d := fun x : ℕ => ordCompl[2] (1+x)
  let P := fun x : ℕ => x.Prime ∧ 3 < x ∧ x%3=1 ∧ Squarefree (d x)
  let G : ℕ → ℕ → Prop := Nat.rec (motive:=fun _ => ℕ → Prop) P (fun _ prev x => P x ∧ ∀s∈(d x).primeFactors,prev s)
  have sub : S.filter (fun x => Even ((1+x).factorization 2)) ⊆
      @Finset.filter ℕ (fun x => ¬G 1 x) (fun _ => Classical.propDecidable _) S := by
    intro x hx
    obtain ⟨xs,ev⟩ := mem_filter.mp hx
    apply test_mem.mpr
    refine ⟨xs,?_⟩
    intro ok
    have xc : d x%3=1 := residue_product _ (Nat.ordCompl_pos 2 (by omega : 1+x≠0)).ne'
      (fun s hs => (ok.2 s hs).2.2.1)
    have oddv := (backward_residue (pr x xs) ok.1.2.1 xc (Nat.ordProj_mul_ordCompl_eq_self (1+x) 2)).2
    exact Nat.not_odd_iff_even.mpr ev oddv
  exact (card_le_card sub).trans (sieve S 3 le_rfl c0 pr out odiv 1)

lemma fixed {c : ℕ} (S : Finset ℕ) (h : ℕ) (hh : max c 17≤h) (c0 : c≠0)
    (pr : ∀x∈S,x.Prime) (out : ∀x∈S,¬x∣c)
    (odiv : (∏x∈S,ordCompl[2] (1+x))∣c*∏x∈S,x) :
    let d := fun x : ℕ => ordCompl[2] (1+x)
    let E := S.filter (fun q => d q∈S ∧ 32∣1+q)
    let old := S.filter (fun r => ¬32∣1+r ∧ Odd r ∧ ∃q∈E,31*r≤q ∧ d q=r)
    let left := old.filter (fun r => 1+r=2*d r)
    let right := old.filter (fun r => ¬1+r=2*d r)
    let P := fun x : ℕ => x.Prime ∧ h < x ∧ x%3=1 ∧ Squarefree (d x)
    let G : ℕ → ℕ → Prop := Nat.rec (motive:=fun _ => ℕ → Prop) P (fun _ prev x => P x ∧ ∀s∈(d x).primeFactors,prev s)
    let U := S.filter (fun q => ∃ r t v : ℕ, G (h+1) r ∧ 1<t ∧ Odd t ∧ t%3=1 ∧ 1+r=2*t ∧ Nat.Coprime (2-1) (t-1) ∧ Odd v ∧ 5≤v ∧ 1+q=2^v*r ∧ Nat.Coprime (2^v-1) (r-1))
    let V := S.filter (fun q => ∃ r t v : ℕ, G (h+1) r ∧ 1<t ∧ Odd t ∧ t%3=1 ∧ 1+r=8*t ∧ Nat.Coprime (8-1) (t-1) ∧ Odd v ∧ 5≤v ∧ 1+q=2^v*r ∧ Nat.Coprime (2^v-1) (r-1))
    let B := (h+2)*(h+1+(c.factorization 3+1)+(∑p∈c.primeFactors,c.factorization p))
    left.card ≤ B + U.card ∧ right.card ≤ B + V.card ∧ U.card≤old.card ∧ V.card≤old.card := by
  classical
  intro d E old left right P G U V B
  have hc := (le_max_left c 17).trans hh
  have h17 := (le_max_right c 17).trans hh
  have pos (x : ℕ) : d x≠0 := (Nat.ordCompl_pos 2 (by omega : 1+x≠0)).ne'
  let bad := @Finset.filter ℕ (fun r => ¬G (h+1) r) (fun _ => Classical.propDecidable _) S
  have budget : bad.card≤B := sieve S h (by omega) c0 pr out odiv (h+1)
  have root (r : ℕ) (hr : G (h+1) r) : P r := hr.1
  have parts (r : ℕ) (hr : G (h+1) r) : ∀s∈(d r).primeFactors,s%3=1 := fun s hs =>
    (head_ok P (fun x => (d x).primeFactors) h s (hr.2 s hs)).2.2.1
  have shape (r : ℕ) (hr : r∈old) (pass : G (h+1) r) :
      (1+r=2*d r ∧ r∈U.image d) ∨ (1+r=8*d r ∧ r∈V.image d) := by
    obtain ⟨rs,low,_,q,qe,_,eq⟩ := mem_filter.mp hr
    obtain ⟨qs,_,high⟩ := mem_filter.mp qe
    have base := root r pass
    obtain ⟨tb,ot,t3,k,vo,v5,qf,qc⟩ := two_steps (pr r rs) (pr q qs)
      (by have := base.2.1; omega) base.2.2.1 low high eq (parts r pass)
    rcases k with ⟨ek,co⟩|⟨ek,co⟩
    · exact Or.inl ⟨ek,mem_image.mpr ⟨q,mem_filter.mpr ⟨qs,r,d r,_,pass,tb,ot,t3,ek,co,vo,v5,qf,qc⟩,eq⟩⟩
    · exact Or.inr ⟨ek,mem_image.mpr ⟨q,mem_filter.mpr ⟨qs,r,d r,_,pass,tb,ot,t3,ek,co,vo,v5,qf,qc⟩,eq⟩⟩
  have cover (A T : Finset ℕ) (sub : A ⊆ bad ∪ T.image d) : A.card≤B+T.card :=
    (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add budget card_image_le))
  have lv : left.card≤B+U.card := by
    apply cover
    intro r hr
    obtain ⟨ro,sel⟩ := mem_filter.mp hr
    by_cases ok : G (h+1) r
    · rcases shape r ro ok with lu|rv
      · exact mem_union_right _ lu.2
      · have := pos r
        omega
    · exact mem_union_left _ (test_mem.mpr ⟨(mem_filter.mp ro).1,ok⟩)
  have rv : right.card≤B+V.card := by
    apply cover
    intro r hr
    obtain ⟨ro,sel⟩ := mem_filter.mp hr
    by_cases ok : G (h+1) r
    · rcases shape r ro ok with lu|rv
      · exact (sel lu.1).elim
      · exact mem_union_right _ rv.2
    · exact mem_union_left _ (test_mem.mpr ⟨(mem_filter.mp ro).1,ok⟩)
  have supply := (demands (d:=d) c0 pr out (fun x _ => pos x) odiv).1
  have recover {q r t v k : ℕ} (qs : q∈S) (pass : G (h+1) r) (ot : Odd t)
      (kind : k=2 ∨ k=8) (er : 1+r=k*t) (v5 : 5≤v) (eq : 1+q=2^v*r) : d q∈old := by
    have bas := root r pass
    have rp := bas.1
    have large := bas.2.1
    have od := rp.odd_of_ne_two (by omega)
    have dq : d q=r := by
      dsimp [d]
      rw [eq,Nat.ordCompl_pow_mul_of_not_dvd v Nat.prime_two (fun z => Nat.not_even_iff_odd.mpr od (even_iff_two_dvd.mpr z))]
    have rs : r∈S := (supply q qs r rp (dq ▸ dvd_rfl)).resolve_left
      (fun rc => (not_le_of_gt (hc.trans_lt large)) (Nat.le_of_dvd (Nat.pos_of_ne_zero c0) rc))
    have high : 32∣1+q := by
      rw [eq]; exact (pow_dvd_pow 2 v5).trans (dvd_mul_right _ _)
    have low : ¬32∣1+r := by
      obtain ⟨j,hj⟩ := ot
      rcases kind with e|e <;> subst k <;> omega
    have scale := Nat.mul_le_mul_right r (Nat.pow_le_pow_right (by decide : 0<2) v5)
    change 32*r≤2^v*r at scale
    rw [dq]
    exact mem_filter.mpr ⟨rs,low,od,q,mem_filter.mpr ⟨qs,dq ▸ rs,high⟩,by omega,dq⟩
  have count (A : Finset ℕ) (sub : A ⊆ S) (back : ∀q∈A,d q∈old) : A.card≤old.card := by
    apply card_le_card_of_injOn (f:=d) back
    intro q hq p hp eq
    exact OMA.R_Erdos1052_erdos_1052_R2_H2_R3.demand_inj c0 pr out (fun x _ => pos x) odiv
      (sub hq) (sub hp) (mem_filter.mp (back q hq)).1 eq
  refine ⟨lv,rv,count U (filter_subset ..) ?_,count V (filter_subset ..) ?_⟩
  · intro q hq
    obtain ⟨qs,r,t,v,pass,_,ot,_,er,_,_,v5,eq,_⟩ := mem_filter.mp hq
    exact recover qs pass ot (Or.inl rfl) er v5 eq
  · intro q hq
    obtain ⟨qs,r,t,v,pass,_,ot,_,er,_,_,v5,eq,_⟩ := mem_filter.mp hq
    exact recover qs pass ot (Or.inr rfl) er v5 eq

/-- Count only donors above a target r = 2t−1 whose successor tree passes the arithmetic sieve. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ h : ℕ, max c 17≤h ∧ ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let d := fun x : ℕ => ordCompl[2] (1+x)
      let P := fun x : ℕ => x.Prime ∧ h < x ∧ x%3=1 ∧ Squarefree (d x)
      let G : ℕ → ℕ → Prop := Nat.rec (motive:=fun _ => ℕ → Prop) P (fun _ prev x => P x ∧ ∀s∈(d x).primeFactors,prev s)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun q => ∃ r t v : ℕ, G (h+1) r ∧ 1<t ∧ Odd t ∧ t%3=1 ∧ 1+r=2*t ∧ Nat.Coprime (2-1) (t-1) ∧ Odd v ∧ 5≤v ∧ 1+q=2^v*r ∧ Nat.Coprime (2^v-1) (r-1))).card≤h

/-- Count only donors above a target r = 8t−1 whose successor tree passes the arithmetic sieve. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ h : ℕ, max c 17≤h ∧ ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      let d := fun x : ℕ => ordCompl[2] (1+x)
      let P := fun x : ℕ => x.Prime ∧ h < x ∧ x%3=1 ∧ Squarefree (d x)
      let G : ℕ → ℕ → Prop := Nat.rec (motive:=fun _ => ℕ → Prop) P (fun _ prev x => P x ∧ ∀s∈(d x).primeFactors,prev s)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun q => ∃ r t v : ℕ, G (h+1) r ∧ 1<t ∧ Odd t ∧ t%3=1 ∧ 1+r=8*t ∧ Nat.Coprime (8-1) (t-1) ∧ Odd v ∧ 5≤v ∧ 1+q=2^v*r ∧ Nat.Coprime (2^v-1) (r-1))).card≤h

lemma necessary (parent : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R3_H2_R2.H1) : H1 ∧ H2 := by
  classical
  constructor
  · intro c oc powerful
    obtain ⟨K,hK⟩ := parent c oc powerful
    let h := max (max c 17) K
    have big : max c 17≤h := le_max_left _ _
    refine ⟨h,big,?_⟩
    intro a S b u d P G a5 sc incl pr bal
    have pp (x : ℕ) (xs : x∈S) : x.Prime := (pr x xs).1
    have out (x : ℕ) (xs : x∈S) : ¬x∣c := fun xc => (pr x xs).2 (dvd_mul_of_dvd_right xc _)
    have div := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R3_H2_R2.odd_demands_divide (a:=a) (c:=c) (S:=S) bal
    have bounds := fixed S h big oc.pos.ne' pp out div
    exact (bounds.2.2.1).trans ((hK a S a5 sc incl pr bal).trans (le_max_right _ _))
  · intro c oc powerful
    obtain ⟨K,hK⟩ := parent c oc powerful
    let h := max (max c 17) K
    have big : max c 17≤h := le_max_left _ _
    refine ⟨h,big,?_⟩
    intro a S b u d P G a5 sc incl pr bal
    have pp (x : ℕ) (xs : x∈S) : x.Prime := (pr x xs).1
    have out (x : ℕ) (xs : x∈S) : ¬x∣c := fun xc => (pr x xs).2 (dvd_mul_of_dvd_right xc _)
    have div := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R3_H2_R2.odd_demands_divide (a:=a) (c:=c) (S:=S) bal
    have bounds := fixed S h big oc.pos.ne' pp out div
    exact (bounds.2.2.2).trans ((hK a S a5 sc incl pr bal).trans (le_max_right _ _))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R3_H2_R2.H1 := by
  classical
  intro h1 h2 c oc powerful
  obtain ⟨h,hh,uh⟩ := h1 c oc powerful
  obtain ⟨j,hj,uj⟩ := h2 c oc powerful
  let B := fun z => (z+2)*(z+1+(c.factorization 3+1)+(∑p∈c.primeFactors,c.factorization p))
  refine ⟨(B h+h)+(B j+j),?_⟩
  intro a S b u d E a5 sc incl pr bal
  have pp (x : ℕ) (xs : x∈S) : x.Prime := (pr x xs).1
  have out (x : ℕ) (xs : x∈S) : ¬x∣c := fun xc => (pr x xs).2 (dvd_mul_of_dvd_right xc _)
  have div := OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R3_H2_R2.odd_demands_divide (a:=a) (c:=c) (S:=S) bal
  have left := (fixed S h hh oc.pos.ne' pp out div).1.trans (Nat.add_le_add_left (uh a S a5 sc incl pr bal) _)
  have right := (fixed S j hj oc.pos.ne' pp out div).2.1.trans (Nat.add_le_add_left (uj a S a5 sc incl pr bal) _)
  exact (card_filter_add_card_filter_not _).symm.le.trans (Nat.add_le_add left right)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R3_H2_R2_H1_R1
