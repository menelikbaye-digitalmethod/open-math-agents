import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R2

/-!
# Divisor orders and the prime support of a fixed unitary divisor-sum ratio

Write the exponent as a = 2^t m with m odd. Cyclotomic factors indexed by divisors
of m force distinct ordinary primes of exact order. The exceptional factors divide
the fixed denominator d. Distinct binary prime factors also lead to distinct terminal
vertices of the shifted-prime graph. Counting the available denominator valuations
and the Mersenne exponents gives a square bound for the remaining terminals.

The hypotheses below ask for a bound on the support of ordinary primes. A greedy
product estimate converts any such bound into an explicit bound on a. The converse
uses the two-adic balance to recover the support bound from finiteness.
-/
-- uses note #353810

/- Multiplicative-order refinement of the odd-divisor sieve from #79521. -/
namespace SeedOrderLayers
open Finset Polynomial

private theorem order_lift {G : Type*} [Monoid G] (x : G) (t : ℕ)
    (h : 2 ∣ orderOf (x^(2^t))) : orderOf x=2^t*orderOf (x^(2^t)) := by
  induction t with
  | zero => simp
  | succ k ih =>
    let u := x^(2^k)
    have he : x^(2^(k+1))=u^2 := by rw [pow_succ, pow_mul]
    rw [he] at h ⊢
    have du : 2∣orderOf u := h.trans (orderOf_pow_dvd 2)
    have half : orderOf (u^2)=orderOf u/2 := orderOf_pow_of_dvd (by decide) du
    rw [ih du, pow_succ, Nat.mul_assoc, half, Nat.mul_div_cancel' du]

private theorem rep_mul {B d : ℕ} (hd : Odd d) : (∑ i ∈ range d, (-(B:ℤ))^i).natAbs*(B+1)=B^d+1 := by
  have e := geom_sum_mul_neg (-(B:ℤ)) d
  rw [hd.neg_pow] at e
  have h : (∑ i∈range d, (-(B:ℤ))^i)*((B:ℤ)+1)=(B:ℤ)^d+1 := by linarith
  have hn : (∑ i∈range d, (-(B:ℤ))^i)*((B+1:ℕ):ℤ)=((B^d+1:ℕ):ℤ) := by push_cast; exact h
  simpa only [Int.natAbs_mul,Int.natAbs_natCast] using congrArg Int.natAbs hn

private theorem coprime_index_of_simple {B d q : ℕ} (hq : Nat.Prime q) (odd : Odd d)
    (dtop : q∣B^d+1) (simple : ¬q^2∣B^d+1) : ¬q∣d := by
  rintro ⟨k,rfl⟩
  let : Fact q.Prime := ⟨hq⟩
  have qo : Odd q := (Nat.odd_mul.mp odd).1
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr dtop
  push_cast at z
  rw [Nat.mul_comm q k,pow_mul,ZMod.pow_card] at z
  have low : q∣B^k+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact z)
  have minus : -((B:ZMod q)^k)=1 := by linear_combination -z
  have dh : q∣(∑ i ∈ range q, (-(((B^k):ℕ):ℤ))^i).natAbs := by
    apply Int.natCast_dvd_natCast.mp
    apply Int.dvd_natAbs.mpr
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp [minus]
  apply simple
  rw [Nat.mul_comm q k,pow_mul,←rep_mul qo,pow_two]
  exact Nat.mul_dvd_mul dh low

private theorem layer_order {t d q : ℕ} (dp : 0<d) (odd : Odd d) (hq : q.Prime)
    (dv : q ∣ ((cyclotomic (2*d) ℤ).eval ((2^(2^t):ℕ):ℤ)).natAbs)
    (hit : q ∣ (2^(2^t))^d+1) (simple : ¬q^2 ∣ (2^(2^t))^d+1) :
    orderOf (2:ZMod q)=2^(t+1)*d := by
  let B : ℕ := 2^(2^t)
  have ni := coprime_index_of_simple hq odd hit simple
  let : Fact q.Prime := ⟨hq⟩
  have hr : IsRoot (cyclotomic (2*d) (ZMod q)) (B:ZMod q) := by
    have ev := cyclotomic.eval_apply (B:ℤ) (2*d) (Int.castRingHom (ZMod q))
    rw [IsRoot.def,show (B:ZMod q)=(Int.castRingHom (ZMod q)) (B:ℤ) by simp,ev]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    exact Int.dvd_natAbs.mp (by exact_mod_cast dv)
  have hc : Nat.Coprime B q := coprime_of_root_cyclotomic (by omega : 0<2*d) hr
  have nq2 : ¬q∣2 := fun h => (hq.coprime_iff_not_dvd.mp hc.symm) (h.trans
    (dvd_pow_self 2 (by positivity : 2^t≠0)))
  have hn : ¬q∣2*d := fun h => (hq.dvd_mul.mp h).elim nq2 ni
  let : NeZero ((2*d:ℕ):ZMod q) := NeZero.of_not_dvd (ZMod q) hn
  have order : orderOf ((2:ZMod q)^(2^t))=2*d := by
    simpa [B] using (isRoot_cyclotomic_iff.mp hr).eq_orderOf.symm
  have full := order_lift (2:ZMod q) t (order ▸ dvd_mul_right 2 d)
  rw [full,order,pow_succ]; ring


theorem layer_ge {B j : ℕ} (b : 1<B) (h : 0<j) : B≤((Polynomial.cyclotomic (2*j) ℤ).eval (B:ℤ)).natAbs := by
  have lower := sub_one_lt_natAbs_cyclotomic_eval (q:=B) (by omega : 1<2*j) b.ne'
  omega

/-- Multiplicities are preserved even when several layers have the same prime divisor. -/
theorem product_layers_dvd {B m : ℕ} (b : 1<B) (odd : Odd m)
    (U : Finset ℕ) (sub : U⊆m.divisors) : (∏ j∈U, ((Polynomial.cyclotomic (2*j) ℤ).eval (B:ℤ)).natAbs) ∣ B^m+1 := by
  classical
  let D := (2*m).divisors \ m.divisors
  let v (i : ℕ) := (cyclotomic i ℤ).eval (B:ℤ)
  have mz : m≠0 := by obtain ⟨k,h⟩ := odd; omega
  have eq := congrArg (Polynomial.eval (B:ℤ))
    (X_pow_sub_one_mul_prod_cyclotomic_eq_X_pow_sub_one_of_dvd ℤ
      (dvd_mul_left m 2) (by omega : 2*m≠0))
  simp only [eval_mul,eval_sub,eval_pow,eval_X,eval_one,eval_prod] at eq
  change ((B:ℤ)^m-1)*(∏j∈D,v j)=(B:ℤ)^(2*m)-1 at eq
  rw [Nat.mul_comm 2 m,pow_mul,pow_two] at eq
  have bl : 1<(B:ℤ)^m := one_lt_pow₀ (by exact_mod_cast b) mz
  have prod : (∏j∈D,v j)=(B:ℤ)^m+1 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr bl.ne')
    rw [eq]; ring
  have im : U.image (fun j=>2*j)⊆D := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have jm := Nat.dvd_of_mem_divisors (sub hj)
    refine mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left 2 jm,by omega⟩,?_⟩
    intro h
    exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr
      ((dvd_mul_right 2 j).trans (Nat.dvd_of_mem_divisors h)))
  have div := Finset.prod_dvd_prod_of_subset _ _ (fun i => (v i).natAbs) im
  rw [Finset.prod_image (fun a _ c _ h => by simpa using h)] at div
  have total : (∏ i∈D, (v i).natAbs)=B^m+1 := by
    change (∏ i∈D, Int.natAbsHom (v i))=_
    rw [←map_prod,show (∏ i∈D, v i)=((B^m+1:ℕ):ℤ) by simpa using prod]
    rfl
  exact total ▸ div

theorem certificates {a t m d h : ℕ} {T : Finset ℕ}
    (ha : a=2^t*m) (odd : Odd m) (hd : 0<d)
    (support : ∀ q∈T, q.Prime ∧ q≠2 ∧ ¬q∣d)
    (balance : (2^a+1)*(∏p∈T,(1+p))=2^h*d*(∏p∈T,p))
    (seed : ∀ q : ℕ, q.Prime → q∣2^a+1 → ¬q∣d →
      q∈T ∧ (2^a+1).factorization q=1 ∧ ∀p∈T, ¬q∣1+p) :
    ∃ E⊆m.divisors, (∏ j∈E,((Polynomial.cyclotomic (2*j) ℤ).eval ((2^(2^t) : ℕ) : ℤ)).natAbs)∣d ∧ (2^(2^t))^E.card≤d ∧
      (∀ j∈m.divisors \ E, ∃ q∈T, q∣2^a+1 ∧ orderOf (2:ZMod q)=2^(t+1)*j ∧
        ∀p∈T, ¬q∣1+p) ∧
      (m.divisors \ E).card ≤ (T.filter (fun q=>q∣2^a+1)).card := by
  classical
  let B := 2^(2^t)
  have b : 1<B := Nat.one_lt_two_pow (by positivity)
  have cert : B^m+1=2^a+1 := by dsimp [B]; rw [ha,pow_mul]
  let E := m.divisors.filter (fun j => ∀ q : ℕ, q.Prime → q∣((Polynomial.cyclotomic (2*j) ℤ).eval (B:ℤ)).natAbs → q∣d)
  let v := ∏ j∈E, ((Polynomial.cyclotomic (2*j) ℤ).eval (B:ℤ)).natAbs
  have sub : E⊆m.divisors := filter_subset _ _
  have vs : v∣2^a+1 := cert ▸ product_layers_dvd b odd E sub
  have top : v∣2^h*d*(∏p∈T,p) := balance ▸ vs.trans (dvd_mul_right _ _)
  have all (q : ℕ) (pq : q.Prime) (hv : q∣v) : q∣d := by
    obtain ⟨j,hj,dv⟩ := (Prime.dvd_finsetProd_iff pq.prime _).mp hv
    exact (Finset.mem_filter.mp hj).2 q pq dv
  have coT : Nat.Coprime v (∏p∈T,p) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    have pr := (support _ hp).1
    exact ((pr.coprime_iff_not_dvd).mpr (fun h => (support _ hp).2.2 (all p pr h))).symm
  have ev : ¬2∣2^a+1 := by
    have ap : a≠0 := by obtain ⟨k,h⟩ := odd; rw [ha,h]; positivity
    intro de
    exact (by decide : ¬2∣1) ((Nat.dvd_add_right (dvd_pow_self 2 ap)).mp de)
  have co2 : Nat.Coprime v (2^h) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (fun du => ev (du.trans vs))).symm.pow_right _
  have vd : v∣d := co2.dvd_of_dvd_mul_left (coT.dvd_of_dvd_mul_right top)
  have small : B^E.card≤d := by
    have h : ∀ j∈E, B≤((Polynomial.cyclotomic (2*j) ℤ).eval (B:ℤ)).natAbs := fun j hj => layer_ge b (Nat.pos_of_mem_divisors (sub hj))
    exact (by simpa using (Finset.prod_le_prod' h) : B^E.card≤v).trans (Nat.le_of_dvd hd vd)
  have each (j : ℕ) (hj : j∈m.divisors \ E) : ∃q∈T, q∣2^a+1 ∧ orderOf (2:ZMod q)=2^(t+1)*j ∧ ∀p∈T, ¬q∣1+p := by
    have jm := (mem_sdiff.mp hj).1
    have miss : ¬ ∀ q : ℕ, q.Prime → q∣((Polynomial.cyclotomic (2*j) ℤ).eval (B:ℤ)).natAbs → q∣d :=
      fun h => (mem_sdiff.mp hj).2 (mem_filter.mpr ⟨jm,h⟩)
    push Not at miss
    obtain ⟨q,pq,hit,free⟩ := miss
    have jo : Odd j := by obtain ⟨k,e⟩ := Nat.dvd_of_mem_divisors jm; exact (Nat.odd_mul.mp (e ▸ odd)).1
    have loc : ((Polynomial.cyclotomic (2*j) ℤ).eval (B:ℤ)).natAbs∣B^j+1 := by
      simpa using product_layers_dvd b jo {j} (by simpa using (Nat.mem_divisors.mpr ⟨dvd_rfl,(Nat.pos_of_mem_divisors jm).ne'⟩ : j∈j.divisors))
    have whole : B^j+1∣2^a+1 := by
      obtain ⟨k,e⟩ := Nat.dvd_of_mem_divisors jm
      have ko := (Nat.odd_mul.mp (e ▸ odd)).2
      rw [←cert,e,pow_mul]
      simpa using ko.nat_add_dvd_pow_add_pow (B^j) 1
    have bin := (hit.trans loc).trans whole
    obtain ⟨qt,mult,unused⟩ := seed q pq bin free
    have once : ¬q^2∣B^j+1 := by
      intro hh
      have e := (pq.pow_dvd_iff_le_factorization (Nat.succ_ne_zero (2^a))).mp (hh.trans whole)
      change 2 ≤ (2^a+1).factorization q at e
      omega
    exact ⟨q,qt,bin,layer_order (Nat.pos_of_mem_divisors jm) jo pq hit (hit.trans loc) once,unused⟩
  refine ⟨E,sub,vd,small,each,?_⟩
  choose f hf hb ho _ using each
  apply Finset.card_le_card_of_injOn (fun j => if hj : j∈m.divisors \ E then f j hj else 0)
  · intro j hj
    change j∈m.divisors \ E at hj
    simp only [dif_pos hj]
    exact mem_filter.mpr ⟨hf j hj,hb j hj⟩
  · intro i hi j hj e
    change i∈m.divisors \ E at hi
    change j∈m.divisors \ E at hj
    simp only [dif_pos hi,dif_pos hj] at e
    have eq := ho i hi
    rw [e,ho j hj] at eq
    exact Nat.eq_of_mul_eq_mul_left (by positivity) eq.symm

end SeedOrderLayers

namespace SeedOrderLayers
open Finset Polynomial

/-- The totient weights of the missing indices, rather than just their number, fit in the denominator. -/
theorem weighted_loss {B m d : ℕ} {E : Finset ℕ} (b : 1<B) (odd : Odd m)
    (hd : 0<d) (sub : E⊆m.divisors) (vd : (∏j∈E,((Polynomial.cyclotomic (2*j) ℤ).eval (B:ℤ)).natAbs)∣d) :
    (B-1)^(∑j∈E,j.totient)≤d ∧
    (∑j∈m.divisors \ E,j.totient) + (∑j∈E,j.totient) = m := by
  constructor
  · have each (j) (hj : j∈E) : (B-1)^j.totient≤((Polynomial.cyclotomic (2*j) ℤ).eval (B:ℤ)).natAbs := by
      have pos := Nat.pos_of_mem_divisors (sub hj)
      obtain ⟨k,eq⟩ := Nat.dvd_of_mem_divisors (sub hj)
      have jo := (Nat.odd_mul.mp (eq ▸ odd)).1
      have lower := sub_one_pow_totient_lt_natAbs_cyclotomic_eval (q:=B) (by omega : 1<2*j) b.ne'
      simpa [Nat.totient_mul jo.coprime_two_left] using lower.le
    have product := Finset.prod_le_prod' each
    rw [Finset.prod_pow_eq_pow_sum] at product
    exact product.trans (Nat.le_of_dvd hd vd)
  · rw [Finset.sum_sdiff sub, Nat.sum_totient]

end SeedOrderLayers

namespace ShiftedPrimeForest
-- The shifted-factor graph and prime-power sink budget build on @trevorm7’s
-- generalized Graham path reduction and the rank-size reduction in the prime-power sibling.
open Finset Relation
open scoped Classical

private theorem distinct_roots {α : Type*} {E : α → α → Prop} {x y z : α}
    (pred : ∀{u v w}, E u w → E v w → u=v)
    (rx : ∀u, ¬E u x) (ry : ∀u, ¬E u y)
    (px : ReflTransGen E x z) (py : ReflTransGen E y z) : x=y := by
  induction px with
  | refl =>
    rcases py.cases_tail with h|⟨u,_,e⟩
    · exact h
    · exact (rx u e).elim
  | @tail u w _ edge ih =>
    rcases py.cases_tail with h|⟨v,pv,ev⟩
    · exact (ry u (h ▸ edge)).elim
    · exact ih (pred edge ev ▸ pv)

private theorem descending_injection {T S F : Finset ℕ} {E : ℕ → ℕ → Prop}
    (sub : S⊆T) (pred : ∀{u v w}, E u w → E v w → u=v)
    (roots : ∀s∈S,∀u,¬E u s)
    (step : ∀x∈T,x∉F → ∃y∈T,y<x ∧ E x y) :
    ∃ f : ℕ→ℕ, Set.InjOn f (S:Set ℕ) ∧ ∀s∈S, f s∈F ∧ ReflTransGen E s (f s) := by
  classical
  have arrive (x : ℕ) : x∈T → ∃y∈F, ReflTransGen E x y := by
    induction x using Nat.strong_induction_on with
    | h x ih =>
      intro xt
      by_cases terminal : x∈F
      · exact ⟨x,terminal,.refl⟩
      · obtain ⟨z,zt,zx,e⟩ := step x xt terminal
        obtain ⟨y,yt,path⟩ := ih z zx zt
        exact ⟨y,yt,path.head e⟩
  choose g gm gp using arrive
  let f (x : ℕ) := if h:x∈T then g x h else x
  have facts (x : ℕ) (h:x∈S) : f x∈F ∧ ReflTransGen E x (f x) := by
    simpa only [f,dif_pos (sub h)] using And.intro (gm x (sub h)) (gp x (sub h))
  refine ⟨f,?_,facts⟩
  intro x hx y hy eq
  exact distinct_roots (E:=E) (x:=x) (y:=y) (z:=f x) pred (roots x hx) (roots y hy) (facts x hx).2 (eq ▸ (facts y hy).2)

private theorem shifted_val {a b d : ℕ} {T : Finset ℕ} (hd : d≠0)
    (hp : ∀p∈T,p.Prime ∧ p≠2 ∧ ¬p∣d)
    (bal : (2^a+1)*(∏p∈T,(1+p))=2^b*d*(∏p∈T,p)) {q : ℕ} (n2 : q≠2) :
    (2^a+1).factorization q + ∑p∈T,(1+p).factorization q =
      d.factorization q + if q∈T then 1 else 0 := by
  have pz : (∏p∈T,p)≠0 := prod_ne_zero_iff.mpr (fun p h => (hp p h).1.ne_zero)
  have termNZ (p : ℕ) (_ : p∈T) : 1+p≠0 := by omega
  have sz := Finset.prod_ne_zero_iff.mpr termNZ
  have pnz : (2:ℕ)^b ≠ 0 := by positivity
  have hv := congrArg (fun x : ℕ => x.factorization q) bal
  rw [Nat.factorization_mul (by positivity : 2^a+1≠0) sz,
    Nat.factorization_mul (mul_ne_zero pnz hd) pz, Nat.factorization_mul pnz hd,
    Finsupp.add_apply,Finsupp.add_apply,Finsupp.add_apply,
    Nat.factorization_prod_apply termNZ,
    Nat.factorization_prod_apply (fun p h => (hp p h).1.ne_zero),
    Nat.prime_two.factorization_pow,Finsupp.single_apply,if_neg n2.symm,zero_add] at hv
  rw [hv]
  congr 1
  calc
    _ = ∑p∈T, if p=q then 1 else 0 := by
      apply sum_congr rfl
      intro p h
      simp [(hp p h).1.factorization, Finsupp.single_apply]
    _ = _ := by simp

private theorem inject_seed {a b d : ℕ} {T : Finset ℕ} (hd : d≠0)
    (hp : ∀p∈T,p.Prime ∧ p≠2 ∧ ¬p∣d)
    (bal : (2^a+1)*(∏p∈T,(1+p))=2^b*d*(∏p∈T,p)) :
    let S := T.filter (fun q => q∣2^a+1)
    let F := T.filter (fun p => (∀q∈T,¬q∣1+p) ∧ ((∃ j : ℕ, 1+p=2^j) ∨ ∃r∈d.primeFactors,r∣1+p))
    let E := fun p q : ℕ => p∈T ∧ q∈T ∧ q∣1+p
    ∃ f : ℕ→ℕ, Set.InjOn f (S:Set ℕ) ∧ ∀s∈S, f s∈F ∧ ReflTransGen E s (f s) := by
  intro S F E
  have cap (q) (qt:q∈T) : (2^a+1).factorization q+∑p∈T,(1+p).factorization q=1 := by
    simpa only [Nat.factorization_eq_zero_of_not_dvd (hp q qt).2.2,if_pos qt,zero_add]
      using shifted_val hd hp bal (hp q qt).2.1
  apply descending_injection (T:=T) (filter_subset _ _)
  · intro u v w eu ev
    obtain ⟨ut,wt,du⟩ := eu
    obtain ⟨vt,_,dv⟩ := ev
    by_contra ne
    have inc : ({u,v}:Finset ℕ)⊆T := by simpa only [insert_subset_iff,singleton_subset_iff] using And.intro ut vt
    have z := sum_le_sum_of_subset_of_nonneg (f:=fun p => (1+p).factorization w) inc (fun _ _ _ => Nat.zero_le _)
    rw [sum_pair ne] at z
    have one := cap w wt
    have h1 := (hp w wt).1.factorization_pos_of_dvd (by omega) du
    have h2 := (hp w wt).1.factorization_pos_of_dvd (by omega) dv
    omega
  · intro s hs u hu
    obtain ⟨st,ds⟩ := mem_filter.mp hs
    obtain ⟨ut,_,du⟩ := hu
    have z := single_le_sum (f:=fun p => (1+p).factorization s) (fun _ _ => Nat.zero_le _) ut
    have h1 := (hp s st).1.factorization_pos_of_dvd (by positivity) ds
    have h2 := (hp s st).1.factorization_pos_of_dvd (by omega) du
    have one := cap s st
    omega
  · intro x xt nf
    have smaller (q : ℕ) (qt : q∈T) (dv : q∣1+x) : q<x := by
      have even := (hp x xt).1.odd_of_ne_two (hp x xt).2.1
      have td : 2∣1+x := by obtain ⟨j,hj⟩ := even; exact ⟨j+1,by omega⟩
      have cop := (Nat.coprime_primes Nat.prime_two (hp q qt).1).mpr (hp q qt).2.1.symm
      have z := Nat.le_of_dvd (by omega : 0<1+x) (cop.mul_dvd_of_dvd_of_dvd td dv)
      have := (hp q qt).1.two_le
      omega
    by_cases child : ∃q∈T,q∣1+x
    · obtain ⟨q,qt,dv⟩ := child
      exact ⟨q,qt,smaller q qt dv,xt,qt,dv⟩
    have sink (q) (qt:q∈T) (dv:q∣1+x) : False := child ⟨q,qt,dv⟩
    have bad : ¬((∃j:ℕ,1+x=2^j) ∨ ∃r∈d.primeFactors,r∣1+x) :=
      fun hit => nf (mem_filter.mpr ⟨xt,sink,hit⟩)
    have oddpart : ordCompl[2] (1+x) ≠ 1 := by
      intro he
      apply bad
      left
      refine ⟨(1+x).factorization 2,?_⟩
      simpa [he] using (Nat.ordProj_mul_ordCompl_eq_self (1+x) 2).symm
    obtain ⟨q,prime,div⟩ := Nat.exists_prime_and_dvd oddpart
    have n2 : q≠2 := fun e => (Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1+x≠0)) (e ▸ div)
    have dq : q∣1+x := div.trans (Nat.ordCompl_dvd _ _)
    have nd : ¬q∣d := fun h => bad (Or.inr ⟨q,Nat.mem_primeFactors.mpr ⟨prime,h,hd⟩,dq⟩)
    have qt : q∈T := by
      by_contra no
      have hv := shifted_val hd hp bal n2
      rw [if_neg no, Nat.factorization_eq_zero_of_not_dvd nd] at hv
      have z := single_le_sum (f:=fun p => (1+p).factorization q) (fun _ _ => Nat.zero_le _) xt
      have h1 := prime.factorization_pos_of_dvd (by omega) dq
      omega
    exact (sink q qt dq).elim

private theorem prime_sum_square (U : Finset ℕ) (prime : ∀u∈U, u.Prime) (nonempty : U.Nonempty) :
    U.card^2+1≤∑u∈U,u := by
  induction U using Finset.induction_on_max with
  | empty => exact nonempty.elim (by simp)
  | insert m U less ih =>
    have mm : m∉U := fun h => (less m h).false
    have mp := prime m (mem_insert_self m U)
    have subp (p) (h:p∈U) := prime p (mem_insert_of_mem h)
    rw [card_insert_of_notMem mm,sum_insert mm]
    rcases U.eq_empty_or_nonempty with rfl|ne
    · simpa using mp.two_le
    have prev := ih subp ne
    obtain ⟨p,pm⟩ := ne
    have m2 : m≠2 := by have := (subp p pm).two_le; have := less p pm; omega
    have mo := mp.odd_of_ne_two m2
    let f (r : ℕ) := if r=2 then 0 else r/2
    have rangeBound : U.card≤(range (m/2)).card := by
      apply card_le_card_of_injOn f
      · intro u h
        have up := subp u h
        have ul := less u h
        apply mem_range.mpr
        by_cases e : u=2
        · simp only [f,if_pos e]; omega
        · have uo := up.odd_of_ne_two e
          obtain ⟨k,hk⟩ := uo
          obtain ⟨j,hj⟩ := mo
          simp only [f,if_neg e]
          omega
      · intro u hu v hv eq
        have up := subp u hu
        have vp := subp v hv
        by_cases ue : u=2 <;> by_cases ve : v=2
        · exact ue.trans ve.symm
        · have := vp.two_le; simp only [f,if_pos ue,if_neg ve] at eq; omega
        · have := up.two_le; simp only [f,if_neg ue,if_pos ve] at eq; omega
        · obtain ⟨k,hk⟩ := up.odd_of_ne_two ue
          obtain ⟨j,hj⟩ := vp.odd_of_ne_two ve
          simp only [f,if_neg ue,if_neg ve] at eq
          omega
    rw [card_range] at rangeBound
    obtain ⟨k,hk⟩ := mo
    have inc : 2*U.card+1 ≤ m := by omega
    nlinarith only [inc,prev]

private theorem mixed_residue_capacity {a b d : ℕ} {T : Finset ℕ} (hd : d≠0) (odd : Odd d)
    (hp : ∀p∈T,p.Prime ∧ p≠2 ∧ ¬p∣d)
    (bal : (2^a+1)*(∏p∈T,(1+p))=2^b*d*(∏p∈T,p)) :
    (T.filter (fun p => ∃q∈d.primeFactors,q∣1+p)).card ≤
      ∑q∈d.primeFactors, (d.factorization q-(2^a+1).factorization q) := by
  let U := T.filter (fun p => ∃q∈d.primeFactors,q∣1+p)
  have cap (q) (hq : q∈d.primeFactors) :
      ∑p∈T,(1+p).factorization q = d.factorization q-(2^a+1).factorization q := by
    have dq := Nat.dvd_of_mem_primeFactors hq
    have no : q∉T := fun h => (hp q h).2.2 dq
    have n2 : q≠2 := by rintro rfl; exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr dq)
    have h := shifted_val hd hp bal n2
    rw [if_neg no] at h
    omega
  calc
    U.card = ∑p∈U,1 := by simp
    _ ≤ ∑p∈U, ∑q∈d.primeFactors,(1+p).factorization q := by
      apply sum_le_sum
      intro p pu
      obtain ⟨q,hq,dp⟩ := (mem_filter.mp pu).2
      exact ((Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd (by omega) dp).trans_le
        (single_le_sum (f:=fun q => (1+p).factorization q) (fun _ _ => Nat.zero_le _) hq)
    _ = ∑q∈d.primeFactors, ∑p∈U,(1+p).factorization q := sum_comm
    _ ≤ _ := sum_le_sum fun q hq =>
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)).trans_eq (cap q hq)

private theorem sharp_terminal_budget {a b d : ℕ} {T : Finset ℕ} (hd : d≠0) (odd : Odd d)
    (hp : ∀p∈T,p.Prime ∧ p≠2 ∧ ¬p∣d)
    (bal : (2^a+1)*(∏p∈T,(1+p))=2^b*d*(∏p∈T,p))
    (two : ∑p∈T,(1+p).factorization 2=b) :
    let count := (T.filter (fun q => q∣2^a+1)).card
    let h := count-(∑q∈d.primeFactors, (d.factorization q-(2^a+1).factorization q))
    0<h → h^2+1≤b := by
  classical
  intro count h pos
  let S := T.filter (fun q => q∣2^a+1)
  let M := T.filter (fun p => ∃j:ℕ,1+p=2^j)
  let U := T.filter (fun p => ∃q∈d.primeFactors,q∣1+p)
  obtain ⟨f,inj,paths⟩ := inject_seed hd hp bal
  have bound : S.card≤(M∪U).card := by
    apply card_le_card_of_injOn f _ inj
    intro s hs
    obtain ⟨st,_,leaf⟩ := mem_filter.mp (paths s hs).1
    rcases leaf with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨st,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨st,h⟩)
  have size : h ≤ M.card := by
    have cv : U.card≤∑q∈d.primeFactors,(d.factorization q-(2^a+1).factorization q) := mixed_residue_capacity hd odd hp bal
    have cu := card_union_le M U
    change S.card-(∑q∈d.primeFactors,(d.factorization q-(2^a+1).factorization q))≤M.card
    omega
  let e (p : ℕ) := (1+p).factorization 2
  have val (p : ℕ) (pm:p∈M) : 1+p=2^(e p) := by
    obtain ⟨j,eq⟩ := (mem_filter.mp pm).2
    simp [e,eq,Nat.prime_two.factorization_pow]
  have inject : Set.InjOn e (M:Set ℕ) := by
    intro p pm q qm eq
    have z := val p pm
    rw [eq,←val q qm] at z
    omega
  have eprime (p : ℕ) (pm:p∈M) : (e p).Prime := by
    apply Nat.Prime.of_mersenne
    change (2^(e p)-1).Prime
    rw [←val p pm]
    simpa using (hp p (mem_filter.mp pm).1).1
  have ne : (M.image e).Nonempty := by
    apply card_pos.mp
    rw [card_image_of_injOn inject]
    omega
  have tri := prime_sum_square (M.image e) (by
    intro u hu; obtain ⟨p,pm,rfl⟩ := mem_image.mp hu
    exact eprime p pm) ne
  rw [card_image_of_injOn inject,sum_image (by exact inject)] at tri
  have es : (∑p∈M,e p) ≤ b := two ▸ sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  exact (Nat.add_le_add_right (Nat.pow_le_pow_left size 2) 1).trans (tri.trans es)

end ShiftedPrimeForest

namespace FiniteEulerDenominators
open Finset
open scoped BigOperators

private theorem union_bound (S : Finset ℕ) :
    1-(∑x∈S,1/((x:ℚ)+1)) ≤ ∏x∈S,(x:ℚ)/(x+1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S h ih =>
    rw [sum_insert h,prod_insert h]
    have h0 : 0≤∑z∈S,1/((z:ℚ)+1) := sum_nonneg fun _ _ => by positivity
    have pos : 0≤(x:ℚ)/(x+1) := by positivity
    have div : (x:ℚ)/(x+1)=1-1/(x+1) := by field_simp; ring
    have rem := mul_le_mul_of_nonneg_left ih pos
    rw [div] at *
    linarith [mul_nonneg (show (0:ℚ)≤1/(x+1) by positivity) h0]

/-- A numerator gap forces a small next coordinate; the ratio need not be in lowest terms. -/
theorem small_gap {S : Finset ℕ} {u v : ℕ} (vp : 0<v) (ne:S.Nonempty) (pos:∀x∈S,0<x)
    (bal : v*(∏x∈S,(x+1))=u*(∏x∈S,x)) : v<u ∧ ∃x∈S,(u-v)*(x+1)≤u*S.card := by
  have inc : (∏x∈S,x)<∏x∈S,(x+1) := prod_lt_prod_of_nonempty pos (fun _ _ => Nat.lt_succ_self _) ne
  have gap : v+1≤u := by
    by_contra! bad
    have hu : u≤v := by omega
    have hl := Nat.mul_lt_mul_of_pos_left inc vp
    exact (not_lt_of_ge (Nat.mul_le_mul_right (∏x∈S,x) hu)) (hl.trans_eq bal)
  refine ⟨gap,?_⟩
  have gapQ : (v:ℚ)+1≤u := by exact_mod_cast gap
  have n0 : (0:ℚ)<∏x∈S,((x:ℚ)+1) := prod_pos fun _ _ => by positivity
  have rat : (u:ℚ)*(∏x∈S,(x:ℚ)/(x+1))=v := by
    rw [prod_div_distrib,←mul_div_assoc,div_eq_iff n0.ne']
    have eq := congrArg (fun z:ℕ => (z:ℚ)) bal.symm
    push_cast at eq
    exact eq
  have hb := mul_le_mul_of_nonneg_left (union_bound S) (by positivity : (0:ℚ)≤u)
  rw [rat] at hb
  have low : (u:ℚ)-v≤(u:ℚ)*(∑x∈S,1/((x:ℚ)+1)) := by linarith
  by_contra! bad
  have pt (x) (hx:x∈S) : ((u:ℚ)*S.card)*(1/(x+1))<(u:ℚ)-v := by
    rw [←mul_div_assoc,mul_one,div_lt_iff₀ (by positivity)]
    have h := bad x hx
    exact_mod_cast (show (u:ℚ)*S.card<((u:ℚ)-v)*(x+1) by
      have t := (show (u:ℚ)*S.card<((u-v:ℕ):ℚ)*((x:ℚ)+1) by exact_mod_cast h)
      rwa [Nat.cast_sub (by omega : v≤u)] at t)
  have hs := sum_lt_sum_of_nonempty ne pt
  rw [←mul_sum] at hs
  simp only [sum_const,nsmul_eq_mul] at hs
  have cp : (0:ℚ)<S.card := by exact_mod_cast card_pos.mpr ne
  nlinarith [mul_nonneg cp.le (sub_nonneg.mpr low)]

theorem next_gap {S A : Finset ℕ} {u v : ℕ} (vp:0<v) (pos:∀x∈S,0<x)
    (bal:v*(∏x∈S,(x+1))=u*(∏x∈S,x)) (sub:A⊆S) (ne:(S\A).Nonempty) :
    v*(∏z∈A,(z+1))<u*(∏z∈A,z) ∧ ∃x∈S\A,
      (u*(∏z∈A,z)-v*(∏z∈A,(z+1)))*(x+1)≤u*(∏z∈A,z)*(S\A).card := by
  have rem : (v*(∏z∈A,(z+1)))*(∏z∈S\A,(z+1))=(u*(∏z∈A,z))*(∏z∈S\A,z) := by
    simpa only [←mul_assoc,prod_sdiff sub,mul_left_comm,mul_comm,mul_assoc] using bal
  apply small_gap (v:=v*(∏z∈A,(z+1))) (Nat.mul_pos vp (prod_pos fun _ _ => Nat.succ_pos _)) ne
    (fun z hz => pos z (mem_sdiff.mp hz).1) rem

/-- Explicit uniform bound for the product of all components. -/
theorem product_bound {S : Finset ℕ} {u v b : ℕ} (vp:0<v) (up:0<u) (bp:0<b)
    (rank:S.card≤b) (pos:∀x∈S,0<x) (bal:v*(∏x∈S,(x+1))=u*(∏x∈S,x)) :
    (∏q∈S,q)≤(u*b)^(2^S.card-1) := by
  classical
  let C := u*b
  have cpos : 0<C := Nat.mul_pos up bp
  have grow (k : ℕ) (le:k≤S.card) : ∃ A⊆S, A.card=k ∧ (∏z∈A,z)*C≤C^(2^k) := by
    induction k with
    | zero => exact ⟨∅,empty_subset _,by simp,by simp⟩
    | succ k ih =>
      obtain ⟨A,sa,card,bound⟩ := ih (by omega)
      have more : (S\A).Nonempty := by
        by_contra! emp
        have h := card_le_card (sdiff_eq_empty_iff_subset.mp emp)
        omega
      obtain ⟨gap,q,hq,sk⟩ := next_gap vp pos bal sa more
      have dg : 1≤u*(∏z∈A,z)-v*(∏z∈A,(z+1)) := by omega
      have small' : q+1≤u*(∏z∈A,z)*(S\A).card := (Nat.le_mul_of_pos_left (q+1) dg).trans sk
      obtain ⟨mem,out⟩ := mem_sdiff.mp hq
      have sr := (card_le_card (sdiff_subset (s:=S) (t:=A))).trans rank
      have boundq : q≤(∏z∈A,z)*C := by
        calc q ≤ u*(∏z∈A,z)*(S\A).card := (Nat.le_succ q).trans small'
             _ ≤ u*(∏z∈A,z)*b := Nat.mul_le_mul_left _ sr
             _ = _ := by dsimp [C]; ring
      refine ⟨insert q A,insert_subset mem sa,by simp [out,card],?_⟩
      rw [prod_insert out]
      calc q*(∏z∈A,z)*C = q*((∏z∈A,z)*C) := by ring
           _ ≤ (C^(2^k))*(C^(2^k)) := Nat.mul_le_mul (boundq.trans bound) bound
           _ = C^(2^(k+1)) := by rw [pow_succ 2 k,pow_mul,pow_two]
  obtain ⟨A,sa,card,raw⟩ := grow S.card le_rfl
  have ha : A=S := eq_of_subset_of_card_le sa card.ge
  subst A
  have p : 0<2^S.card := pow_pos (by decide) _
  have e : 2^S.card=2^S.card-1+1 := by omega
  conv_rhs at raw => rw [e,pow_succ]
  exact Nat.le_of_mul_le_mul_right raw cpos

/-- The exact desk equation includes the binary prime power as one more positive Euler denominator. -/
private theorem desk_components {a d k : ℕ} {T : Finset ℕ} (ha : 0<a) (ka : k≤a) (_dp : 0<d)
    (pr : ∀p∈T,p.Prime ∧ p≠2) (eq : (2^a+1)*(∏p∈T,(1+p))=2^(a+1-k)*d*(∏p∈T,p)) :
    let S := insert (2^a) T
    2^a∉T ∧ (∀x∈S,0<x) ∧ S.card=T.card+1 ∧
      2^k*(∏x∈S,(x+1))=(2*d)*(∏x∈S,x) := by
  classical
  have out : 2^a∉T := by
    intro hit
    obtain ⟨isprime,not2⟩ := pr _ hit
    exact not2 (((Nat.dvd_prime isprime).mp (dvd_pow_self 2 ha.ne')).resolve_left (by decide)).symm
  let S := insert (2^a) T
  have pos : ∀x∈S,0<x := by
    intro x hx
    rcases mem_insert.mp hx with rfl|h
    · exact Nat.two_pow_pos a
    · exact (pr _ h).1.pos
  have sc : S.card=T.card+1 := card_insert_of_notMem out
  have bp : 2^k*2^(a+1-k)=2^a*2 := by rw [←pow_add,show k+(a+1-k)=a+1 by omega,pow_succ]
  have bal : 2^k*(∏x∈S,(x+1))=(2*d)*(∏x∈S,x) := by
    dsimp only [S]
    rw [prod_insert out,prod_insert out]
    have be : (2^a+1)*(∏p∈T,(p+1))=2^(a+1-k)*d*(∏p∈T,p) := by simpa only [Nat.add_comm 1] using eq
    rw [be]
    calc
      _ = (2^k*2^(a+1-k))*d*(∏p∈T,p) := by ring
      _ = _ := by rw [bp]; ring
  exact ⟨out,pos,sc,bal⟩

/-- Every proper partial Euler product forces a residual denominator in an explicit interval. -/
theorem desk_next {a d k : ℕ} {T : Finset ℕ} (ha : 0<a) (ka : k≤a) (dp : 0<d)
    (pr : ∀p∈T,p.Prime ∧ p≠2) (eq : (2^a+1)*(∏p∈T,(1+p))=2^(a+1-k)*d*(∏p∈T,p))
    {A : Finset ℕ} (sub : A⊆insert (2^a) T) (ne : ((insert (2^a) T)\A).Nonempty) :
    2^k*(∏z∈A,(z+1))<2*d*(∏z∈A,z) ∧
      ∃x∈(insert (2^a) T)\A,
        (2*d*(∏z∈A,z)-2^k*(∏z∈A,(z+1)))*(x+1)≤2*d*(∏z∈A,z)*((insert (2^a) T)\A).card := by
  obtain ⟨_,pos,_,bal⟩ := desk_components ha ka dp pr eq
  exact next_gap (Nat.two_pow_pos _) pos bal sub ne

/-- The exact desk equation includes the binary prime power as one more positive Euler denominator. -/
theorem desk_bound {a d k : ℕ} {T : Finset ℕ} (ha : 0<a) (ka : k≤a) (dp : 0<d)
    (pr : ∀p∈T,p.Prime ∧ p≠2) (eq : (2^a+1)*(∏p∈T,(1+p))=2^(a+1-k)*d*(∏p∈T,p)) :
    2^a*(∏p∈T,p)≤(2*d*(T.card+1))^(2^(T.card+1)-1) := by
  classical
  let S := insert (2^a) T
  obtain ⟨out,pos,sc,bal⟩ := desk_components ha ka dp pr eq
  have res := product_bound (S:=S) (u:=2*d) (v:=2^k) (b:=T.card+1) (Nat.two_pow_pos _) (by omega)
    (Nat.succ_pos _) sc.le pos bal
  simpa only [sc,S,prod_insert out] using res

theorem exponent_bound {a d k K : ℕ} {T : Finset ℕ} (ha : 0<a) (ka : k≤a) (dp : 0<d)
    (pr : ∀p∈T,p.Prime ∧ p≠2) (eq : (2^a+1)*(∏p∈T,(1+p))=2^(a+1-k)*d*(∏p∈T,p))
    (rank : T.card≤K) : a≤Nat.clog 2 (2*d*(K+1))*(2^(K+1)-1) := by
  have res := desk_bound ha ka dp pr eq
  have pos : 1≤∏p∈T,p := prod_pos (fun p hp => (pr p hp).1.pos)
  have bin : 2^a≤(2*d*(T.card+1))^(2^(T.card+1)-1) :=
    (Nat.le_mul_of_pos_right _ pos).trans res
  have sz : 2*d*(T.card+1)≤2*d*(K+1) := Nat.mul_le_mul_left _ (by omega)
  have kpow := Nat.pow_le_pow_right (by decide : 0<2) (show T.card+1≤K+1 by omega)
  have base := (Nat.clog_le_iff_le_pow (by decide : 1<2)).mp (le_refl (Nat.clog 2 (2*d*(K+1))))
  apply (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
  rw [pow_mul]
  exact bin.trans ((Nat.pow_le_pow_left (sz.trans base) _).trans
    (Nat.pow_le_pow_right (pow_pos (by decide) _) (Nat.sub_le_sub_right kpow _)))

theorem finite_desk_from_uniform_support (d k W : ℕ) (E : Set ℕ) (dp : 0<d)
    (witness : ∀a∈E,0<a ∧ k≤a ∧ ∃T:Finset ℕ,
      (∀p∈T,p.Prime ∧ p≠2) ∧
      (2^a+1)*(∏p∈T,(1+p))=2^(a+1-k)*d*(∏p∈T,p) ∧ T.card≤W) : E.Finite := by
  apply (Set.finite_Iic (Nat.clog 2 (2*d*(W+1))*(2^(W+1)-1))).subset
  intro a ae
  obtain ⟨ha,ka,T,pr,bal,rank⟩ := witness a ae
  exact exponent_bound ha ka dp pr bal rank

end FiniteEulerDenominators

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R2_H2_R1
open Finset
open scoped Classical

def H1 : Prop := ∀d k : ℕ, Odd d → 1<d → d<2^k → 2^k<2*d → 2≤d.primeFactors.card →
    (¬∃A : Finset ℕ, A⊆d.primeFactors ∧ 2^k*(∏q∈A,q)=d*(∏q∈A,(q+1))) →
    ∃W:ℕ, ∀ (a t m : ℕ) (T : Finset ℕ),
    let B := 2^(2^t)
    let S := T.filter (fun q => q∣2^a+1)
    let h := S.card-(∑q∈d.primeFactors,(d.factorization q-(2^a+1).factorization q))
    max 5 k≤a → d≤a → 1 < m → t=a.factorization 2 → m=ordCompl[2] a → Odd m → a=2^t*m →
    B+1∣2^a+1 → B+1<2^a+1 → d<B →
    (∀p∈T,p.Prime ∧ p≠2 ∧ ¬p∣d) →
    (2^a+1)*(∏p∈T,(1+p))=2^(a+1-k)*d*(∏p∈T,p) →
    (∑p∈T,(1+p).factorization 2)=a+1-k →
    (∀q:ℕ,q.Prime → q∣2^a+1 → ¬q∣d → q∈T ∧ (2^a+1).factorization q=1 ∧ ∀p∈T,¬q∣1+p) →
    (∃f:ℕ→ℕ, Set.InjOn f (S:Set ℕ) ∧ ∀q∈S,
      f q∈T.filter (fun p => (∀r∈T,¬r∣1+p) ∧ ((∃i:ℕ,1+p=2^i) ∨ ∃r∈d.primeFactors,r∣1+p)) ∧
      Relation.ReflTransGen (fun p r : ℕ => p∈T ∧ r∈T ∧ r∣1+p) q (f q)) →
    (0<h → h^2+1≤a+1-k) →
    (∀j∈m.divisors,∃q∈S, orderOf (2:ZMod q)=2^(t+1)*j ∧ ∀p∈T,¬q∣1+p) → m.divisors.card≤S.card → T.card≤W

def H2 : Prop := ∀d k : ℕ, Odd d → 1<d → d<2^k → 2^k<2*d → 2≤d.primeFactors.card →
    (¬∃A : Finset ℕ, A⊆d.primeFactors ∧ 2^k*(∏q∈A,q)=d*(∏q∈A,(q+1))) →
    ∀t:ℕ, ∃W:ℕ, ∀ (a m : ℕ) (T : Finset ℕ),
    let B := 2^(2^t)
    let S := T.filter (fun q => q∣2^a+1)
    let h := S.card-(∑q∈d.primeFactors,(d.factorization q-(2^a+1).factorization q))
    max 5 k≤a → d≤a → 1 < m → t=a.factorization 2 → m=ordCompl[2] a → Odd m → a=2^t*m →
    B+1∣2^a+1 → B+1<2^a+1 → B≤d →
    (∀p∈T,p.Prime ∧ p≠2 ∧ ¬p∣d) →
    (2^a+1)*(∏p∈T,(1+p))=2^(a+1-k)*d*(∏p∈T,p) →
    (∑p∈T,(1+p).factorization 2)=a+1-k →
    (∀q:ℕ,q.Prime → q∣2^a+1 → ¬q∣d → q∈T ∧ (2^a+1).factorization q=1 ∧ ∀p∈T,¬q∣1+p) →
    (∃f:ℕ→ℕ, Set.InjOn f (S:Set ℕ) ∧ ∀q∈S,
      f q∈T.filter (fun p => (∀r∈T,¬r∣1+p) ∧ ((∃i:ℕ,1+p=2^i) ∨ ∃r∈d.primeFactors,r∣1+p)) ∧
      Relation.ReflTransGen (fun p r : ℕ => p∈T ∧ r∈T ∧ r∣1+p) q (f q)) →
    (0<h → h^2+1≤a+1-k) →
    (∃E⊆m.divisors, B^E.card≤d ∧ (B-1)^(∑j∈E,j.totient)≤d ∧
      (∑j∈m.divisors \ E,j.totient)+(∑j∈E,j.totient)=m ∧
      (∀j∈(m.divisors \ E),∃q∈S, orderOf (2:ZMod q)=2^(t+1)*j ∧ ∀p∈T,¬q∣1+p) ∧ (m.divisors \ E).card≤S.card) → T.card≤W

section
theorem bounds_high (sol : H1) (d k : ℕ) (od : Odd d) (hd : 1<d) (dk : d<2^k) (kd : 2^k<2*d) 
    (card : 2≤d.primeFactors.card)
    (nr : ¬∃A : Finset ℕ,A⊆d.primeFactors ∧ 2^k*(∏q∈A,q)=d*(∏q∈A,(q+1))) :
    ∃ W:ℕ, ∀a:ℕ, a∈{a:ℕ | max 5 k≤a ∧ d≤a ∧ 1<ordCompl[2] a ∧ 
    2^(2^a.factorization 2)+1∣2^a+1 ∧ 2^(2^a.factorization 2)+1<2^a+1 ∧
    ∃T:Finset ℕ, (∀p∈T,p.Prime ∧ p≠2 ∧ ¬p∣d) ∧
    (2^a+1)*(∏p∈T,(1+p))=2^(a+1-k)*d*(∏p∈T,p) ∧
    (∑p∈T,(1+p).factorization 2)=a+1-k ∧ 
    ∀q:ℕ,q.Prime → q∣2^a+1 → ¬q∣d → q∈T ∧ (2^a+1).factorization q=1 ∧ ∀p∈T,¬q∣1+p} → d<2^(2^a.factorization 2) →
    ∃T:Finset ℕ, (∀p∈T,p.Prime ∧ p≠2 ∧ ¬p∣d) ∧
    (2^a+1)*(∏p∈T,(1+p))=2^(a+1-k)*d*(∏p∈T,p) ∧ T.card≤W := by
  classical
  obtain ⟨W,hW⟩ := sol d k od hd dk kd card nr
  refine ⟨W,?_⟩
  intro a h branch
  let t:=a.factorization 2
  obtain ⟨large,da,mm,bd,bl,T,sp,eq,va,sd⟩ := h
  let m:=ordCompl[2] a
  let B:=2^(2^t)
  have az : a≠0 := by omega
  have de : a=2^t*m := (Nat.ordProj_mul_ordCompl_eq_self a 2).symm
  have mo : Odd m := Nat.not_even_iff_odd.mp (fun he => (Nat.not_dvd_ordCompl Nat.prime_two az) (even_iff_two_dvd.mp he))
  obtain ⟨E,sub,ed,sz,each,count⟩ := SeedOrderLayers.certificates de mo (by omega : 0<d) sp eq sd
  have paths := ShiftedPrimeForest.inject_seed (by omega : d≠0) sp eq
  have budget := ShiftedPrimeForest.sharp_terminal_budget (by omega : d≠0) od sp eq va
  refine ⟨T,sp,eq,?_⟩
  have empty : E=∅ := by
    by_contra ne
    have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr ne)
    have l := Nat.le_self_pow pos.ne' B
    change B^E.card≤d at sz
    change d<B at branch
    omega
  subst E
  simp only [Finset.sdiff_empty] at each count
  refine hW a t m T large da mm rfl rfl mo de bd bl branch sp eq va sd paths budget ?_ count
  intro i hi
  obtain ⟨q,qt,qb,qo,ns⟩ := each i hi
  exact ⟨q,Finset.mem_filter.mpr ⟨qt,qb⟩,qo,ns⟩

theorem bounds_low (sol : H2) (d k : ℕ) (od : Odd d) (hd : 1<d) (dk : d<2^k) (kd : 2^k<2*d) 
    (card : 2≤d.primeFactors.card)
    (nr : ¬∃A : Finset ℕ,A⊆d.primeFactors ∧ 2^k*(∏q∈A,q)=d*(∏q∈A,(q+1))) (t : ℕ) :
    ∃ W:ℕ, ∀a:ℕ, a∈{a:ℕ | max 5 k≤a ∧ d≤a ∧ 1<ordCompl[2] a ∧ 
    2^(2^a.factorization 2)+1∣2^a+1 ∧ 2^(2^a.factorization 2)+1<2^a+1 ∧
    ∃T:Finset ℕ, (∀p∈T,p.Prime ∧ p≠2 ∧ ¬p∣d) ∧
    (2^a+1)*(∏p∈T,(1+p))=2^(a+1-k)*d*(∏p∈T,p) ∧
    (∑p∈T,(1+p).factorization 2)=a+1-k ∧ 
    ∀q:ℕ,q.Prime → q∣2^a+1 → ¬q∣d → q∈T ∧ (2^a+1).factorization q=1 ∧ ∀p∈T,¬q∣1+p} → a.factorization 2=t → 2^(2^t)≤d →
    ∃T:Finset ℕ, (∀p∈T,p.Prime ∧ p≠2 ∧ ¬p∣d) ∧
    (2^a+1)*(∏p∈T,(1+p))=2^(a+1-k)*d*(∏p∈T,p) ∧ T.card≤W := by
  classical
  obtain ⟨W,hW⟩ := sol d k od hd dk kd card nr t
  refine ⟨W,?_⟩
  intro a h ht branch
  subst t
  let t:=a.factorization 2
  obtain ⟨large,da,mm,bd,bl,T,sp,eq,va,sd⟩ := h
  let m:=ordCompl[2] a
  let B:=2^(2^t)
  have az : a≠0 := by omega
  have de : a=2^t*m := (Nat.ordProj_mul_ordCompl_eq_self a 2).symm
  have mo : Odd m := Nat.not_even_iff_odd.mp (fun he => (Nat.not_dvd_ordCompl Nat.prime_two az) (even_iff_two_dvd.mp he))
  obtain ⟨E,sub,ed,sz,each,count⟩ := SeedOrderLayers.certificates de mo (by omega : 0<d) sp eq sd
  have paths := ShiftedPrimeForest.inject_seed (by omega : d≠0) sp eq
  have budget := ShiftedPrimeForest.sharp_terminal_budget (by omega : d≠0) od sp eq va
  refine ⟨T,sp,eq,?_⟩
  obtain ⟨loss,sm⟩ := SeedOrderLayers.weighted_loss (by dsimp [B]; exact Nat.one_lt_two_pow (by positivity) : 1<B) mo (by omega : 0<d) sub ed
  apply hW a m T large da mm rfl rfl mo de bd bl branch sp eq va sd paths budget
  refine ⟨E,sub,sz,loss,sm,?_,count⟩
  intro i hi
  obtain ⟨q,qt,qb,qo,ns⟩ := each i hi
  exact ⟨q,Finset.mem_filter.mpr ⟨qt,qb⟩,qo,ns⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R2.H2 := by
  classical
  intro high_case low_case d k od hd dk kd card no
  obtain ⟨U,upper⟩ := bounds_high high_case d k od hd dk kd card no
  choose W lower using bounds_low low_case d k od hd dk kd card no
  let M := max U ((Finset.range (d+1)).sup W)
  apply FiniteEulerDenominators.finite_desk_from_uniform_support d k M _ (by omega)
  intro a ha
  have lo := ha.1
  refine ⟨by omega,by omega,?_⟩
  by_cases high : d<2^(2^a.factorization 2)
  · obtain ⟨T,pr,bal,lim⟩ := upper a ha high
    exact ⟨T,fun p hp => ⟨(pr p hp).1,(pr p hp).2.1⟩,bal,lim.trans (le_max_left ..)⟩
  · have lt1 := Nat.lt_pow_self (n:=a.factorization 2) (by decide : 1<2)
    have lt2 := Nat.lt_pow_self (n:=2^a.factorization 2) (by decide : 1<2)
    have tk : a.factorization 2∈Finset.range (d+1) := Finset.mem_range.mpr (by omega)
    obtain ⟨T,pr,bal,lim⟩ := lower (a.factorization 2) a ha rfl (Nat.le_of_not_gt high)
    exact ⟨T,fun p hp => ⟨(pr p hp).1,(pr p hp).2.1⟩,bal,
      lim.trans ((Finset.le_sup (f:=W) tk).trans (le_max_right ..))⟩

private theorem finite_support (h : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R2.H2) :
    ∀ d k : ℕ, Odd d → 1 < d → d < 2 ^ k → 2 ^ k < 2 * d →
    2 ≤ d.primeFactors.card →
    (¬ ∃ A : Finset ℕ, A ⊆ d.primeFactors ∧
      2 ^ k * (∏ q ∈ A, q) = d * (∏ q ∈ A, (q + 1))) →
    ∃ W : ℕ, ∀ (a : ℕ) (T : Finset ℕ), max 5 k ≤ a → d ≤ a → 1 < ordCompl[2] a →
      2 ^ (2 ^ a.factorization 2) + 1 ∣ 2 ^ a + 1 →
      2 ^ (2 ^ a.factorization 2) + 1 < 2 ^ a + 1 →
      (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ ¬ p ∣ d) →
      (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * d * (∏ p ∈ T, p) →
      (∑ p ∈ T, (1 + p).factorization 2 = a + 1 - k) →
      (∀ q : ℕ, q.Prime → q ∣ 2 ^ a + 1 → ¬ q ∣ d →
        q ∈ T ∧ (2 ^ a + 1).factorization q = 1 ∧ ∀ p ∈ T, ¬ q ∣ 1 + p) →
      T.card ≤ W := by
  intro d k od d1 dk kd rank exc
  obtain ⟨M,limit⟩ := (h d k od d1 dk kd rank exc).bddAbove
  refine ⟨M+1,?_⟩
  intro a T ak da part fdiv flt pr bal two seed
  have ab : a≤M := limit ⟨ak,da,part,fdiv,flt,T,pr,bal,two,seed⟩
  have cost : ∀p∈T, 1≤(1+p).factorization 2 := by
    intro p pm
    obtain ⟨v,hv⟩ := (pr p pm).1.odd_of_ne_two (pr p pm).2.1
    exact Nat.prime_two.factorization_pos_of_dvd (by omega) ⟨v+1,by omega⟩
  have number : T.card≤∑ p ∈ T, (1+p).factorization 2 :=
    calc T.card = ∑ _ ∈ T, 1 := by simp
         _ ≤ _ := Finset.sum_le_sum cost
  omega

theorem necessary (parent : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R2.H2) : H1 ∧ H2 := by
  constructor <;> intro d k od d1 dk kd rank exc
  · obtain ⟨M,work⟩ := finite_support parent d k od d1 dk kd rank exc
    refine ⟨M,?_⟩
    intro a t m T B S count ak da mo te me _ _ fdiv flt _ pr bal two seed _ _ _ _
    have eq : B=2^(2^a.factorization 2) := by dsimp [B]; rw [te]
    exact work a T ak da (me ▸ mo) (eq ▸ fdiv) (eq ▸ flt) pr bal two seed
  · intro t
    obtain ⟨M,work⟩ := finite_support parent d k od d1 dk kd rank exc
    refine ⟨M,?_⟩
    intro a m T B S count ak da mo te me _ _ fdiv flt _ pr bal two seed _ _ _
    have eq : B=2^(2^a.factorization 2) := by dsimp [B]; rw [te]
    exact work a T ak da (me ▸ mo) (eq ▸ fdiv) (eq ▸ flt) pr bal two seed

end

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R2_H2_R1
