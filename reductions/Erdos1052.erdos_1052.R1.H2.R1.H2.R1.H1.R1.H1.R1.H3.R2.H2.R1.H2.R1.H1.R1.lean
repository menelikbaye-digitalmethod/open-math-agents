import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H2_R1
import Mathlib

/-! Jacklarmer isolated a bounded subproduct exceeding the threshold. An empty interval separates this subproduct from the remaining repeated primes. The unitary identity and multiplicative orders constrain transfers across that interval. -/
-- uses note #290706

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H2_R1_H1_R1
open Finset
open scoped BigOperators Classical

/-- A finite set of size at most h leaves an empty interval among h+1 successive intervals. -/
lemma gap_interval (S : Finset ℕ) (f : ℕ → ℕ) (grow : ∀ b, b ≤ f b)
    (start h : ℕ) (size : S.card ≤ h) :
    ∃ b : ℕ, start ≤ b ∧ b ≤ f^[h] start ∧ ∀ q ∈ S, b < q → f b < q := by
  classical
  induction h generalizing start S with
  | zero =>
    have empty : S=∅ := card_eq_zero.mp (by omega)
    exact ⟨start,le_rfl,le_rfl,by simp [empty]⟩
  | succ h ih =>
    by_cases free : ∀ q ∈ S, start < q → f start < q
    · refine ⟨start,le_rfl,?_,free⟩
      exact Function.id_le_iterate_of_id_le grow _ _
    push Not at free
    obtain ⟨q,qs,lo,hi⟩ := free
    obtain ⟨b,lb,ub,sep⟩ := ih (S.erase q) (f start)
      (by rw [card_erase_of_mem qs]; omega)
    refine ⟨b,(grow start).trans lb,?_,?_⟩
    · simpa only [Function.iterate_succ_apply] using ub
    · intro p ps bp
      exact sep p (mem_erase.mpr ⟨by omega,ps⟩) bp

/-- The product excess over a tail above K is at most (6^s-1)/K. -/
lemma tail_excess (S : Finset ℕ) (K : ℕ) (kp : 1 ≤ K) (tail : ∀ q ∈ S, K ≤ q) :
    (K : ℚ) * ((∏ q∈S, (1+5/(q:ℚ)))-1) ≤ 6^S.card-1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S fresh ih =>
    have k1 : (1:ℚ) ≤ K := by exact_mod_cast kp
    have bound := ih (fun q hq => tail q (mem_insert_of_mem hq))
    have pk : (K:ℚ) ≤ p := by exact_mod_cast tail p (mem_insert_self ..)
    let P : ℚ := ∏ q∈S, (1+5/(q:ℚ))
    change (K:ℚ)*(P-1) ≤ 6^S.card-1 at bound
    have ne : (0:ℚ)<p := by linarith
    have ww : 1 ≤ P := by
      apply one_le_prod
      intro q hq
      have qk := tail q (mem_insert_of_mem hq)
      have h : 0 ≤ 5/(q:ℚ) := by positivity
      linarith
    have base : P ≤ 6^S.card := by nlinarith [mul_nonneg (sub_nonneg.mpr k1) (sub_nonneg.mpr ww)]
    have small : (K:ℚ) * (5/(p:ℚ)) ≤ 5 := by
      rw [←mul_div_assoc,div_le_iff₀ ne]
      linarith
    have extra := mul_le_mul_of_nonneg_right small (show 0≤P by linarith)
    rw [prod_insert fresh,card_insert_of_notMem fresh,pow_succ]
    change (K:ℚ)*((1+5/(p:ℚ))*P-1) ≤ 6^S.card*6-1
    nlinarith only [bound,extra,base]

lemma product_odd (S : Finset ℕ) (h : ∀ p∈S, Odd p) : Odd (∏ p∈S,p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S fresh ih =>
    rw [prod_insert fresh]
    exact (h p (mem_insert_self ..)).mul (ih (fun q hq => h q (mem_insert_of_mem hq)))

/-- An odd denominator cannot realize 2501/2500, and gives a one-unit gap below it. -/
lemma rational_gap (S : Finset ℕ) (odd : ∀ q∈S, Odd q) :
    let U := ∏ q∈S, (q+5)
    let V := ∏ q∈S, q
    (∏ q∈S, (1+5/(q:ℚ))) = (U:ℚ)/V ∧
    (2501*V ≤ 2500*U → 2501*V < 2500*U) := by
  classical
  intro U V
  have vd : Odd V := product_odd S odd
  constructor
  · dsimp [U,V]
    push_cast
    rw [← Finset.prod_div_distrib]
    apply prod_congr rfl
    intro q hq
    have q0 : (q:ℚ)≠0 := by
      obtain ⟨k,hk⟩ := odd q hq
      exact_mod_cast (show q≠0 by omega)
    field_simp
  · intro h
    refine lt_of_le_of_ne h ?_
    intro eq
    have left : Odd (2501*V) := (by decide : Odd 2501).mul vd
    obtain ⟨k,hk⟩ := left
    omega

/-- An absolute cutoff retains the strict product inequality and also leaves an interval
wide enough to contain every power shift of a core prime with exponent at most b. -/
lemma separated_core (S : Finset ℕ) (cap : S.card ≤ 20) (odd : ∀ q∈S, Odd q)
    (thick : (2501/2500 : ℚ) < ∏ q∈S, (1+5/(q:ℚ))) :
    let f := fun b : ℕ => b + (b+1)^(b+1) + 5002*(b+1)^20*6^20 + 1
    ∃ b : ℕ, 250100 ≤ b ∧ b ≤ f^[20] 250100 ∧
      (∀ q∈S, b<q → f b<q) ∧
      (2501/2500 : ℚ) < ∏ q ∈ S.filter (· ≤ b), (1+5/(q:ℚ)) := by
  classical
  intro f
  obtain ⟨b,base,top,sep⟩ := gap_interval S f (fun x => by dsimp [f]; omega) 250100 20 cap
  refine ⟨b,base,top,sep,?_⟩
  let C := S.filter (· ≤ b)
  let T := S \ C
  let U := ∏ q∈C, (q+5)
  let V := ∏ q∈C, q
  let W : ℚ := ∏ q∈T, (1+5/(q:ℚ))
  have sub : C ⊆ S := filter_subset ..
  have rat := rational_gap C (fun q hq => odd q (sub hq))
  have ve : 0<V := Finset.prod_pos (fun q hq => (odd q (sub hq)).pos)
  have vr : (0:ℚ)<V := by exact_mod_cast ve
  have eq : (∏ q∈S, (1+5/(q:ℚ))) = W*((U:ℚ)/V) := by rw [←rat.1]; exact (prod_sdiff sub).symm
  have vbound : V ≤ (b+1)^20 := by
    calc V ≤ ∏ _q∈C, (b+1) := prod_le_prod' fun q hq => ((mem_filter.mp hq).2).trans (Nat.le_succ b)
         _ = (b+1)^C.card := by simp
         _ ≤ (b+1)^20 := Nat.pow_le_pow_right (Nat.succ_pos _) ((card_le_card sub).trans cap)
  have kp : 1 ≤ f b := by dsimp [f]; omega
  have tail := tail_excess T (f b) kp (by
    intro q hq
    obtain ⟨qs,qc⟩ := mem_sdiff.mp hq
    exact (sep q qs (by by_contra! small; exact qc (mem_filter.mpr ⟨qs,small⟩))).le)
  change (f b:ℚ)*(W-1) ≤ 6^T.card-1 at tail
  have tc : T.card ≤ 20 := (card_le_card (sdiff_subset : T ⊆ S)).trans cap
  have steps : (6:ℚ)^T.card ≤ 6^20 := pow_le_pow_right₀ (by norm_num) tc
  have kpos : (0:ℚ)<f b := by exact_mod_cast (show 0<f b by omega)
  by_contra! small
  change (∏ q∈C, (1+5/(q:ℚ))) ≤ 2501/2500 at small
  rw [rat.1,div_le_div_iff₀ vr (by norm_num)] at small
  have weak : 2500*U ≤ 2501*V := by exact_mod_cast (by linarith only [small] : (2500:ℚ)*U ≤ 2501*V)
  have sharp : 2500*U+1 ≤ 2501*V := by
    by_contra! no
    have strict := rat.2 (show 2501*V ≤ 2500*U by omega)
    omega
  have budget : (2500*U)*6^20 ≤ f b := by
    have w := Nat.mul_le_mul_right (6^20) (weak.trans (Nat.mul_le_mul (by decide : 2501≤5002) vbound))
    dsimp [f]
    omega
  have br : (2500*(U:ℚ))*6^20 ≤ f b := by exact_mod_cast budget
  have sr : 2500*(U:ℚ)+1 ≤ 2501*V := by exact_mod_cast sharp
  rw [eq] at thick
  have high : 2501*(V:ℚ) < 2500*U*W := by
    rw [←mul_div_assoc,div_lt_div_iff₀ (by norm_num) vr] at thick
    linarith only [thick]
  have bound : W-1 ≤ (6:ℚ)^20/(f b) := (le_div_iff₀ kpos).mpr (by linarith only [tail,steps])
  have hi := mul_le_mul_of_nonneg_left bound (by positivity : (0:ℚ) ≤ 2500*U)
  rw [←mul_div_assoc] at hi
  have one := (div_le_one kpos).mpr br
  nlinarith only [high,sr,hi,one]

/-- Outside a group of repeated primes, its odd shift factors have unit valuation
and no second supplier unless a shift feeds a repeated prime outside that group. -/
lemma closed_rows {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (S C : Finset ℕ)
    (members : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (sub : C⊆S) (closed : ∀ q∈C, ∀ z∈S, z∉C → ¬z∣1+q^n.factorization q) :
    let w := fun q : ℕ => 1+q^n.factorization q
    let P := ∏ q∈C,w q
    let W := ∏ q∈n.primeFactors \ C,w q
    ∀ z∈P.primeFactors, z≠2 → z∉C →
      z∈n.primeFactors ∧ P.factorization z=1 ∧ n.factorization z=1 ∧ ¬z∣W := by
  classical
  intro w P W z zp z2 zc
  have prime := Nat.prime_of_mem_primeFactors zp
  have divides := Nat.dvd_of_mem_primeFactors zp
  have incl : C ⊆ n.primeFactors := by
    intro q hq
    obtain ⟨qp,_,qs⟩ := (members q).mp (sub hq)
    exact Nat.mem_primeFactors.mpr ⟨qp,(dvd_pow_self q (by decide : 2≠0)).trans qs,hn.2.ne'⟩
  have bal : W*P=2*n := (prod_sdiff incl).trans
    ((OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hn.2.ne').symm.trans
      (OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn).2)
  have df : z∣2*n := bal ▸ dvd_mul_of_dvd_right divides W
  have dn := (prime.dvd_mul.mp df).resolve_left fun h => z2 ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp h)
  have zf := Nat.mem_primeFactors.mpr ⟨prime,dn,hn.2.ne'⟩
  have simple : z∉S := by
    intro zs
    obtain ⟨q,qc,dq⟩ := (prime.prime.dvd_finsetProd_iff w).mp divides
    exact closed q qc z zs zc dq
  have zo : n.factorization z=1 := by
    have pos := prime.factorization_pos_of_dvd hn.2.ne' dn
    by_contra h
    exact simple ((members z).mpr ⟨prime,z2,(prime.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
  have nz (q : ℕ) : w q≠0 := by dsimp [w]; positivity
  have p0 : P≠0 := prod_ne_zero_iff.mpr (fun q _ => nz q)
  have w0 : W≠0 := prod_ne_zero_iff.mpr (fun q _ => nz q)
  have eq := congrArg (fun v : ℕ => v.factorization z) bal
  rw [Nat.factorization_mul w0 p0,Nat.factorization_mul (by decide) hn.2.ne',
    Finsupp.add_apply,Finsupp.add_apply,Nat.prime_two.factorization,Finsupp.single_apply,if_neg z2.symm,zero_add,zo] at eq
  have pos := prime.factorization_pos_of_dvd p0 divides
  exact ⟨zf,by omega,zo,fun dw => by have h := prime.factorization_pos_of_dvd w0 dw; omega⟩

/-- Any prime dividing one plus a prime power detects the full dyadic part of its exponent. -/
lemma donor_order {z e t : ℕ} (tp : t.Prime) (t2 : t≠2) (ep : 0<e) (hit : t ∣ 1+z^e) :
    2^(e.factorization 2+1) ∣ t-1 := by
  let : Fact t.Prime := ⟨tp⟩
  have two : (2:ZMod t)≠0 := by
    intro hz
    exact t2 ((Nat.prime_dvd_prime_iff_eq tp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 t).mp (by simpa using hz)))
  have mod := (ZMod.natCast_eq_zero_iff _ t).mpr hit
  push_cast at mod
  have zn : (z : ZMod t) ≠ 0 := by
    intro zero
    simp [zero,zero_pow ep.ne'] at mod
  let b := e.factorization 2
  let h := e / 2^b
  have decomposition : 2^b*h=e := Nat.mul_div_cancel' (Nat.ordProj_dvd e 2)
  let g := (z:ZMod t)^h
  have minus : g^(2^b) = -1 := by
    dsimp [g]
    rw [←pow_mul,Nat.mul_comm h,decomposition]
    linear_combination mod
  have high : orderOf g ∣ 2^(b+1) := orderOf_dvd_of_pow_eq_one (by rw [pow_succ,pow_mul,minus]; norm_num)
  obtain ⟨i,le,ord⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp high
  have full : i=b+1 := by
    by_contra ne
    have dv : orderOf g ∣ 2^b := ord ▸ pow_dvd_pow 2 (show i≤b by omega)
    have eq := orderOf_dvd_iff_pow_eq_one.mp dv
    exact two (by linear_combination minus-eq)
  have hdiv := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one (pow_ne_zero h zn))
  change orderOf g ∣ t-1 at hdiv
  rwa [ord,full] at hdiv


/-- With a sufficiently large Fermat index, the separated core misses the binary seed.
A transfer across the gap forces a large exponent and the corresponding dyadic order. -/
lemma transfer_alternatives {n r : ℕ} (S : Finset ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
    (members : ∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (cap : S.card ≤ 20)
    (thick : (2501/2500 : ℚ) < ∏ q∈S,(1+5/(q:ℚ))) (rs : r∈S) (small : r<250100)
    (anchor : let t := (padicValNat 2 n).factorization 2
      ∃ z∈S, z%3=2 ∧ z∣2^(2^t)+1 ∧ orderOf (2:ZMod z)=2^(t+1)) :
    let f := fun b : ℕ => b+(b+1)^(b+1)+5002*(b+1)^20*6^20+1
    let t := (padicValNat 2 n).factorization 2
    f^[20] 250100 < t →
    ∃ b ≤ f^[20] 250100, let C := S.filter (· ≤ b)
      let w := fun q : ℕ => 1+q^n.factorization q
      let P := ∏ q∈C,w q
      let W := ∏ q∈n.primeFactors \ C,w q
      r∈C ∧ (2501/2500 : ℚ) < ∏ q∈C,(1+5/(q:ℚ)) ∧
      (∀ q∈C, ¬q∣1+2^padicValNat 2 n) ∧ (∀ q∈S\C, f b<q) ∧
      (∃ z∈S\C, z%3=2 ∧ z∣2^(2^t)+1 ∧ orderOf (2:ZMod z)=2^(t+1)) ∧
      ((∀ z∈P.primeFactors, z≠2 → z∉C →
        z∈n.primeFactors ∧ P.factorization z=1 ∧ n.factorization z=1 ∧ ¬z∣W) ∨
       ∃ q∈C, ∃ z∈S\C, b<n.factorization q ∧ (b+1)^(b+1)<z ∧ z∣w q ∧
         2^((n.factorization q).factorization 2+1)∣z-1) := by
  classical
  intro f t high
  obtain ⟨b,base,ub,sep,heavy⟩ := separated_core S cap
    (fun q hq => ((members q).mp hq).1.odd_of_ne_two ((members q).mp hq).2.1) thick
  let C := S.filter (· ≤ b)
  have bt : b < t := lt_of_le_of_lt ub high
  have rc : r∈C := mem_filter.mpr ⟨rs,by omega⟩
  have gap (q : ℕ) (hq : q∈S\C) : f b<q :=
    sep q (mem_sdiff.mp hq).1 (by by_contra! z; exact (mem_sdiff.mp hq).2 (mem_filter.mpr ⟨(mem_sdiff.mp hq).1,z⟩))
  have smallCore (q : ℕ) (qc : q∈C) : q≤b := (mem_filter.mp qc).2
  have level : t<2^(t+1) := by have := Nat.lt_two_pow_self (n:=t+1); omega
  have seedFree (q : ℕ) (qc : q∈C) : ¬q∣1+2^padicValNat 2 n := by
    intro hit
    obtain ⟨qp,q2,_⟩ := (members q).mp (mem_filter.mp qc).1
    by_cases zero : padicValNat 2 n=0
    · simp [t,zero] at high
    have a := donor_order qp q2 (Nat.pos_of_ne_zero zero) hit
    change 2^(t+1)∣q-1 at a
    have low := Nat.le_of_dvd (by have := qp.two_le; omega : 0<q-1) a
    exact (not_lt_of_ge (low.trans (Nat.sub_le q 1))) ((smallCore q qc).trans_lt (bt.trans level))
  obtain ⟨z,zs,zm,zd,zo⟩ := anchor
  have zp := ((members z).mp zs).1
  let : Fact z.Prime := ⟨zp⟩
  have two : (2:ZMod z)≠0 := by
    intro h
    have dv := (ZMod.natCast_eq_zero_iff 2 z).mp (by simpa using h)
    exact ((members z).mp zs).2.1 ((Nat.prime_dvd_prime_iff_eq zp Nat.prime_two).mp dv)
  have d := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one two)
  change orderOf (2:ZMod z)∣z-1 at d
  rw [zo] at d
  have lower := Nat.le_of_dvd (by have := zp.two_le; omega : 0<z-1) d
  have outside : z∈S\C := mem_sdiff.mpr ⟨zs,fun qc =>
    (not_lt_of_ge (lower.trans (Nat.sub_le z 1))) ((smallCore z qc).trans_lt (bt.trans level))⟩
  refine ⟨b,ub,rc,heavy,seedFree,gap,⟨z,outside,zm,zd,zo⟩,?_⟩
  by_cases closed : ∀ q∈C, ∀ s∈S, s∉C → ¬s∣1+q^n.factorization q
  · exact Or.inl (closed_rows hn S C members (filter_subset ..) closed)
  push Not at closed
  obtain ⟨q,qc,s,ss,sc,hit⟩ := closed
  have far := gap s (mem_sdiff.mpr ⟨ss,sc⟩)
  have powBound : (b+1)^(b+1)+1 ≤ f b := by dsimp [f]; omega
  have prime := ((members q).mp (mem_filter.mp qc).1).1
  have qn := (dvd_pow_self q (by decide : 2≠0)).trans (((members q).mp (mem_filter.mp qc).1).2.2)
  have ep := prime.factorization_pos_of_dvd hn.2.ne' qn
  have exp : b<n.factorization q := by
    by_contra! short
    have a := Nat.pow_le_pow_left (Nat.le_succ_of_le (smallCore q qc)) (n.factorization q)
    have k := Nat.pow_le_pow_right (Nat.succ_pos b) (show n.factorization q≤b+1 by omega)
    have sm := Nat.le_of_dvd (by positivity : 0<1+q^n.factorization q) hit
    have bound : s ≤ (b+1)^(b+1)+1 := calc
      s ≤ 1+q^n.factorization q := sm
      _ ≤ 1+(b+1)^(b+1) := Nat.add_le_add_left (a.trans k) 1
      _ = _ := Nat.add_comm ..
    exact (not_lt_of_ge (bound.trans powBound)) far
  exact Or.inr ⟨q,qc,s,mem_sdiff.mpr ⟨ss,sc⟩,exp,by omega,hit,
    donor_order ((members s).mp ss).1 ((members s).mp ss).2.1 ep hit⟩

/-- Bound the Fermat index for each fixed cutoff when every odd factor outside the core is simple and has no further supplier. -/
def H1 : Prop :=
  ∀ r : ℕ, r < 250100 → ∀ b : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 → r ∈ S →
    (¬ r ∣ 2 ^ padicValNat 2 n + 1) →
    let D := n.primeFactors.filter fun p => p ≠ 2 ∧ p ≠ r ∧ r ∣ p^(n.factorization p % (r-1))+1
    (∃ p, D = {p} ∧ ¬ r ∣ n.factorization p ∧ n.factorization r = padicValNat r (p^(r-1)-1) ∧
      (p ∉ S → 2*r^(n.factorization r) ∣ p+1)) → let t := (padicValNat 2 n).factorization 2
    let C := S.filter (· ≤ b)
    let w := fun q : ℕ => 1+q^n.factorization q
    let P := ∏ q∈C,w q
    let W := ∏ q∈n.primeFactors \ C,w q
    r∈C → (2501/2500 : ℚ) < ∏ q∈C,(1+5/(q:ℚ)) →
    (∀ q∈C, ¬q∣1+2^padicValNat 2 n) →
    (∀ q∈S\C, b+(b+1)^(b+1)+5002*(b+1)^20*6^20+1<q) →
    (∃ z∈S\C, z%3=2 ∧ z∣2^(2^t)+1 ∧ orderOf (2:ZMod z)=2^(t+1)) →
    (∀ z∈P.primeFactors, z≠2 → z∉C →
      z∈n.primeFactors ∧ P.factorization z=1 ∧ n.factorization z=1 ∧ ¬z∣W) → t ≤ A

/-- Bound the Fermat index for each fixed cutoff when a small repeated prime supplies a repeated prime across the gap. -/
def H2 : Prop :=
  ∀ r : ℕ, r < 250100 → ∀ b : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 → r ∈ S →
    (¬ r ∣ 2 ^ padicValNat 2 n + 1) →
    let D := n.primeFactors.filter fun p => p ≠ 2 ∧ p ≠ r ∧ r ∣ p^(n.factorization p % (r-1))+1
    (∃ p, D = {p} ∧ ¬ r ∣ n.factorization p ∧ n.factorization r = padicValNat r (p^(r-1)-1) ∧
      (p ∉ S → 2*r^(n.factorization r) ∣ p+1)) → let t := (padicValNat 2 n).factorization 2
    let C := S.filter (· ≤ b)
    let w := fun q : ℕ => 1+q^n.factorization q
    r∈C → (2501/2500 : ℚ) < ∏ q∈C,(1+5/(q:ℚ)) →
    (∀ q∈C, ¬q∣1+2^padicValNat 2 n) →
    (∀ q∈S\C, b+(b+1)^(b+1)+5002*(b+1)^20*6^20+1<q) →
    (∃ z∈S\C, z%3=2 ∧ z∣2^(2^t)+1 ∧ orderOf (2:ZMod z)=2^(t+1)) →
    (∃ q∈C, ∃ z∈S\C, b<n.factorization q ∧ (b+1)^(b+1)<z ∧ z∣w q ∧
      2^((n.factorization q).factorization 2+1)∣z-1) → t ≤ A

/-- Each fixed-cutoff statement follows from the registered parent. -/
theorem converse (parent : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H2_R1.H1) : H1 ∧ H2 := by
  constructor <;> intro r small b <;> obtain ⟨A,bound⟩ := parent r small <;> refine ⟨A,?_⟩
  · intro n hn rep S members sizes upper four d3 d5 d7 d19 enlarge sixteen phase d31 clean d223 d991 d1783 low thick cap rs nonseed D only t C w P W _ _ _ _ seed _
    obtain ⟨z,zo,rest⟩ := seed
    exact bound n hn rep S members sizes upper four d3 d5 d7 d19 enlarge sixteen phase d31 clean d223 d991 d1783 low thick cap rs nonseed only ⟨z,(mem_sdiff.mp zo).1,rest⟩
  · intro n hn rep S members sizes upper four d3 d5 d7 d19 enlarge sixteen phase d31 clean d223 d991 d1783 low thick cap rs nonseed D only t C w _ _ _ _ seed _
    obtain ⟨z,zo,rest⟩ := seed
    exact bound n hn rep S members sizes upper four d3 d5 d7 d19 enlarge sixteen phase d31 clean d223 d991 d1783 low thick cap rs nonseed only ⟨z,(mem_sdiff.mp zo).1,rest⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H2_R1.H1 := by
  classical
  intro one two r small
  choose A ha using one r small
  choose B hb using two r small
  let f := fun b : ℕ => b+(b+1)^(b+1)+5002*(b+1)^20*6^20+1
  let K := f^[20] 250100
  let L := ∑ b ∈ range (K+1), (A b+B b)
  refine ⟨max K L,?_⟩
  intro n hn rep S members sizes upper four d3 d5 d7 d19 enlarge sixteen phase d31 clean d223 d991 d1783 low thick cap rs nonseed D only t anchor
  by_cases lowIndex : t≤K
  · exact lowIndex.trans (le_max_left ..)
  obtain ⟨b,band,rc,heavy,free,gap,far,alt⟩ :=
    transfer_alternatives S hn members cap thick rs small anchor (lt_of_not_ge lowIndex)
  have term : A b+B b ≤ L := single_le_sum (fun i (_ : i∈range (K+1)) => Nat.zero_le (A i+B i))
    (mem_range.mpr (Nat.lt_succ_of_le band))
  rcases alt with separate | crossing
  · have h := ha b n hn rep S members sizes upper four d3 d5 d7 d19 enlarge sixteen phase d31 clean d223 d991 d1783 low thick cap rs nonseed only rc heavy free gap far separate
    exact (((h.trans (Nat.le_add_right _ _)).trans term).trans (le_max_right ..))
  · have h := hb b n hn rep S members sizes upper four d3 d5 d7 d19 enlarge sixteen phase d31 clean d223 d991 d1783 low thick cap rs nonseed only rc heavy free gap far crossing
    exact (((h.trans (Nat.le_add_left _ _)).trans term).trans (le_max_right ..))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1_H2_R1_H1_R1
