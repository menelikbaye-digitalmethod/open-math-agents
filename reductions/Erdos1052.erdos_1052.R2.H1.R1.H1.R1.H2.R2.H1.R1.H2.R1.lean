import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2_H1_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! In the product formula of M. V. Subbarao and L. J. Warren, a prime p
occurs once in the binary component and again in an odd component Y=q^e.
If there is no third source for p, then U=p^(v_p(n)-1) divides Y+1.
Write Y=V W with W the q-part of X+1 and X=p^v_p(n). The other
components must supply V. For p ≥ 7, V exceeds twice p^(v_p(n)-2),
and three times that power when q is one modulo four. We identify
these sources and apply Gauss’s quadratic reciprocity to mutual divisibility. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1

open Finset
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R2 (sum_udiv_eq_prod sum_udiv_of_isUnitaryPerfect)

/-- Two internal transfers divide both XY and (X+1)(Y+1), hence their product
divides X+Y+1. Comparing the resulting gap with Y+1 ≥ mU bounds the external
q-part V, even if its individual external sources are unknown. -/
theorem pair_gap {p X Y U V W m : ℕ} (up : 0<U) (mp : 0 < m)
    (xp : X=p*U) (yp : Y=V*W) (fromY : U ∣ Y+1) (fromX : W ∣ X+1)
    (lower : m*U ≤ Y+1) :
    U*W ∣ X+Y+1 ∧ m*U ≤ (p+m)*V+1 ∧
      ((X+Y+1)/(U*W))*(m*U-1) ≤ (p+m)*V := by
  have into : U*W ∣ (Y+1)*(X+1) := Nat.mul_dvd_mul fromY fromX
  have toXY : U*W ∣ X*Y := ⟨p*V,by rw [xp,yp]; ring⟩
  have plus : X*Y+(X+Y+1)=(Y+1)*(X+1) := by ring
  have gap := (Nat.dvd_add_iff_right toXY).mpr (plus ▸ into)
  let G := (X+Y+1)/(U*W)
  have eqG : G*(U*W)=X+Y+1 := Nat.div_mul_cancel gap
  have gp : 0<G := by
    by_contra! z
    rw [Nat.le_zero.mp z,zero_mul] at eqG
    omega
  have exactSize : G*(U*Y)=V*(X+Y+1) := by
    calc G*(U*Y)=V*(G*(U*W)) := by rw [yp]; ring
         _ = _ := by rw [eqG]
  have mu : 0 < m*U := Nat.mul_pos mp up
  have pred : m*U-1+1=m*U := by omega
  have cross : (m*U-1)*(X+Y+1) ≤ (p+m)*(U*Y) := by
    have h := Nat.mul_le_mul_left (p*U+1) lower
    have e := congrArg (fun z : ℕ => z*(p*U+Y+1)) pred
    rw [xp]
    nlinarith only [h,e]
  have final : (G*(m*U-1))*(X+Y+1) ≤ ((p+m)*V)*(X+Y+1) := by
    calc _ = G*((m*U-1)*(X+Y+1)) := by ring
         _ ≤ G*((p+m)*(U*Y)) := Nat.mul_le_mul_left G cross
         _ = (p+m)*(G*(U*Y)) := by ring
         _ = _ := by rw [exactSize]; ring
  have sharp := Nat.le_of_mul_le_mul_right final (by omega : 0<X+Y+1)
  have weak := (Nat.le_mul_of_pos_left (m*U-1) gp).trans sharp
  exact ⟨gap,by omega,sharp⟩

/-- At an odd target, the valuations in the binary component, the two
selected odd components and the product of all other odd components add
to its exponent. A component never supplies its own prime. -/
theorem pair_ledger {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (pS : p ∈ n.primeFactors) (qS : q ∈ n.primeFactors) (two : 2 ∈ n.primeFactors)
    (p2 : p≠2) (q2 : q≠2) (different : p≠q) :
    let F := fun r : ℕ => r^(n.factorization r)+1
    let T := ((n.primeFactors.erase 2).erase p).erase q
    let D := ∏ r ∈ T, F r
    n.factorization p = (F 2).factorization p + (F q).factorization p + D.factorization p ∧
    n.factorization q = (F 2).factorization q + (F p).factorization q + D.factorization q := by
  intro F T D
  have pp := Nat.prime_of_mem_primeFactors pS
  have qp := Nat.prime_of_mem_primeFactors qS
  have base : ∏ r ∈ n.primeFactors, F r = 2*n := by
    simpa only [F,Nat.add_comm _ 1] using (sum_udiv_eq_prod hn.2.ne').symm.trans (sum_udiv_of_isUnitaryPerfect hn).2
  have pT := mem_erase.mpr ⟨p2,pS⟩
  have qT := mem_erase.mpr ⟨different.symm,mem_erase.mpr ⟨q2,qS⟩⟩
  have product : F 2*(F p*(F q*D))=2*n := by
    change F 2*(F p*(F q*∏ r ∈ ((n.primeFactors.erase 2).erase p).erase q,F r))=2*n
    rwa [mul_prod_erase _ _ qT,mul_prod_erase _ _ pT,mul_prod_erase _ _ two]
  have fp (r) : 0<F r := Nat.succ_pos _
  have dp : 0<D := prod_pos (fun r _ => fp r)
  have sum (r : ℕ) (rp : r.Prime) (r2 : r≠2) :
      n.factorization r=(F 2).factorization r+(F p).factorization r+(F q).factorization r+D.factorization r := by
    have h := congrArg (fun z : ℕ => z.factorization r) product
    have bin : (2:ℕ).factorization r=0 := Nat.factorization_eq_zero_of_not_dvd
      (fun hr => r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp hr))
    change (F 2*(F p*(F q*D))).factorization r=(2*n).factorization r at h
    rw [Nat.factorization_mul (fp 2).ne' (Nat.mul_pos (fp p) (Nat.mul_pos (fp q) dp)).ne',
      Nat.factorization_mul (fp p).ne' (Nat.mul_pos (fp q) dp).ne',
      Nat.factorization_mul (fp q).ne' dp.ne',Nat.factorization_mul (by decide : 2≠0) hn.2.ne'] at h
    simp only [Finsupp.add_apply,bin,zero_add] at h
    omega
  have self (r : ℕ) (rS : r ∈ n.primeFactors) : (F r).factorization r=0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hit
    have rp := Nat.prime_of_mem_primeFactors rS
    have pos := rp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors rS)
    exact rp.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self r pos.ne')).mp hit)
  exact ⟨by simpa only [self p pS,add_zero] using sum p pp p2,
    by simpa only [self q qS,add_zero] using sum q qp q2⟩

private theorem source_iff {T : Finset ℕ} {F : ℕ → ℕ} {p : ℕ} (pp : p.Prime)
    (nz : 0<∏ r ∈ T,F r) :
    0<(∏ r ∈ T,F r).factorization p ↔ ∃ r ∈ T, p ∣ F r := by
  exact (pp.dvd_iff_one_le_factorization nz.ne').symm.trans (pp.prime.dvd_finsetProd_iff F)

/-- For any shares drawn from inside and outside the pair, record the
positive integral gap, its residue and its sharp size. Here L is the
external p-power and V is the external q-power. -/
theorem supply_certificate {p q f e a b : ℕ} (pp : p.Prime) (p2 : p≠2)
    (qp : q.Prime) (q2 : q≠2)
    (fshare : f=a+(q^e+1).factorization p)
    (eshare : e=(p^f+1).factorization q+b) :
    let X := p^f
    let Y := q^e
    let L := p^a
    let U := p^((Y+1).factorization p)
    let W := q^((X+1).factorization q)
    let V := q^b
    let G := (X+Y+1)/(U*W)
    0<G ∧ U*W ∣ X+Y+1 ∧ G*U=(X+1)/W+V ∧ G*W=(Y+1)/U+L ∧
      4 ∣ L*V+G ∧ G*(2*U-1) ≤ (L+2)*V := by
  intro X Y L U W V G
  have xp : X=L*U := by change p^f=p^a*p^((Y+1).factorization p); rw [←pow_add,fshare]
  have yp : Y=V*W := by
    change q^e=q^b*q^((X+1).factorization q)
    rw [←pow_add,add_comm b,eshare]
  have ud : U ∣ Y+1 := Nat.ordProj_dvd _ _
  have wd : W ∣ X+1 := Nat.ordProj_dvd _ _
  have up : 0<U := pow_pos pp.pos _
  have wp : 0<W := pow_pos qp.pos _
  have yodd : Odd Y := (qp.odd_of_ne_two q2).pow
  have xodd : Odd X := (pp.odd_of_ne_two p2).pow
  have wodd : Odd W := (qp.odd_of_ne_two q2).pow
  have uodd : Odd U := (pp.odd_of_ne_two p2).pow
  have y2 : 2 ∣ Y+1 := by obtain ⟨j,h⟩ := yodd; exact ⟨j+1,by omega⟩
  have x2 : 2 ∣ X+1 := by obtain ⟨j,h⟩ := xodd; exact ⟨j+1,by omega⟩
  have low := (Nat.prime_two.coprime_iff_not_dvd.mpr uodd.not_two_dvd_nat).mul_dvd_of_dvd_of_dvd y2 ud
  obtain ⟨div,_,sharp⟩ := pair_gap (m:=2) up (by decide) xp yp ud wd (Nat.le_of_dvd (Nat.succ_pos _) low)
  have gexact : G*(U*W)=X+Y+1 := Nat.div_mul_cancel div
  have gp : 0<G := by
    by_contra! z
    rw [Nat.le_zero.mp z,zero_mul] at gexact
    omega
  let H := (X+1)/W
  let K := (Y+1)/U
  have hw : H*W=X+1 := Nat.div_mul_cancel wd
  have ku : K*U=Y+1 := Nat.div_mul_cancel ud
  have bond : L*V+G=K*H := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos up wp)
    calc (L*V+G)*(U*W) = (L*U)*(V*W)+G*(U*W) := by ring
         _ = (Y+1)*(X+1) := by rw [←xp,←yp,gexact]; ring
         _ = _ := by rw [←ku,←hw]; ring
  have h2 := (Nat.prime_two.dvd_mul.mp (hw ▸ x2)).resolve_right wodd.not_two_dvd_nat
  have k2 := (Nat.prime_two.dvd_mul.mp (ku ▸ y2)).resolve_right uodd.not_two_dvd_nat
  refine ⟨gp,div,?_,?_,bond ▸ Nat.mul_dvd_mul k2 h2,sharp⟩
  · apply Nat.eq_of_mul_eq_mul_right wp
    change G*U*W=(H+V)*W
    rw [mul_assoc,gexact,add_mul,hw,←yp]
    omega
  · apply Nat.eq_of_mul_eq_mul_right up
    change G*W*U=(K+L)*U
    rw [mul_assoc, Nat.mul_comm W U,gexact,add_mul,ku,←xp]
    omega

private theorem scaled_external {p f V c m : ℕ} (hp : 0<p) (f2 : 2≤f)
    (margin : c*(p+m)+2 ≤ m*p)
    (bound : m*p^(f-1) ≤ (p+m)*V+1) : c*p^(f-2)<V := by
  let B := p^(f-2)
  have bp : 0<B := pow_pos hp _
  have u : p^(f-1)=p*B := by
    calc p^(f-1) = p^((f-2)+1) := by congr 1; omega
         _ = _ := by rw [pow_succ,Nat.mul_comm]
  rw [u] at bound
  change c*B < V
  by_contra! bad
  have u1 := Nat.mul_le_mul_right B margin
  have u2 := Nat.mul_le_mul_left (p+m) bad
  nlinarith only [u1,u2,bound,bp]

/-- The bound with multiplier m applies once the cofactor of the whole
p-part in the shifted component Y+1 is at least m. -/
theorem cofactor_scale {p q f e a b m : ℕ} (pp : p.Prime)
    (mp : 0 < m) (fshare : f=a+(q^e+1).factorization p)
    (eshare : e=(p^f+1).factorization q+b)
    (cut : m ≤ (q^e+1)/p^((q^e+1).factorization p)) :
    let X := p^f
    let Y := q^e
    let L := p^a
    let U := p^((Y+1).factorization p)
    let W := q^((X+1).factorization q)
    let V := q^b
    let G := (X+Y+1)/(U*W)
    m*U ≤ (L+m)*V+1 ∧ G*(m*U-1) ≤ (L+m)*V := by
  intro X Y L U W V G
  have xp : X=L*U := by change p^f=p^a*p^((Y+1).factorization p); rw [←pow_add,fshare]
  have yp : Y=V*W := by
    change q^e=q^b*q^((X+1).factorization q)
    rw [←pow_add,add_comm b,eshare]
  have ud : U ∣ Y+1 := Nat.ordProj_dvd _ _
  have low : m*U ≤ Y+1 := by
    calc m*U ≤ ((Y+1)/U)*U := Nat.mul_le_mul_right U cut
         _ = _ := Nat.div_mul_cancel ud
  have result := pair_gap (p:=L) (W:=W) (pow_pos pp.pos _) mp xp yp ud (Nat.ordProj_dvd _ _) low
  exact result.2

private theorem odd_shift_support {n q r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (qS : q ∈ n.primeFactors) (rp : r.Prime) (r2 : r≠2) (d : r ∣ q^(n.factorization q)+1) :
    r ∈ n.primeFactors ∧ r≠q := by
  have prod : ∏ s ∈ n.primeFactors, (s^(n.factorization s)+1) = 2*n := by
    simpa only [Nat.add_comm _ 1] using
      (sum_udiv_eq_prod hn.2.ne').symm.trans (sum_udiv_of_isUnitaryPerfect hn).2
  have total : r ∣ 2*n := prod ▸ d.trans (dvd_prod_of_mem (fun s : ℕ => s^(n.factorization s)+1) qS)
  have rn := (rp.dvd_mul.mp total).resolve_left (fun h => r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp h))
  refine ⟨Nat.mem_primeFactors.mpr ⟨rp,rn,hn.2.ne'⟩,?_⟩
  rintro rfl
  have pos := rp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors qS)
  exact rp.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self _ pos.ne')).mp d)

private theorem odd_power_square_growth {q e : ℕ} (q3 : 3≤q) (e3 : 3≤e) :
    e*(q+1)^2 < 2*(q^e+1) := by
  have qsq := Nat.mul_le_mul_right q q3
  induction e, e3 using Nat.le_induction with
  | base =>
    have qcu := Nat.mul_le_mul_right (q^2) q3
    nlinarith only [q3,qsq,qcu]
  | succ j ge ih =>
    have high : q^2 ≤ q^j := Nat.pow_le_pow_right (by omega) (by omega)
    have product := Nat.mul_le_mul_right (q^j) q3
    rw [pow_succ q j]
    nlinarith only [q3,qsq,high,product,ih]

/-- After removing the entire p-part of an odd prime-power shift with exponent
at least three, q+1 is a lower bound. The bound is strict when p divides q+1;
in the other case q+1 actually divides the cofactor. -/
theorem odd_power_cofactor_large {p q e : ℕ} (pp : p.Prime) (p2 : p≠2)
    (qp : q.Prime) (q2 : q≠2) (e3 : 3≤e) (eo : Odd e) :
    let K := (q^e+1)/p^((q^e+1).factorization p)
    q+1≤K ∧ (p ∣ q+1 → q+1<K) ∧ (¬p ∣ q+1 → q+1 ∣ K) := by
  intro K
  let N := q^e+1
  let U := p^(N.factorization p)
  have npos : 0<N := Nat.succ_pos _
  have full : U*K=N := Nat.ordProj_mul_ordCompl_eq_self N p
  have kpos : 0<K := by
    by_contra! z
    rw [Nat.le_zero.mp z,mul_zero] at full
    omega
  have q3 : 3≤q := by have := qp.two_le; omega
  have support : q+1 ∣ N := by simpa only [one_pow,N] using eo.nat_add_dvd_pow_add_pow q 1
  have outside (miss : ¬p ∣ q+1) : q+1 ∣ K := by
    have cop : (q+1).Coprime U := (pp.coprime_iff_not_dvd.mpr miss).symm.pow_right _
    exact cop.dvd_of_dvd_mul_left (full ▸ support)
  have inside (base : p ∣ q+1) : q+1<K := by
    have away : ¬p ∣ q := fun dv => pp.not_dvd_one ((Nat.dvd_add_right dv).mp base)
    have : Fact p.Prime := ⟨pp⟩
    have pob := pp.odd_of_ne_two p2
    have lift := padicValNat.pow_add_pow pob base away eo
    simp only [one_pow] at lift
    rw [←Nat.factorization_def _ pp,←Nat.factorization_def _ pp,
      ←Nat.factorization_def _ pp] at lift
    let P := p^((q+1).factorization p)
    let E := p^(e.factorization p)
    have scale : U=P*E := by change p^((q^e+1).factorization p)=_; rw [lift,pow_add]
    have po : Odd P := pob.pow
    have next : 2 ∣ q+1 := by
      obtain ⟨j,h⟩ := qp.odd_of_ne_two q2
      exact ⟨j+1,by omega⟩
    have double : 2*P ∣ q+1 :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr po.not_two_dvd_nat).mul_dvd_of_dvd_of_dvd
        next (Nat.ordProj_dvd (q+1) p)
    have low : 2*P≤q+1 := Nat.le_of_dvd (Nat.succ_pos _) double
    have lowE : E≤e := Nat.le_of_dvd (by omega) (Nat.ordProj_dvd e p)
    by_contra! reverse
    have upper : 2*N ≤ e*(q+1)^2 := by
      calc 2*N = ((2*P)*E)*K := by rw [←full,scale]; ring
           _ ≤ ((q+1)*e)*(q+1) := Nat.mul_le_mul (Nat.mul_le_mul low lowE) reverse
           _ = _ := by ring
    exact (not_le_of_gt (odd_power_square_growth q3 e3)) upper
  refine ⟨?_,inside,outside⟩
  by_cases hit : p ∣ q+1
  · exact (inside hit).le
  · exact Nat.le_of_dvd kpos (outside hit)

/-- An odd power of an odd prime, shifted by one, leaves at least four after
removing the whole p-part. For q equal to one modulo four this cofactor
has exactly one factor of two and another odd prime distinct from p. -/
theorem odd_power_cofactor {p q e : ℕ} (pp : p.Prime) (p2 : p≠2)
    (qp : q.Prime) (q2 : q≠2) (e3 : 3≤e) (eo : Odd e) :
    let K := (q^e+1)/p^((q^e+1).factorization p)
    4≤K ∧ (q%4=1 → 6≤K ∧ ∃ r : ℕ, r.Prime ∧ r≠2 ∧ r≠p ∧ r ∣ K) := by
  intro K
  let N := q^e+1
  let U := p^(N.factorization p)
  have npos : 0<N := Nat.succ_pos _
  have full : U*K=N := Nat.ordProj_mul_ordCompl_eq_self N p
  have kd : K ∣ N := full ▸ dvd_mul_left K U
  have pob := pp.odd_of_ne_two p2
  have qob := qp.odd_of_ne_two q2
  have q3 : 3≤q := by have := qp.two_le; omega
  have evenNext (x : ℕ) (xo : Odd x) : 2 ∣ x+1 := by
    obtain ⟨u,eu⟩ := xo
    exact ⟨u+1,by omega⟩
  have evenN : 2 ∣ N := evenNext _ (qob.pow)
  have uodd : Odd U := pob.pow
  have evenK := (Nat.prime_two.dvd_mul.mp (full ▸ evenN)).resolve_left uodd.not_two_dvd_nat
  have bound := (odd_power_cofactor_large pp p2 qp q2 e3 eo).1
  change q+1≤K at bound
  have four : 4≤K := by omega
  refine ⟨four,?_⟩
  intro mod4
  have qone : q ≡ 1 [MOD 4] := by simpa only [Nat.ModEq] using mod4
  have valN : N%4=2 := by simpa only [N,one_pow,Nat.ModEq,show (1+1)%4=2 by decide] using (qone.pow e).add_right 1
  have n4 : ¬4 ∣ K := by
    intro hit
    have := Nat.dvd_iff_mod_eq_zero.mp (hit.trans kd)
    omega
  have six : 6≤K := by omega
  obtain ⟨u,ku⟩ := evenK
  have not2 : ¬2 ∣ u := by
    rintro ⟨z,ez⟩
    exact n4 ⟨z,by omega⟩
  obtain ⟨r,rp,ru⟩ := Nat.exists_prime_and_dvd (by omega : u≠1)
  have rk : r ∣ K := ru.trans (ku ▸ dvd_mul_left u 2)
  have pk : ¬p ∣ K := Nat.not_dvd_ordCompl pp npos.ne'
  exact ⟨six,r,rp,fun er => not2 (er ▸ ru),fun er => pk (er ▸ rk),rk⟩
/-- When the component exponent is odd and at least three, the normalized
cofactor is at least four. For q equal to one modulo four it is at least six
and directs a second odd prime, different from p, into the support of n. -/
theorem odd_supply {n p q a b : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (pp : p.Prime) (p2 : p≠2) (qS : q ∈ n.primeFactors) (q2 : q≠2)
    (e3 : 3 ≤ n.factorization q) (oe : Odd (n.factorization q))
    (fshare : n.factorization p=a+(q^(n.factorization q)+1).factorization p)
    (eshare : n.factorization q=(p^(n.factorization p)+1).factorization q+b) :
    let X := p^(n.factorization p)
    let Y := q^(n.factorization q)
    let L := p^a
    let U := p^((Y+1).factorization p)
    let W := q^((X+1).factorization q)
    let V := q^b
    let G := (X+Y+1)/(U*W)
    let K := (Y+1)/U
    (0<G ∧ U*W ∣ X+Y+1 ∧ G*U=(X+1)/W+V ∧ G*W=K+L ∧
      4 ∣ L*V+G ∧ G*(2*U-1) ≤ (L+2)*V) ∧
    q+1 ≤ K ∧ (p ∣ q+1 → q+1<K) ∧ (¬p ∣ q+1 → q+1 ∣ K) ∧ G*((q+1)*U-1) ≤ (L+(q+1))*V ∧
    4 ≤ K ∧ G*(4*U-1) ≤ (L+4)*V ∧
    (q%4=1 → 6 ≤ K ∧ G*(6*U-1) ≤ (L+6)*V ∧
      ∃ r ∈ n.primeFactors, r.Prime ∧ r≠2 ∧ r≠p ∧ r≠q ∧ r ∣ K) := by
  intro X Y L U W V G K
  have qp := Nat.prime_of_mem_primeFactors qS
  obtain ⟨k4,k6⟩ := odd_power_cofactor pp p2 qp q2 e3 oe
  obtain ⟨large,larger,divisor⟩ := odd_power_cofactor_large pp p2 qp q2 e3 oe
  refine ⟨supply_certificate pp p2 qp q2 fshare eshare,large,larger,divisor,
    (cofactor_scale (m:=q+1) pp (Nat.succ_pos _) fshare eshare large).2,k4,
    (cofactor_scale (m:=4) pp (by decide) fshare eshare k4).2,?_⟩
  intro modq
  obtain ⟨bound,r,rp,r2,rp',rK⟩ := k6 modq
  have kprod : K*U=Y+1 := Nat.div_mul_cancel (Nat.ordProj_dvd (Y+1) p)
  have rY : r ∣ Y+1 := kprod ▸ rK.mul_right U
  have support := odd_shift_support hn qS rp r2 rY
  exact ⟨bound,(cofactor_scale (m:=6) pp (by decide) fshare eshare bound).2,
    r,support.1,rp,r2,rp',support.2,rK⟩

/-- When the other p-source is only the seed, the forced external q-power
exceeds twice p^(f−2), or three times p^(f−2) when q is one modulo four. -/
theorem odd_source_strict {p q f e b : ℕ} (pp : p.Prime) (p7 : 7≤p)
    (qp : q.Prime) (q2 : q≠2) (f2 : 2≤f) (e3 : 3≤e) (oe : Odd e)
    (fshare : f=1+(q^e+1).factorization p) (eshare : e=(p^f+1).factorization q+b) :
    2*p^(f-2)<q^b ∧ (q%4=1 → 3*p^(f-2)<q^b) := by
  obtain ⟨k4,k6⟩ := odd_power_cofactor pp (by omega) qp q2 e3 oe
  have up : (q^e+1).factorization p=f-1 := by omega
  have four := (cofactor_scale (m:=4) pp (by decide) fshare eshare k4).1
  rw [up,pow_one] at four
  refine ⟨scaled_external pp.pos f2 (by omega : 2*(p+4)+2 ≤ 4*p) four,?_⟩
  intro modq
  have six := (cofactor_scale (m:=6) pp (by decide) fshare eshare (k6 modq).1).1
  rw [up,pow_one] at six
  exact scaled_external pp.pos f2 (by omega : 3*(p+6)+2 ≤ 6*p) six

private theorem collision_odd_square {p q e : ℕ} (pp : p.Prime) (odd : Odd e)
    (div : p ∣ q^e+1) : IsSquare (q : ZMod p) ↔ p%4 ≠ 3 := by
  have : Fact p.Prime := ⟨pp⟩
  have zero := (ZMod.natCast_eq_zero_iff (q^e+1) p).mpr div
  push_cast at zero
  have minus : (q : ZMod p)^e = -1 := eq_neg_of_add_eq_zero_left zero
  constructor
  · intro sq
    exact ZMod.exists_sq_eq_neg_one_iff.mp (minus ▸ sq.pow e)
  · intro p4
    have neg : (-(q : ZMod p))^e=1 := by rw [odd.neg_pow,minus,neg_neg]
    obtain ⟨j,hj⟩ := odd
    have sq : IsSquare (-(q : ZMod p)) := by
      refine ⟨(-(q : ZMod p))^(j+1),?_⟩
      rw [←pow_add,show j+1+(j+1)=e+1 by omega,pow_succ,neg,one_mul]
    simpa using (ZMod.exists_sq_eq_neg_one_iff.mpr p4).mul sq

private theorem collision_dyadic_divisor {m u : ℕ} (div : u ∣ 2*m) (non : ¬u ∣ m) :
    u.factorization 2=m.factorization 2+1 := by
  obtain ⟨s,eq⟩ := div
  have m0 : m ≠ 0 := fun z => non (z ▸ dvd_zero _)
  have s0 : s ≠ 0 := by intro z; rw [z,mul_zero] at eq; omega
  have u0 : u ≠ 0 := by intro z; rw [z,zero_mul] at eq; omega
  have so : ¬2 ∣ s := by
    rintro ⟨v,ev⟩
    apply non
    refine ⟨v,?_⟩
    rw [ev] at eq
    nlinarith only [eq]
  have h := congrArg (fun n : ℕ => n.factorization 2) eq
  simp only [Nat.factorization_mul (by decide : (2:ℕ) ≠ 0) m0,
    Nat.factorization_mul u0 s0,Finsupp.add_apply,Nat.prime_two.factorization,
    Finsupp.single_apply,ite_true,Nat.factorization_eq_zero_of_not_dvd so,add_zero] at h
  omega

private theorem collision_reverse_valuation {p q f : ℕ} (pp : p.Prime) (qp : q.Prime)
    (q2 : q ≠ 2) (distinct : p ≠ q) (div : q ∣ p^f+1) :
    (¬ IsSquare (p : ZMod q) → (q-1).factorization 2=f.factorization 2+1) ∧
    (IsSquare (p : ZMod q) → f.factorization 2+2 ≤ (q-1).factorization 2) := by
  have : Fact q.Prime := ⟨qp⟩
  let x := (p : ZMod q)
  let u := orderOf x
  have x0 : x ≠ 0 := by
    intro z
    have qp' : q ∣ p := (ZMod.natCast_eq_zero_iff p q).mp z
    exact distinct ((Nat.prime_dvd_prime_iff_eq qp pp).mp qp').symm
  have nz : (-1 : ZMod q) ≠ 1 := by
    intro one
    have two : (2 : ZMod q)=0 := by linear_combination -one
    exact q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using two)))
  have zero := (ZMod.natCast_eq_zero_iff (p^f+1) q).mpr div
  push_cast at zero
  have minus : x^f=-1 := eq_neg_of_add_eq_zero_left zero
  have notf : ¬u ∣ f := fun z => nz (minus.symm.trans (orderOf_dvd_iff_pow_eq_one.mp z))
  have divf : u ∣ 2*f := orderOf_dvd_iff_pow_eq_one.mpr (by rw [Nat.mul_comm,pow_mul,minus]; norm_num)
  have val := collision_dyadic_divisor divf notf
  have qbig := qp.two_le
  have odd := qp.odd_of_ne_two q2
  have hq : 2*(q/2)=q-1 := by obtain ⟨j,hj⟩ := odd; omega
  have hal0 : q/2 ≠ 0 := by omega
  have quarter : (q-1).factorization 2=(q/2).factorization 2+1 := by
    rw [←hq,Nat.factorization_mul (by decide) hal0,Finsupp.add_apply,Nat.prime_two.factorization]
    simp [add_comm]
  have ordDvd : u ∣ 2*(q/2) := hq ▸ ZMod.orderOf_dvd_card_sub_one x0
  constructor
  · intro nonsquare
    have excluded : ¬u ∣ q/2 := fun d => nonsquare ((ZMod.euler_criterion q x0).mpr
      (orderOf_dvd_iff_pow_eq_one.mp d))
    have vu := collision_dyadic_divisor ordDvd excluded
    omega
  · intro square
    have divides : u ∣ q/2 := orderOf_dvd_iff_pow_eq_one.mpr ((ZMod.euler_criterion q x0).mp square)
    have un : u ≠ 0 := fun z => hal0 (by simpa [z] using divides)
    have bounds := (Nat.factorization_le_iff_dvd un hal0).mpr divides 2
    omega

/-- An odd exponent in the forward collision forbids every reverse collision
when q is three modulo four. When a reverse collision does occur, its exponent
detects the full dyadic valuation of q−1 precisely when p is three modulo four. -/
theorem collision_reciprocity {p q e : ℕ} (pp : p.Prime) (qp : q.Prime)
    (p2 : p ≠ 2) (q2 : q ≠ 2) (distinct : p ≠ q) (odd : Odd e)
    (forward : p ∣ q^e+1) :
    (q%4=3 → ∀ f : ℕ, ¬q ∣ p^f+1) ∧
    (∀ f : ℕ, q ∣ p^f+1 → q%4=1 ∧
      (p%4=3 → (q-1).factorization 2=f.factorization 2+1) ∧
      (p%4=1 → f.factorization 2+2 ≤ (q-1).factorization 2)) := by
  have : Fact p.Prime := ⟨pp⟩
  have : Fact q.Prime := ⟨qp⟩
  have criterion := collision_odd_square pp odd forward
  have pm := Nat.odd_iff.mp (pp.odd_of_ne_two p2)
  have qm := Nat.odd_iff.mp (qp.odd_of_ne_two q2)
  have block (q3 : q%4=3) (f : ℕ) (rev : q ∣ p^f+1) : False := by
    have sq : IsSquare (p : ZMod q) := by
      by_cases p3 : p%4=3
      · by_contra non
        exact criterion.mp ((ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three p3 q3 distinct).mpr non) p3
      · exact (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p:=p) (q:=q) (by omega) q2).mp
          (criterion.mpr p3)
    have zero := (ZMod.natCast_eq_zero_iff (p^f+1) q).mpr rev
    push_cast at zero
    have minus : (p : ZMod q)^f=-1 := eq_neg_of_add_eq_zero_left zero
    exact ZMod.exists_sq_eq_neg_one_iff.mp (minus ▸ sq.pow f) q3
  refine ⟨block,?_⟩
  intro f rev
  have not3 : q%4 ≠ 3 := fun eq => block eq f rev
  have q1 : q%4=1 := by omega
  have reverse := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p:=q) (q:=p) q1 p2
  obtain ⟨nonsq,sq⟩ := collision_reverse_valuation pp qp q2 distinct rev
  exact ⟨q1,fun p3 => nonsq fun hpq => criterion.mp (reverse.mp hpq) p3,
    fun p1 => sq (reverse.mpr (criterion.mpr (by omega)))⟩
/-- A third, distinct component supplies p in addition to the seed and q. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r = 1)).card →
    4 ≤ n.factorization 2 →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p^2 ∣ n →
    p ∣ 2^n.factorization 2+1 → ¬p^2 ∣ 2^n.factorization 2+1 →
    ∀ q ∈ n.primeFactors, q ≠ 2 → p ≠ q → 3 ≤ n.factorization q →
    Odd (n.factorization q) → q^3 ∣ n → p ∣ q^n.factorization q+1 →
    let f := n.factorization p
    let F := fun r : ℕ => r^(n.factorization r)+1
    let T := ((n.primeFactors.erase 2).erase p).erase q
    let e := n.factorization q
    let X := p^f
    let Y := q^e
    let D := ∏ r ∈ T,F r
    let U := p^((Y+1).factorization p)
    let W := q^((X+1).factorization q)
    let G := (X+Y+1)/(U*W)
    let K := (Y+1)/U
    let L := p^(1+D.factorization p)
    let V := q^((F 2).factorization q+D.factorization q)
    (3 ≤ f ∧ (∃ r ∈ T, p ∣ F r) ∧ ((0<G ∧ U*W ∣ X+Y+1 ∧ G*U=(X+1)/W+V ∧ G*W=K+L ∧
       4 ∣ L*V+G ∧ G*(2*U-1) ≤ (L+2)*V) ∧
       q+1 ≤ K ∧ (p ∣ q+1 → q+1<K) ∧ (¬p ∣ q+1 → q+1 ∣ K) ∧ G*((q+1)*U-1) ≤ (L+(q+1))*V ∧ 4 ≤ K ∧ G*(4*U-1) ≤ (L+4)*V ∧
       (q%4=1 → 6 ≤ K ∧ G*(6*U-1) ≤ (L+6)*V ∧
         ∃ r ∈ n.primeFactors, r.Prime ∧ r≠2 ∧ r≠p ∧ r≠q ∧ r ∣ K))) → p ≤ A

/-- The seed and q exhaust p, and a third odd component supplies q. The total external q-power satisfies the gap inequality. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r = 1)).card →
    4 ≤ n.factorization 2 →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p^2 ∣ n →
    p ∣ 2^n.factorization 2+1 → ¬p^2 ∣ 2^n.factorization 2+1 →
    ∀ q ∈ n.primeFactors, q ≠ 2 → p ≠ q → 3 ≤ n.factorization q →
    Odd (n.factorization q) → q^3 ∣ n → p ∣ q^n.factorization q+1 →
    let f := n.factorization p
    let F := fun r : ℕ => r^(n.factorization r)+1
    let T := ((n.primeFactors.erase 2).erase p).erase q
    let e := n.factorization q
    let X := p^f
    let Y := q^e
    let D := ∏ r ∈ T,F r
    let U := p^((Y+1).factorization p)
    let W := q^((X+1).factorization q)
    let G := (X+Y+1)/(U*W)
    let K := (Y+1)/U
    let b := (F 2).factorization q+D.factorization q
    let V := q^b
    let L := p
    (f=1+(Y+1).factorization p ∧
      e=(X+1).factorization q+b ∧ (2*p^(f-2) < V ∧ (q%4=1 → 3*p^(f-2)<V)) ∧
      ((0<G ∧ U*W ∣ X+Y+1 ∧ G*U=(X+1)/W+V ∧ G*W=K+L ∧
       4 ∣ L*V+G ∧ G*(2*U-1) ≤ (L+2)*V) ∧
       q+1 ≤ K ∧ (p ∣ q+1 → q+1<K) ∧ (¬p ∣ q+1 → q+1 ∣ K) ∧ G*((q+1)*U-1) ≤ (L+(q+1))*V ∧ 4 ≤ K ∧ G*(4*U-1) ≤ (L+4)*V ∧
       (q%4=1 → 6 ≤ K ∧ G*(6*U-1) ≤ (L+6)*V ∧
         ∃ r ∈ n.primeFactors, r.Prime ∧ r≠2 ∧ r≠p ∧ r≠q ∧ r ∣ K)) ∧
      V ∣ (F 2)*D ∧ (∃ r ∈ T, q ∣ F r) ∧
      (q ∣ X+1 → q%4=1 ∧
        (p%4=3 → (q-1).factorization 2=f.factorization 2+1) ∧
        (p%4=1 → f.factorization 2+2 ≤ (q-1).factorization 2))) → p ≤ A

/-- The binary seed alone supplies the external prime powers. Its q-part exceeds p^(f−2) and obeys the exact Fermat valuation. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r = 1)).card →
    4 ≤ n.factorization 2 →
    ∀ p : ℕ, p.Prime → p ≠ 2 → p^2 ∣ n →
    p ∣ 2^n.factorization 2+1 → ¬p^2 ∣ 2^n.factorization 2+1 →
    ∀ q ∈ n.primeFactors, q ≠ 2 → p ≠ q → 3 ≤ n.factorization q →
    Odd (n.factorization q) → q^3 ∣ n → p ∣ q^n.factorization q+1 →
    let f := n.factorization p
    let F := fun r : ℕ => r^(n.factorization r)+1
    let T := ((n.primeFactors.erase 2).erase p).erase q
    let e := n.factorization q
    let X := p^f
    let Y := q^e
    let U := p^((Y+1).factorization p)
    let W := q^((X+1).factorization q)
    let G := (X+Y+1)/(U*W)
    let K := (Y+1)/U
    let b := (F 2).factorization q
    let V := q^b
    let L := p
    (f=1+(Y+1).factorization p ∧
      e=(X+1).factorization q+b ∧ (2*p^(f-2) < V ∧ (q%4=1 → 3*p^(f-2)<V)) ∧
      ((0<G ∧ U*W ∣ X+Y+1 ∧ G*U=(X+1)/W+V ∧ G*W=K+L ∧
       4 ∣ L*V+G ∧ G*(2*U-1) ≤ (L+2)*V) ∧
       q+1 ≤ K ∧ (p ∣ q+1 → q+1<K) ∧ (¬p ∣ q+1 → q+1 ∣ K) ∧ G*((q+1)*U-1) ≤ (L+(q+1))*V ∧ 4 ≤ K ∧ G*(4*U-1) ≤ (L+4)*V ∧
       (q%4=1 → 6 ≤ K ∧ G*(6*U-1) ≤ (L+6)*V ∧
         ∃ r ∈ n.primeFactors, r.Prime ∧ r≠2 ∧ r≠p ∧ r≠q ∧ r ∣ K)) ∧
      p*V ∣ F 2 ∧ 2*p^(f-1) < F 2 ∧
      b=(2^(q-1)-1).factorization q+(n.factorization 2).factorization q ∧
      (q%4=3 → Y ∣ F 2) ∧
      (∀ r ∈ T, ¬p ∣ F r ∧ ¬q ∣ F r) ∧
      (q ∣ X+1 → q%4=1 ∧
        (p%4=3 → (q-1).factorization 2=f.factorization 2+1) ∧
        (p%4=1 → f.factorization 2+2 ≤ (q-1).factorization 2))) → p ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2_H1_R1.H2 := by
  classical
  rintro ⟨A,hA⟩ ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨max 7 (max A (max B C)),?_⟩
  intro n hn card a4 p pp p2 pSq seed once q qS q2 distinct e3 oe qCube forward
  by_cases little : p<7
  · omega
  have p7 : 7≤p := by omega
  have qp := Nat.prime_of_mem_primeFactors qS
  have pS := Nat.mem_primeFactors.mpr ⟨pp,(dvd_pow_self p (by decide : 2≠0)).trans pSq,hn.2.ne'⟩
  have two := (OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2.reverse_seed_data hn).1
  let f := n.factorization p
  let e := n.factorization q
  let X := p^f
  let Y := q^e
  let F := fun r : ℕ => r^(n.factorization r)+1
  let T := ((n.primeFactors.erase 2).erase p).erase q
  let D := ∏ r ∈ T,F r
  have dpos : 0<D := prod_pos (fun r _ => Nat.succ_pos _)
  have pLedger := (pair_ledger hn pS qS two p2 q2 distinct).1
  have qLedger := (pair_ledger hn pS qS two p2 q2 distinct).2
  change f=(F 2).factorization p+(Y+1).factorization p+D.factorization p at pLedger
  change e=(F 2).factorization q+(X+1).factorization q+D.factorization q at qLedger
  have v1 : (F 2).factorization p=1 := by
    have lo : 1 ≤ (F 2).factorization p := (pp.dvd_iff_one_le_factorization (Nat.succ_ne_zero _)).mp seed
    have hi : ¬2 ≤ (F 2).factorization p := (pp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).not.mp once
    omega
  rw [v1] at pLedger
  have f2 : 2≤f := (pp.pow_dvd_iff_le_factorization hn.2.ne').mp pSq
  have vp : 0<(Y+1).factorization p := (pp.dvd_iff_one_le_factorization (Nat.succ_ne_zero _)).mp forward
  have ps := source_iff (T:=T) (F:=F) pp dpos
  have qs := source_iff (T:=T) (F:=F) qp dpos
  by_cases moreP : 0<D.factorization p
  · have fsum : f=1+D.factorization p+(Y+1).factorization p := by omega
    have esum : e=(X+1).factorization q+((F 2).factorization q+D.factorization q) := by omega
    have cert := odd_supply hn pp p2 qS q2 e3 oe fsum esum
    have cap := hA n hn card a4 p pp p2 pSq seed once q qS q2 distinct e3 oe qCube forward
      ⟨(by omega : 3≤f),ps.mp moreP,cert⟩
    omega
  have pFull : f=1+(Y+1).factorization p := by omega
  have character :=  collision_reciprocity pp qp p2 q2 distinct oe forward
  have rev := character.2 f
  by_cases moreQ : 0<D.factorization q
  · let b := (F 2).factorization q+D.factorization q
    have qsum : e=(X+1).factorization q+b := by dsimp only [b]; omega
    have strict := odd_source_strict pp p7 qp q2 f2 e3 oe pFull qsum
    have cert := odd_supply hn pp p2 qS q2 e3 oe pFull qsum
    dsimp only at cert
    simp only [pow_one] at cert
    have external : q^b ∣ (F 2)*D := by
      dsimp only [b]
      rw [pow_add]
      exact Nat.mul_dvd_mul (Nat.ordProj_dvd (F 2) q) (Nat.ordProj_dvd D q)
    have cap := hB n hn card a4 p pp p2 pSq seed once q qS q2 distinct e3 oe qCube forward
      ⟨pFull,qsum,strict,cert,external,qs.mp moreQ,rev⟩
    omega
  · let b := (F 2).factorization q
    have qsum : e=(X+1).factorization q+b := by dsimp only [b]; omega
    have strict := odd_source_strict pp p7 qp q2 f2 e3 oe pFull qsum
    have cert := odd_supply hn pp p2 qS q2 e3 oe pFull qsum
    dsimp only at cert
    simp only [pow_one] at cert
    have ext : q^b ∣ F 2 := Nat.ordProj_dvd _ _
    have cop := ((Nat.coprime_primes pp qp).mpr distinct).pow_right b
    have twoSeed : p*q^b ∣ F 2 := cop.mul_dvd_of_dvd_of_dvd seed ext
    have sp : 0<F 2 := Nat.succ_pos _
    have ueq : p^(f-1)=p*p^(f-2) := by
      calc p^(f-1) = p^((f-2)+1) := by congr 1; omega
           _ = _ := by rw [pow_succ,Nat.mul_comm]
    have high : 2*p^(f-1) < F 2 := by
      calc 2*p^(f-1) = p*(2*p^(f-2)) := by rw [ueq]; ring
           _ < p*q^b := Nat.mul_lt_mul_of_pos_left strict.1 pp.pos
           _ ≤ _ := Nat.le_of_dvd sp twoSeed
    have bn : b≠0 := by
      intro zero
      have h := strict.1
      rw [zero,pow_zero] at h
      have := Nat.one_le_pow (f-2) p pp.pos
      omega
    have qseed := (dvd_pow_self q bn).trans ext
    have lift := SeedFermatExact.valuation qp q2 qseed
    have whole (three : q%4=3) : Y ∣ F 2 := by
      have zero := Nat.factorization_eq_zero_of_not_dvd (character.1 three f)
      change (X+1).factorization q=0 at zero
      have eq : e=b := by omega
      change q^e ∣ F 2
      rwa [eq]
    have closed (r : ℕ) (hr : r∈T) : ¬p ∣ F r ∧ ¬q ∣ F r :=
      ⟨fun h => moreP (ps.mpr ⟨r,hr,h⟩),fun h => moreQ (qs.mpr ⟨r,hr,h⟩)⟩
    have cap := hC n hn card a4 p pp p2 pSq seed once q qS q2 distinct e3 oe qCube forward
      ⟨pFull,qsum,strict,cert,twoSeed,high,lift,whole,closed,rev⟩
    omega

/-- Restricting the original uniform bound gives all three bounds. -/
theorem converse (h : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2_H1_R1.H2) : H1 ∧ H2 ∧ H3 := by
  obtain ⟨A,bound⟩ := h
  refine ⟨⟨A,?_⟩,⟨A,?_⟩,⟨A,?_⟩⟩ <;>
    intro n hn card a4 p pp p2 pSq seed once q qS q2 distinct e3 odd qCube edge <;>
    dsimp only <;> intro profile <;>
    exact bound n hn card a4 p pp p2 pSq seed once q qS q2 distinct e3 odd qCube edge

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R1_H2_R2_H1_R1_H2_R1
