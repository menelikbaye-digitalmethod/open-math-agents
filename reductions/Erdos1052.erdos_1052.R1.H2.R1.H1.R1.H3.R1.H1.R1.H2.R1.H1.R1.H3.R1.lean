import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1

/-!
# Divisors of the odd exponent of 3 in a unitary perfect number

For each divisor d > 1 of e = v₃(n), a distinct prime q dividing n has
ord_q(3) = 2d and q ≡ 1 mod 3. Its own unitary divisor sum cannot supply
a factor of 3. The proof establishes the required base-3 primitive divisor
theorem using cyclotomic evaluations, the characteristic-p description of
their roots, and the valuation of an odd-prime geometric sum.

Let B count the other odd primes q for which 3 does not divide 1+q^v_q(n).
The number of divisors of e is at most B+1. If all prime factors of e are
at most L, then e ≤ max(1,L)^B and the total number of distinct prime
divisors of n is at most B + max(1,L)^B + 2. Applying the fixed prime-count
finiteness theorem of Subbarao and Warren gives the reduction.

The primitive divisor argument is a specialization of the Bang-Zsigmondy
theorem. All steps are proved here from Mathlib and the registered ancestors.
-/
namespace ThreeOutputs

theorem output_class {p e : ℕ} (hp : p.Prime) (ne : p ≠ 2) (he : Odd e)
    (div : p ∣ 3^e+1) : 3 ∣ p-1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have two : (2:ZMod p)≠0 := by
    intro h
    exact ne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)))
  have r : (3:ZMod p)^e+1=0 := by
    simpa using (ZMod.natCast_eq_zero_iff (3^e+1) p).mpr div
  obtain ⟨k,ek⟩ := he
  let x : ZMod p := 3^(k+1)
  have xs : x^2 = -3 := by
    change ((3:ZMod p)^(k+1))^2 = -3
    rw [← pow_mul,show (k+1)*2 = e+1 by omega,pow_succ]
    linear_combination 3*r
  let z := (x-1)/2
  have zz : z^2+z+1=0 := by
    dsimp [z]
    field_simp
    linear_combination xs
  have nz3 : (3:ZMod p)≠0 := by
    intro eq
    have ep : e≠0 := by omega
    rw [eq,zero_pow ep,zero_add] at r
    exact one_ne_zero r
  have zn : z≠1 := by
    intro eq
    rw [eq] at zz
    apply nz3
    linear_combination zz
  have cube : z^3=1 := by linear_combination (z-1)*zz
  have on : orderOf z = 3 :=
    (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one cube) |>.resolve_left
      (fun h ↦ zn (orderOf_eq_one_iff.mp h))
  have z0 : z≠0 := by rintro eq; rw [eq] at cube; norm_num at cube
  exact on ▸ ZMod.orderOf_dvd_card_sub_one z0

end ThreeOutputs

namespace ThreeOutputs
open Polynomial Finset


theorem div_product {n : ℕ} (hn : 0 < n) :
    ∏ d ∈ n.divisors, ((Polynomial.cyclotomic d ℤ).eval 3) = (3:ℤ)^n-1 := by
  have eq := congrArg (fun f : ℤ[X] ↦ f.eval 3) (prod_cyclotomic_eq_X_pow_sub_one hn ℤ)
  simpa [eval_prod] using eq

theorem evaluation_root {n p : ℕ} (dvd : p ∣ (((Polynomial.cyclotomic n ℤ).eval 3)).natAbs) :
    (cyclotomic n (ZMod p)).IsRoot (3:ZMod p) := by
  have d : (p:ℤ) ∣ ((Polynomial.cyclotomic n ℤ).eval 3) := Int.natAbs_dvd_natAbs.mp (by simpa using dvd)
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr d
  change ((algebraMap ℤ (ZMod p)) ((cyclotomic n ℤ).eval 3))=0 at h
  rw [← eval_map_apply] at h
  simpa [IsRoot.def,map_cyclotomic] using h

theorem geom_dvd {m p : ℕ} (hm : 0 < m) (hp : 1 < p) :
    ((Polynomial.cyclotomic (m*p) ℤ).eval 3) ∣ ∑ i ∈ range p, ((3:ℤ)^m)^i := by
  have nd : m*p ∉ m.divisors := by
    intro member
    have le := Nat.le_of_dvd hm (Nat.mem_divisors.mp member).1
    nlinarith only [le, Nat.mul_le_mul_left m (show 2≤p by omega),hm]
  have sub : insert (m*p) m.divisors ⊆ (m*p).divisors := by
    intro x hx
    rcases mem_insert.mp hx with rfl | h
    · exact Nat.mem_divisors_self _ (Nat.mul_ne_zero hm.ne' (by omega))
    · exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp h).1.trans (dvd_mul_right _ _),by positivity⟩
  have h := Finset.prod_dvd_prod_of_subset _ _ (fun d ↦ (Polynomial.cyclotomic d ℤ).eval (3:ℤ)) sub
  rw [prod_insert nd,div_product hm,div_product (by positivity)] at h
  have hg : (∑ i ∈ range p, ((3:ℤ)^m)^i)*(3^m-1) = 3^(m*p)-1 := by rw [geom_sum_mul,pow_mul]
  rw [← hg] at h
  have nz : (3:ℤ)^m-1≠0 := sub_ne_zero.mpr (ne_of_gt (one_lt_pow₀ (by norm_num) hm.ne'))
  exact (mul_dvd_mul_iff_right nz).mp h

theorem odd_geom_square_free {m p : ℕ} (hm : 0 < m) (hp : p.Prime) (hodd : Odd p)
    (one : (3:ZMod p)^m = 1) : ¬p^2 ∣ (((Polynomial.cyclotomic (m*p) ℤ).eval 3)).natAbs := by
  have dv : (p:ℤ) ∣ (3:ℤ)^m-1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; rw [one,sub_self])
  have nd : ¬ (p:ℤ) ∣ (3:ℤ)^m := by
    intro h
    let _ : Fact p.Prime := ⟨hp⟩
    have z : (3:ZMod p)^m=0 := by
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd ((3:ℤ)^m) p).mpr h
    exact one_ne_zero (one.symm.trans z)
  have val := emultiplicity_geom_sum₂_eq_one ((Nat.prime_iff_prime_int).mp hp) hodd dv nd
  simp only [one_pow,mul_one] at val
  intro bad
  have b : (p:ℤ)^2 ∣ ((Polynomial.cyclotomic (m*p) ℤ).eval 3) := Int.natAbs_dvd_natAbs.mp (by simpa using bad)
  have le := pow_dvd_iff_le_emultiplicity.mp (b.trans (geom_dvd hm hp.one_lt))
  rw [val] at le
  norm_num at le

end ThreeOutputs

namespace ThreeOutputs
open Polynomial

theorem order_complement {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (dv : p ∣ (((Polynomial.cyclotomic n ℤ).eval 3)).natAbs) :
    orderOf (3:ZMod p) = n / p^(n.factorization p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let m := n / p^(n.factorization p)
  have nm : ¬p ∣ m := Nat.not_dvd_ordCompl hp hn
  let _ : NeZero (m:ZMod p) := ⟨fun eq ↦ nm ((ZMod.natCast_eq_zero_iff m p).mp eq)⟩
  have h := evaluation_root dv
  have iden : p^(n.factorization p)*m=n := Nat.ordProj_mul_ordCompl_eq_self n p
  rw [← iden] at h
  exact (isRoot_cyclotomic_prime_pow_mul_iff_of_charP.mp h).eq_orderOf.symm

theorem larger_than_other {n p r : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hr : r.Prime)
    (dv : p ∣ (((Polynomial.cyclotomic n ℤ).eval 3)).natAbs) (rn : r ∣ n) (diff : r≠p) : r < p := by
  let _ : Fact p.Prime := ⟨hp⟩
  let m := n / p^(n.factorization p)
  have iden : p^(n.factorization p)*m=n := Nat.ordProj_mul_ordCompl_eq_self n p
  have order : orderOf (3:ZMod p) = m := order_complement hn hp dv
  have z : (3:ZMod p)≠0 := by
    intro eq
    have mp : 0 < m := Nat.ordCompl_pos p hn
    have po := pow_orderOf_eq_one (3:ZMod p)
    rw [order,eq,zero_pow mp.ne'] at po
    exact zero_ne_one po
  have mb : m ∣ p-1 := order ▸ ZMod.orderOf_dvd_card_sub_one z
  rw [← iden] at rn
  have rm : r ∣ m := (hr.dvd_mul.mp rn).resolve_left (fun h ↦ diff ((Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow h)))
  have := Nat.le_of_dvd (by have := hp.one_lt; omega : 0 < p-1) (rm.trans mb)
  omega

theorem nonprimitive_simple {n p : ℕ} (hn : n≠0) (hp : p.Prime) (odd : Odd p)
    (pn : p ∣ n) (dv : p ∣ (((Polynomial.cyclotomic n ℤ).eval 3)).natAbs) : ¬p^2 ∣ (((Polynomial.cyclotomic n ℤ).eval 3)).natAbs := by
  let m := n / p^(n.factorization p)
  have iden : p^(n.factorization p)*m=n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hpow : p ∣ p^(n.factorization p) := dvd_pow_self p (hp.factorization_pos_of_dvd hn pn).ne'
  obtain ⟨s,hs⟩ := hpow
  rw [hs,mul_assoc] at iden
  have decomp : n / p = s*m := by rw [← iden,Nat.mul_div_cancel_left _ hp.pos]
  have po := pow_orderOf_eq_one (3:ZMod p)
  rw [order_complement hn hp dv] at po
  have one : (3:ZMod p)^(n/p)=1 := by
    rw [decomp,mul_comm s m,pow_mul]
    change ((3:ZMod p)^(n / p^(n.factorization p)))^s=1
    rw [po,one_pow]
  have id2 := Nat.div_mul_cancel pn
  have pos : 0 < n/p := by
    by_contra! zero
    have zz : n/p=0 := by omega
    rw [zz,zero_mul] at id2
    exact hn id2.symm
  simpa only [id2] using odd_geom_square_free pos hp odd one

/-- For every order n>1 with an odd prime factor, 3 has a primitive prime
divisor of that order. Only indices twice an odd divisor are used below. -/
theorem witnessed_order {n : ℕ} (big : 1 < n) (oddpart : ∃ r : ℕ, r.Prime ∧ r≠2 ∧ r∣n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ (((Polynomial.cyclotomic n ℤ).eval 3)).natAbs ∧ orderOf (3:ZMod p)=n := by
  let V := (((Polynomial.cyclotomic n ℤ).eval 3)).natAbs
  have low : 2^(Nat.totient n) < V := sub_one_pow_totient_lt_natAbs_cyclotomic_eval big (by decide : 3≠1)
  have gt : 1 < V := lt_of_le_of_lt (Nat.one_le_pow _ _ (by decide)) low
  have hn : n≠0 := by omega
  by_contra! no
  have shared {p : ℕ} (hp : p.Prime) (pv : p∣V) : p∣n := by
    by_contra bad
    have o := order_complement hn hp pv
    rw [Nat.factorization_eq_zero_of_not_dvd bad,pow_zero,Nat.div_one] at o
    exact no p hp pv o
  let p := V.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have pv : p∣V := Nat.minFac_dvd V
  have pn := shared hp pv
  obtain ⟨r,hr,r2,rn⟩ := oddpart
  have p2 : p≠2 := by
    rintro eq
    have cmp := larger_than_other hn hp hr pv rn (by omega)
    have := hr.two_le
    omega
  have ph : p-1 ≤ Nat.totient n := by
    have d := Nat.totient_dvd_of_dvd pn
    rw [Nat.totient_prime hp] at d
    exact Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) d
  have small : p < V := by
    have l := (p-1).lt_two_pow_self
    have pp := hp.pos
    exact lt_of_le_of_lt (le_trans (by omega : p ≤ 2^(p-1)) (Nat.pow_le_pow_right (by decide) ph)) low
  obtain ⟨w,hw⟩ := pv
  have pv : p∣V := ⟨w,hw⟩
  have wg : 1 < w := by
    by_contra! le
    interval_cases w <;> simp_all
  let q := w.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have qw : q∣w := Nat.minFac_dvd w
  have qv : q∣V := qw.trans (hw ▸ dvd_mul_left _ _)
  have ne : q≠p := by
    intro eq
    obtain ⟨t,ht⟩ := qw
    have sq : p^2 ∣ V := ⟨t,by rw [hw,ht,eq]; ring⟩
    exact nonprimitive_simple hn hp (hp.odd_of_ne_two p2) pn pv sq
  have a := larger_than_other hn hp hq pv (shared hq qv) ne
  have b := larger_than_other hn hq hp qv pn ne.symm
  omega

end ThreeOutputs

namespace ThreeOutputs

theorem divisor_witness {e d : ℕ} (he : Odd e) (dd : d∣e) (big : 1 < d) :
    ∃ p : ℕ, p.Prime ∧ p≠2 ∧ p∣3^e+1 ∧ 3∣p-1 ∧ orderOf (3:ZMod p)=2*d := by
  have odd : Odd d := he.of_dvd_nat dd
  let r := d.minFac
  have rp : r.Prime := Nat.minFac_prime (by omega)
  have rd : r∣d := Nat.minFac_dvd d
  have rn : r≠2 := by
    intro eq
    exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr (eq ▸ rd))
  obtain ⟨p,hp,pv,ord⟩ := witnessed_order (by omega : 1 < 2*d)
    ⟨r,rp,rn,rd.trans (dvd_mul_left _ _)⟩
  have p2 : p≠2 := by
    rintro rfl
    have eq : (3:ZMod 2)=1 := by decide
    rw [eq,orderOf_one] at ord
    omega
  have g := geom_dvd (by omega : 0 < d) (by decide : 1 < 2)
  have di : (p:ℤ) ∣ ((Polynomial.cyclotomic (2*d) ℤ).eval 3) := Int.natAbs_dvd_natAbs.mp (by simpa using pv)
  have dplus : p ∣ 3^d+1 := by
    have gd : (p:ℤ) ∣ (3:ℤ)^d+1 := by
      apply di.trans
      simpa [Finset.sum_range_succ,Nat.mul_comm,add_comm] using g
    exact_mod_cast gd
  obtain ⟨k,ek⟩ := dd
  have ko : Odd k := he.of_dvd_nat (ek ▸ dvd_mul_left _ _)
  have eq : p ∣ 3^e+1 := by
    apply dplus.trans
    simpa [ek,pow_mul] using (ko.nat_add_dvd_pow_add_pow (x:=3^d) (y:=1))
  exact ⟨p,hp,p2,eq,output_class hp p2 he eq,ord⟩

end ThreeOutputs

namespace ThreeOutputs
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul prod_primeFactors_pow_self)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (cop2 dvd_two_mul_of_src dvd_of_dvd_two_mul)


theorem no_return {q : ℕ} (hq : 0 < q) (colour : 3∣q-1) (k : ℕ) : ¬3 ∣ 1+q^k := by
  obtain ⟨a,ha⟩ := colour
  have rep : q=3*a+1 := by omega
  have one : (q:ZMod 3)=1 := by rw [rep]; push_cast; rw [show (3:ZMod 3)=0 by decide]; ring
  intro dv
  have zero := (ZMod.natCast_eq_zero_iff (1+q^k) 3).mpr dv
  push_cast at zero
  rw [one,one_pow] at zero
  exact (by decide : (1:ZMod 3)+1≠0) zero

theorem output_witness {n d : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (odd : Odd (n.factorization 3)) (dd : d∣n.factorization 3) (gt : 1 < d) :
    ∃ p ∈ (((n.primeFactors.erase 2).erase 3).filter (fun q ↦ ¬3 ∣ 1+q^n.factorization q)), orderOf (3:ZMod p) = 2*d ∧ 3∣p-1 := by
  have ep : n.factorization 3 ≠ 0 := by obtain ⟨a,ha⟩ := odd; omega
  have src : 3 ∈ n.primeFactors := by
    rw [← Nat.support_factorization,Finsupp.mem_support_iff]
    exact ep
  obtain ⟨p,hp,p2,dv,cl,ord⟩ := divisor_witness odd dd gt
  have p3 : p≠3 := by rintro rfl; norm_num at cl
  have pn := dvd_of_dvd_two_mul (cop2 hp p2) (dvd_two_mul_of_src h src (by simpa [Nat.add_comm] using dv))
  have pm := Nat.mem_primeFactors.mpr ⟨hp,pn,h.2.ne'⟩
  exact ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨p3,Finset.mem_erase.mpr ⟨p2,pm⟩⟩,no_return hp.pos cl _⟩,ord,cl⟩

theorem divisor_budget {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (odd : Odd (n.factorization 3)) :
    (n.factorization 3).divisors.card ≤ (((n.primeFactors.erase 2).erase 3).filter (fun q ↦ ¬3 ∣ 1+q^n.factorization q)).card+1 := by
  classical
  let e := n.factorization 3
  have ep : e≠0 := by obtain ⟨a,ha⟩ := odd; dsimp [e]; omega
  have w : ∀ d ∈ e.divisors.erase 1, ∃ p ∈ (((n.primeFactors.erase 2).erase 3).filter (fun q ↦ ¬3 ∣ 1+q^n.factorization q)), orderOf (3:ZMod p)=2*d := by
    intro d hd
    obtain ⟨ne,mem⟩ := mem_erase.mp hd
    have dd := (Nat.mem_divisors.mp mem).1
    have pos := Nat.pos_of_mem_divisors mem
    obtain ⟨p,pn,o,_⟩ := output_witness h odd dd (by omega)
    exact ⟨p,pn,o⟩
  choose! f hm ho using w
  have sz := Finset.card_le_card_of_injOn f (s:=e.divisors.erase 1) (t:=(((n.primeFactors.erase 2).erase 3).filter (fun q ↦ ¬3 ∣ 1+q^n.factorization q))) (fun d hd ↦ hm d hd) (by
    intro i hi j hj eq
    have a := ho i hi
    have b := ho j hj
    rw [eq] at a
    omega)
  have one : 1 ∈ e.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,ep⟩
  change e.divisors.card ≤ _
  have card := Finset.card_erase_add_one one
  omega

theorem source_budget {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    (((n.primeFactors.erase 2).erase 3).filter (fun q ↦ 3 ∣ 1+q^n.factorization q)).card ≤ n.factorization 3 := by
  have dv : 3^(((n.primeFactors.erase 2).erase 3).filter (fun q ↦ 3 ∣ 1+q^n.factorization q)).card ∣ 2*n := by
    rw [← prod_eq_two_mul h,← Finset.prod_const]
    refine (Finset.prod_dvd_prod_of_dvd _ _ (fun q hq ↦ (mem_filter.mp hq).2)).trans
      (Finset.prod_dvd_prod_of_subset (((n.primeFactors.erase 2).erase 3).filter (fun q ↦ 3 ∣ 1+q^n.factorization q)) n.primeFactors (fun q ↦ 1+q^n.factorization q)
        (fun q hq ↦ mem_of_mem_erase (mem_of_mem_erase (mem_filter.mp hq).1)))
  exact (Nat.prime_three.pow_dvd_iff_le_factorization h.2.ne').mp
    (((cop2 Nat.prime_three (by decide)).pow_left _).dvd_of_dvd_mul_left dv)

theorem support_budget {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    n.primeFactors.card ≤ (((n.primeFactors.erase 2).erase 3).filter (fun q ↦ ¬3 ∣ 1+q^n.factorization q)).card+n.factorization 3+2 := by
  have part : (((n.primeFactors.erase 2).erase 3).filter (fun q ↦ 3 ∣ 1+q^n.factorization q)).card+(((n.primeFactors.erase 2).erase 3).filter (fun q ↦ ¬3 ∣ 1+q^n.factorization q)).card=((n.primeFactors.erase 2).erase 3).card :=
    Finset.card_filter_add_card_filter_not ..
  have a := Finset.pred_card_le_card_erase (s:=n.primeFactors) (a:=2)
  have b := Finset.pred_card_le_card_erase (s:=n.primeFactors.erase 2) (a:=3)
  have cap := source_budget h
  omega

theorem omega_lt_tau {e : ℕ} (pos : e≠0) :
    (∑ p ∈ e.primeFactors, e.factorization p)+1 ≤ e.divisors.card := by
  rw [Nat.card_divisors pos]
  generalize e.primeFactors = S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [Finset.sum_insert hp,Finset.prod_insert hp]
    have pp : 1 ≤ ∏ j ∈ S, (e.factorization j+1) := Finset.one_le_prod' (fun _ _ ↦ by omega)
    nlinarith only [ih,Nat.mul_le_mul_left (e.factorization p) pp]

theorem smooth_exponent {n L : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (odd : Odd (n.factorization 3)) (smooth : ∀ p ∈ (n.factorization 3).primeFactors, p≤L) :
    n.factorization 3 ≤ (max 1 L)^(((n.primeFactors.erase 2).erase 3).filter (fun q ↦ ¬3 ∣ 1+q^n.factorization q)).card := by
  let e := n.factorization 3
  have ep : e≠0 := by obtain ⟨a,ha⟩ := odd; dsimp [e]; omega
  have sum := omega_lt_tau ep
  have db := divisor_budget h odd
  change e.divisors.card ≤ _ at db
  calc
    e = ∏ p ∈ e.primeFactors, p^e.factorization p := (prod_primeFactors_pow_self ep).symm
    _ ≤ ∏ p ∈ e.primeFactors, (max 1 L)^e.factorization p :=
      Finset.prod_le_prod' (fun p hp ↦ Nat.pow_le_pow_left ((smooth p hp).trans (le_max_right _ _)) _)
    _ = (max 1 L)^(∑ p ∈ e.primeFactors, e.factorization p) := by rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

end ThreeOutputs

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1

open ThreeOutputs
open Finset

/-- Uniformly bound the count of odd primes other than 3 whose local unitary
divisor sum is coprime to 3. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    3 ∈ S →
    (∀ d ∈ ({9, 15, 17, 21, 23, 25, 29, 31, 33, 35, 37, 39} : Finset ℕ), ¬ d ∣ n.factorization 3) →
    (5 ∈ S → ∀ dL ∈ ([(6, [13, 601, 7]), (10, [13, 41, 7]), (14, [234750601, 5953, 13]),
      (20, [241, 11]), (26, [13]),
      (28, [59509429687890001, 29754714843945001, 83, 7679233, 769, 7]),
      (34, [13, 1973, 7])] : List (ℕ × List ℕ)),
      n.factorization 5 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
      n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    ¬ 3 ∣ n.factorization 3 → ¬ 5 ∣ n.factorization 3 →
    (∃ u : ℕ, Odd u ∧ n.factorization 3 = 7 * u ∧ (u = 1 ∨ 7 ≤ u) ∧ ¬ 3 ∣ u ∧ ¬ 5 ∣ u) →
    547 ∣ n → (n.factorization 547 % 4 = 2 → 5 ∣ n ∧ 29921 ∣ n) →
    (∑ l ∈ (n.factorization 3).primeFactors, (n.factorization 3).factorization l) ≤
      ((n.primeFactors.erase 2).erase 3).card →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    (((n.primeFactors.erase 2).erase 3).filter (fun q ↦ ¬3 ∣ 1+q^n.factorization q)).card ≤ B

/-- For a bounded number of those primes, bound the prime factors of v3(n).
The multiplicities of these prime factors are unrestricted in this hypothesis. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    3 ∈ S →
    (∀ d ∈ ({9, 15, 17, 21, 23, 25, 29, 31, 33, 35, 37, 39} : Finset ℕ), ¬ d ∣ n.factorization 3) →
    (5 ∈ S → ∀ dL ∈ ([(6, [13, 601, 7]), (10, [13, 41, 7]), (14, [234750601, 5953, 13]),
      (20, [241, 11]), (26, [13]),
      (28, [59509429687890001, 29754714843945001, 83, 7679233, 769, 7]),
      (34, [13, 1973, 7])] : List (ℕ × List ℕ)),
      n.factorization 5 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    (7 ∈ S → ∀ dL ∈ ([(2, [5]), (19, [351121, 419]), (32, [7699649, 5]), (37, [149, 5])] : List (ℕ × List ℕ)),
      n.factorization 7 % (2 * dL.1) = dL.1 → ∃ c ∈ dL.2, c ∈ S) →
    ¬ 3 ∣ n.factorization 3 → ¬ 5 ∣ n.factorization 3 →
    (∃ u : ℕ, Odd u ∧ n.factorization 3 = 7 * u ∧ (u = 1 ∨ 7 ≤ u) ∧ ¬ 3 ∣ u ∧ ¬ 5 ∣ u) →
    547 ∣ n → (n.factorization 547 % 4 = 2 → 5 ∣ n ∧ 29921 ∣ n) →
    (∑ l ∈ (n.factorization 3).primeFactors, (n.factorization 3).factorization l) ≤
      ((n.primeFactors.erase 2).erase 3).card →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    (((n.primeFactors.erase 2).erase 3).filter (fun q ↦ ¬3 ∣ 1+q^n.factorization q)).card ≤ B → ∀ p ∈ (n.factorization 3).primeFactors, p ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
  rintro ⟨B,count⟩ limits
  obtain ⟨L,limit⟩ := limits B
  let W := B+(max 1 L)^B+2
  have fin := (Set.finite_Iic W).biUnion fun k _ ↦
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k
  obtain ⟨A,cap⟩ := (fin.image (padicValNat 2)).bddAbove
  refine ⟨A,?_⟩
  intro n hn S hs size three excludes five seven nt nf shift forced follows omegaBound covering
  have c := count n hn S hs size three excludes five seven nt nf shift forced follows omegaBound covering
  have smooth := limit n hn S hs size three excludes five seven nt nf shift forced follows omegaBound covering c
  obtain ⟨u,odd,eq,_⟩ := shift
  have oddE : Odd (n.factorization 3) := eq ▸ (show Odd 7 by decide).mul odd
  have e := smooth_exponent hn oddE smooth
  have su := support_budget hn
  have pe := Nat.pow_le_pow_right (by omega : 0 < max 1 L) c
  have bound : n.primeFactors.card ≤ W := by dsimp [W]; omega
  apply cap
  exact ⟨n,Set.mem_biUnion (x:=n.primeFactors.card) (Set.mem_Iic.mpr bound) ⟨hn,rfl⟩,rfl⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
