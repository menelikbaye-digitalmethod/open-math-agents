import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! In this branch the exponent of P=2424833 in the unitary perfect number
n is at least 256. A chain of distinct ternary-residue primes bounds the binary
supply. For any set of reciprocal simple suppliers, compare their product
with the cofactor in P^e+1. This bounds each layer of the supply that can
return to P. Quadratic reciprocity imposes a further cost on odd valuations.
The ambient identity is the unitary divisor formula of M. V. Subbarao and
L. J. Warren. The ninth Fermat factorization is due to A. K. Lenstra,
H. W. Lenstra Jr., M. S. Manasse and J. M. Pollard. We use Gauss's
quadratic reciprocity and the odd-prime lifting-the-exponent formula. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1

open Finset
open scoped Classical
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.Erdos1052C22 (prime_F9_1)

private theorem odd_support_product {T : Finset ℕ} (odd : ∀ q∈T, Odd q) : Odd (∏ q∈T,q) := by
  apply Nat.not_even_iff_odd.mp
  intro ev
  obtain ⟨q,hq,d⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp
    (even_iff_two_dvd.mp ev)
  exact (odd q hq).not_two_dvd_nat d

/-- A group of simple reciprocal suppliers cannot exhaust the target
valuation. After removing their common minimum there is still a deficit. -/
theorem reciprocal_cut {P e m : ℕ} {I : Finset ℕ} (w : ℕ → ℕ)
    (large : 5 ≤ P) (oddP : Odd P) (mp : 0 < m) (ne : I.Nonempty)
    (terms : ∀ q∈I, Odd q ∧ m≤w q ∧ P^(w q) ∣ q+1)
    (divides : (∏ q∈I,q) ∣ P^e+1) : (∑ q∈I,w q)+m < e := by
  classical
  let V := ∑ q∈I,w q
  let Q := ∏ q∈I,q
  let Z := P^V
  let M := P^m
  obtain ⟨r,hr⟩ := ne
  have term {q : ℕ} (hq : q∈I) : P^(w q)≤q ∧ 3*P^(w q)≤2*q := by
    obtain ⟨qo,level,hit⟩ := terms q hq
    have cop := Nat.prime_two.coprime_iff_not_dvd.mpr (oddP.pow (n:=w q)).not_two_dvd_nat
    have div : 2*P^(w q) ∣ q+1 := cop.mul_dvd_of_dvd_of_dvd (even_iff_two_dvd.mp qo.add_one) hit
    have bound := Nat.le_of_dvd (Nat.succ_pos q) div
    have scale := Nat.le_self_pow (show w q ≠ 0 by omega) P
    omega
  have residual : P^(∑ q∈I.erase r,w q) ≤ ∏ q∈I.erase r,q := by
    rw [←Finset.prod_pow_eq_pow_sum]
    exact prod_le_prod' (fun q hq => (term (mem_of_mem_erase hq)).1)
  have ratio : 3*Z≤2*Q := by
    have es := sum_erase_add I w hr
    have eq := prod_erase_mul I id hr
    change (∏ q∈I.erase r,q)*r=Q at eq
    calc 3*Z = P^(∑ q∈I.erase r,w q)*(3*P^(w r)) := by
           dsimp only [Z,V]; rw [←es,pow_add]; ring
         _ ≤ (∏ q∈I.erase r,q)*(2*r) := Nat.mul_le_mul residual (term hr).2
         _ = 2*Q := by rw [←eq]; ring
  obtain ⟨J,prod⟩ := divides
  change P^e+1=Q*J at prod
  have qo : Odd Q := odd_support_product (fun q hq => (terms q hq).1)
  have je : Even J := by
    have ev : Even (Q*J) := prod ▸ (oddP.pow (n:=e)).add_one
    exact (Nat.even_mul.mp ev).resolve_left (Nat.not_even_iff_odd.mpr qo)
  have jl : 2≤J := by
    obtain ⟨j,hj⟩ := je
    by_contra! low
    have z : J=0 := by omega
    rw [z,mul_zero] at prod
    omega
  have vlow : m≤V := le_trans (terms r hr).2.1 (single_le_sum (fun q _ => Nat.zero_le (w q)) hr)
  have ml : 5≤M := large.trans (Nat.le_self_pow mp.ne' P)
  have zl : 5≤Z := large.trans (Nat.le_self_pow (show V ≠ 0 by omega) P)
  have ve : V<e := by
    by_contra! bad
    have pe : P^e≤Z := Nat.pow_le_pow_right (by omega) bad
    have twice := Nat.mul_le_mul_left Q jl
    omega
  have mpow : M ∣ P^e := pow_dvd_pow P (by omega)
  have mq (q : ℕ) (hq : q∈I) : (q : ZMod M) = -1 := by
    have z := (ZMod.natCast_eq_zero_iff (q+1) M).mpr
      ((pow_dvd_pow P (terms q hq).2.1).trans (terms q hq).2.2)
    push_cast at z
    exact eq_neg_of_add_eq_zero_left z
  have sign : (Q : ZMod M) = (-1)^I.card := by
    dsimp only [Q]
    push_cast
    calc (∏ q∈I,(q:ZMod M)) = ∏ _q∈I,(-1:ZMod M) := prod_congr rfl mq
         _ = _ := prod_const _
  have reduced : (Q:ZMod M)*(J:ZMod M)=1 := by
    have h := congrArg (fun u : ℕ => (u:ZMod M)) prod
    have zero := (ZMod.natCast_eq_zero_iff (P^e) M).mpr mpow
    rw [Nat.cast_add,zero,Nat.cast_one,Nat.cast_mul,zero_add] at h
    exact h.symm
  have sign2 : ((-1:ZMod M)^I.card)*((-1)^I.card)=1 := by rw [←mul_pow]; simp
  have residue : (J:ZMod M)=(-1)^I.card := by
    calc (J:ZMod M)=(-1)^I.card*((Q:ZMod M)*(J:ZMod M)) := by rw [sign,←mul_assoc,sign2,one_mul]
         _ = _ := by rw [reduced,mul_one]
  have lower : M≤J+1 := by
    rcases Nat.even_or_odd I.card with even|odd
    · rw [even.neg_one_pow] at residue
      have mod : J%M=1 := by
        have h := (ZMod.natCast_eq_natCast_iff J 1 M).mp (by simpa only [Nat.cast_one] using residue)
        change J%M=1%M at h
        rw [Nat.mod_eq_of_lt (by omega : 1<M)] at h
        exact h
      by_contra! small
      rw [Nat.mod_eq_of_lt (by omega : J<M)] at mod
      omega
    · rw [odd.neg_one_pow] at residue
      apply Nat.le_of_dvd (Nat.succ_pos J)
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      rw [residue]; ring
  by_contra! small
  have cap : P^e≤Z*M := by
    dsimp only [Z,V,M]
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by omega) small
  have gap : 2*M+1≤3*J := by omega
  have weighted := Nat.mul_le_mul_left Z gap
  have upper := Nat.mul_le_mul_right J ratio
  nlinarith only [weighted,upper,cap,prod,zl]

/-- Peeling the least donation first bounds the original exponent by an
explicit multiple of the p-adic supply left outside all reciprocal edges. -/
theorem reciprocal_growth {e : ℕ} (R : Finset ℕ) (w : ℕ → ℕ)
    (cut : ∀ I ⊆ R, ∀ r∈I, (∀ q∈I, w r≤w q) → (∑ q∈I,w q)+w r<e) :
    e-1 ≤ 2^R.card*(e-(∑ q∈R,w q)-1) := by
  classical
  induction R using Finset.strongInductionOn with
  | _ T ih =>
    by_cases empty : T=∅
    · simp [empty]
    · obtain ⟨r,hr,least⟩ := T.exists_min_image w (nonempty_iff_ne_empty.mpr empty)
      have smaller := T.erase_ssubset hr
      have sub := ih (T.erase r) smaller (fun I hI => cut I (hI.trans (erase_subset r T)))
      have gap := cut T (fun _ h => h) r hr least
      have sums := sum_erase_add T w hr
      have size := card_erase_add_one hr
      have rem : e-(∑ q∈T.erase r,w q)-1 ≤ 2*(e-(∑ q∈T,w q)-1) := by omega
      calc e-1 ≤ 2^(T.erase r).card*(e-(∑ q∈T.erase r,w q)-1) := sub
           _ ≤ 2^(T.erase r).card*(2*(e-(∑ q∈T,w q)-1)) := Nat.mul_le_mul_left _ rem
           _ = 2^T.card*(e-(∑ q∈T,w q)-1) := by rw [←size,pow_succ]; ring

/-- Odd valuations have a much larger cost in the product of reciprocal
suppliers. The unused p-adic exponent must pay that cost. -/
theorem odd_reciprocal_mass {P e : ℕ} (R : Finset ℕ) (w : ℕ → ℕ)
    (podd : Odd P) (pos : 0<P) (terms : ∀ q∈R, Odd q ∧ P^(w q)≤q ∧
      (Odd (w q) → 1024*P^(w q)≤q)) (within : (∑ q∈R,w q)≤e)
    (divides : (∏ q∈R,q) ∣ P^e+1) :
    1024^(R.filter (fun q => Odd (w q))).card ≤ P^(e-(∑ q∈R,w q)) := by
  classical
  let V := ∑ q∈R,w q
  let Q := ∏ q∈R,q
  let c := fun q => if Odd (w q) then 1024 else (1:ℕ)
  have coeff : (∏ q∈R,c q)=1024^(R.filter (fun q => Odd (w q))).card := by
    dsimp only [c]
    rw [prod_ite]
    simp
  have lb : 1024^(R.filter (fun q => Odd (w q))).card*P^V ≤ Q := by
    rw [←coeff,show P^V=∏ q∈R,P^(w q) by rw [prod_pow_eq_pow_sum],←prod_mul_distrib]
    apply prod_le_prod'
    intro q hq
    obtain ⟨_,lo,hi⟩ := terms q hq
    by_cases odd : Odd (w q)
    · simpa only [c,if_pos odd] using hi odd
    · simpa only [c,if_neg odd,one_mul] using lo
  have le := Nat.le_of_dvd (Nat.succ_pos _) divides
  change Q≤P^e+1 at le
  have qodd : Odd Q := odd_support_product (fun q hq => (terms q hq).1)
  have diff : Q≠P^e+1 := fun eq =>
    (Nat.not_even_iff_odd.mpr qodd) (eq ▸ (podd.pow (n:=e)).add_one)
  have full : P^(e-V)*P^V=P^e := by rw [←pow_add,Nat.sub_add_cancel within]
  refine Nat.le_of_mul_le_mul_right (c:=P^V) ?_ (pow_pos pos V)
  rw [full]
  exact lb.trans (by omega)

private theorem seed_and_odd_ledger {n P : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (pp : P.Prime) (p2 : P≠2) (two : 2∈n.primeFactors) :
    n.factorization P = (2^padicValNat 2 n+1).factorization P+
      ∑ q∈n.primeFactors.erase 2,(1+q^n.factorization q).factorization P := by
  have balance := congrArg (fun u : ℕ => u.factorization P)
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn)
  rw [Nat.factorization_prod_apply (fun q _ => by positivity),
    Nat.factorization_mul (by decide : 2≠0) hn.2.ne',Finsupp.add_apply] at balance
  have other := Nat.factorization_eq_zero_of_not_dvd
    (fun h : P ∣ 2 => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h))
  rw [other,zero_add,←sum_erase_add _ _ two] at balance
  rw [Nat.factorization_def n Nat.prime_two,Nat.add_comm 1] at balance
  omega

private theorem bounded_exponent {e r v k c : ℕ} (ep : 0 < e)
    (growth : e-1≤2^r*v) (rc : r≤k) (vc : v≤c) : e≤2^k*c+1 := by
  have h := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0<2) rc) vc
  calc e = e-1+1 := (Nat.sub_add_cancel ep).symm
       _ ≤ 2^k*c+1 := Nat.add_le_add_right (growth.trans h) 1

private theorem remaining_sources (D R : Finset ℕ) (w : ℕ → ℕ) (inside : R⊆D) :
    let U := D.filter (fun q => q∉R ∧ 0<w q)
    (∑ q∈D,w q) = (∑ q∈R,w q)+(∑ q∈U,w q) := by
  classical
  intro U
  have sub : R∪U ⊆ D := by
    intro q hq
    rcases mem_union.mp hq with r|u
    · exact inside r
    · exact (mem_filter.mp u).1
  have same : (∑ q∈R∪U,w q)=∑ q∈D,w q := sum_subset sub (by
    intro q qD outside
    by_contra! h
    by_cases r : q∈R
    · exact outside (mem_union_left _ r)
    · exact outside (mem_union_right _ (mem_filter.mpr ⟨qD,r,by omega⟩)))
  have dis : Disjoint R U := disjoint_left.mpr (fun q r u => (mem_filter.mp u).2.1 r)
  rwa [sum_union dis,eq_comm] at same

private theorem reciprocal_dyadic_divisor {m u : ℕ} (div : u ∣ 2*m) (non : ¬u ∣ m) :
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

/-- A reciprocal prime is one modulo 1024. The transfer back to P has
multiplier two modulo 1024; if the P-adic transfer is odd, multiplier
two itself would make q divisible by three. -/
theorem reciprocal_floor {q e : ℕ} (pp : Nat.Prime 2424833) (qp : q.Prime)
    (q2 : q≠2) (different : 2424833≠q) (ep : 0<e) (depth : 256 ∣ e)
    (edge : q ∣ 2424833^e+1) (back : 2424833 ∣ q+1) :
    let w := (q+1).factorization 2424833
    let O := orderOf (2424833 : ZMod q)
    O.factorization 2=e.factorization 2+1 ∧ O ∣ (q-1)/2 ∧
    1024 ∣ q-1 ∧ ((q+1)/2424833^w)%1024=2 ∧ 2424833^w ≤ q ∧
    (Odd w → 1024*2424833^w ≤ q) := by
  intro w O
  have : Fact (Nat.Prime 2424833) := ⟨pp⟩
  have : Fact q.Prime := ⟨qp⟩
  let x := (2424833 : ZMod q)
  have qodd := qp.odd_of_ne_two q2
  have xn : x≠0 := by
    intro z
    have d := (ZMod.natCast_eq_zero_iff 2424833 q).mp (show ((2424833:ℕ):ZMod q)=0 by simpa only [Nat.cast_ofNat] using z)
    exact different ((Nat.prime_dvd_prime_iff_eq qp pp).mp d).symm
  have zero := (ZMod.natCast_eq_zero_iff (2424833^e+1) q).mpr edge
  push_cast at zero
  have minus : x^e=-1 := eq_neg_of_add_eq_zero_left zero
  have neg : (-1 : ZMod q)≠1 := by
    intro same
    have two : (2 : ZMod q)=0 := by linear_combination -same
    exact q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using two)))
  have od : O ∣ 2*e := orderOf_dvd_iff_pow_eq_one.mpr (by
    change x^(2*e)=1
    rw [Nat.mul_comm,pow_mul,minus]; norm_num)
  have no : ¬O ∣ e := fun dv => neg (minus.symm.trans (orderOf_dvd_iff_pow_eq_one.mp dv))
  have ov := reciprocal_dyadic_divisor od no
  have qb := (ZMod.natCast_eq_zero_iff (q+1) 2424833).mpr back
  push_cast at qb
  have qm : (q : ZMod 2424833) = -1 := eq_neg_of_add_eq_zero_left qb
  have qs : IsSquare (q : ZMod 2424833) := qm ▸ ZMod.exists_sq_eq_neg_one_iff.mpr (by decide)
  have square : IsSquare x :=
    (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p:=2424833) (q:=q) (by decide) q2).mp qs
  have half := orderOf_dvd_iff_pow_eq_one.mpr ((ZMod.euler_criterion q xn).mp square)
  change O ∣ q/2 at half
  have hh : q/2=(q-1)/2 := by
    clear * - qodd
    obtain ⟨j,h⟩ := qodd
    omega
  rw [hh] at half
  have oz : O≠0 := by
    clear * - od ep
    intro eq
    rw [eq,zero_dvd_iff] at od
    omega
  have t8 : 8≤e.factorization 2 := (Nat.prime_two.pow_dvd_iff_le_factorization ep.ne').mp depth
  have dlo : 512 ∣ O := (Nat.prime_two.pow_dvd_iff_le_factorization oz).mpr (by clear * - ov t8; omega : 9≤O.factorization 2)
  have halfDiv := dlo.trans half
  have qmod : 1024 ∣ q-1 := by
    clear * - qodd halfDiv
    obtain ⟨j,h⟩ := qodd
    omega
  let C := 2424833^w
  let k := (q+1)/C
  have M : C*k=q+1 := Nat.ordProj_mul_ordCompl_eq_self (q+1) 2424833
  have base : 2424833 ≡ 1 [MOD 1024] := by decide
  have cp : C ≡ 1 [MOD 1024] := by simpa only [C,one_pow] using base.pow w
  have kr : k%1024=2 := by
    have prod := cp.mul_right k
    rw [M,one_mul] at prod
    change (q+1)%1024=k%1024 at prod
    clear * - prod qmod qodd
    obtain ⟨j,h⟩ := qodd
    omega
  have cz : 0<C := pow_pos (by decide) _
  have k2 : 2≤k := kr ▸ Nat.mod_le k 1024
  have lower := Nat.mul_le_mul_left C k2
  refine ⟨ov,half,qmod,kr,by change C≤q; clear * - lower M cz; omega,?_⟩
  intro odd
  have kn : k≠2 := by
    intro two
    have base3 : 2424833 ≡ 2 [MOD 3] := by decide
    have sq3 : 2424833^2 ≡ 1 [MOD 3] := (base3.pow 2).trans (by decide)
    obtain ⟨j,h⟩ := odd
    have wo : w=2*j+1 := by clear * - h; omega
    have cr : C%3=2 := by
      have eq := (sq3.pow j).mul base3
      simpa only [C,wo,pow_succ 2424833 (2*j),pow_mul,one_pow,one_mul,Nat.ModEq] using eq
    have dq : 3 ∣ q := by
      rw [two] at M
      clear * - M cr
      omega
    have tq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three qp).mp dq
    have wpos := (pp.dvd_iff_one_le_factorization (Nat.succ_ne_zero _)).mp back
    change 1≤w at wpos
    have bigC : 2424833 ≤ C := Nat.le_self_pow (by clear * - wpos; omega : w≠0) 2424833
    rw [two] at M
    clear * - M bigC tq
    omega
  have kl : 1026≤k := by
    have key := Nat.mod_add_div k 1024
    rw [kr] at key
    clear * - key kn
    rcases j : k/1024 with _ | j <;> rw [j] at key <;> omega
  have h := Nat.mul_le_mul_left C kl
  change 1024*C≤q
  clear * - h M cz
  omega

/-- If a divisor of P^e+1 is minus one modulo P^w, both divisor and
complement have that residue. The second base-P^w digit forces e>3w. -/
theorem reciprocal_carry {P q e w : ℕ} (P7 : 7 ≤ P) (wp : 0<w)
    (hit : q ∣ P^e+1) (back : P^w ∣ q+1) : 3*w<e := by
  let C := P^w
  have Pp : 0<P := by omega
  have C7 : 7 ≤ C := P7.trans (Nat.le_self_pow wp.ne' P)
  have cp : 0<C := by omega
  have ppos : 0<P^e := pow_pos Pp _
  have qu : q ≤ P^e+1 := Nat.le_of_dvd (Nat.succ_pos _) hit
  have qc : C ≤ q+1 := Nat.le_of_dvd (Nat.succ_pos _) back
  have we : w ≤ e := by
    by_contra! small
    have grow : P^(e+1) ≤ C := Nat.pow_le_pow_right Pp small
    rw [pow_succ] at grow
    have big := Nat.mul_le_mul_left (P^e) P7
    nlinarith only [qc,qu,grow,big,ppos]
  have ce : C ∣ P^e := pow_dvd_pow P we
  obtain ⟨m,hm⟩ := hit
  have md : m ∣ P^e+1 := hm ▸ dvd_mul_left _ _
  have qd : q ∣ P^e+1 := hm ▸ dvd_mul_right _ _
  have mC : C ∣ m+1 := by
    have d : C ∣ (q+1)*m := back.mul_right _
    have eq : (q+1)*m=P^e+(m+1) := by nlinarith only [hm]
    exact (Nat.dvd_add_iff_right ce).mpr (eq ▸ d)
  obtain ⟨A,hA⟩ := back
  change q+1=C*A at hA
  obtain ⟨B,hB⟩ := mC
  have both {x a : ℕ} (xd : x ∣ P^e+1) (rep : x+1=C*a) : 2 ≤ a := by
    by_contra! low
    have a1 : a=1 := by
      by_contra ne
      have a0 : a=0 := by omega
      rw [a0,mul_zero] at rep
      omega
    rw [a1,mul_one] at rep
    have dx : P-1 ∣ x := by
      have pred : P-1 ∣ C-1 := by simpa only [C,one_pow] using Nat.sub_dvd_pow_sub_pow P 1 w
      rwa [←rep,Nat.add_sub_cancel] at pred
    have de : P-1 ∣ P^e-1 := by simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow P 1 e
    have two : P-1 ∣ 2 := by
      have dvd := Nat.dvd_sub (dx.trans xd) de
      rwa [show P^e+1-(P^e-1)=2 by omega] at dvd
    have := Nat.le_of_dvd (by decide : 0<2) two
    omega
  have a2 := both qd hA
  have b2 := both md hB
  have qc2 := Nat.mul_le_mul_left C a2
  have mc2 := Nat.mul_le_mul_left C b2
  have q1 : C+1 ≤ q := by omega
  have m1 : C+1 ≤ m := by omega
  have sq : C^2<P^e := by
    have g := Nat.mul_le_mul q1 m1
    nlinarith only [g,hm,C7]
  have we2 : w+w ≤ e := by
    by_contra! bad
    have cap := Nat.pow_le_pow_right Pp bad.le
    rw [pow_add] at cap
    change P^e ≤ C*C at cap
    nlinarith only [sq,cap]
  have ce2 : C*C ∣ P^e := by simpa only [C,pow_add] using pow_dvd_pow P we2
  have identity : P^e+C*(A+B)=C*C*(A*B) := by
    calc P^e+C*(A+B) = (q+1)*(m+1) := by rw [mul_add,←hA,←hB]; nlinarith only [hm]
         _ = C*C*(A*B) := by rw [hA,hB]; ring
  have div : C*C ∣ C*(A+B) := (Nat.dvd_add_iff_right ce2).mpr (identity ▸ dvd_mul_right _ _)
  have sd : C ∣ A+B := Nat.dvd_of_mul_dvd_mul_left cp div
  have sc : C ≤ A+B := Nat.le_of_dvd (by omega) sd
  have ab : 2*(A+B) ≤ A*B+4 := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le a2
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le b2
    nlinarith only [Nat.zero_le (u*v)]
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le sc
  have abScale := Nat.mul_le_mul_left (C*C) ab
  rw [ht] at abScale identity
  have ct : C*t ≤ (2*(C*C))*t := Nat.mul_le_mul_right t
    (by nlinarith only [Nat.mul_le_mul_right C C7])
  have maj := Nat.mul_le_mul_right (C*C) C7
  have cubes : C^3<P^e := by nlinarith only [abScale,identity,ct,maj,Nat.mul_pos cp cp]
  by_contra! rev
  have cap := Nat.pow_le_pow_right Pp rev
  rw [Nat.mul_comm 3 w,pow_mul] at cap
  exact (not_le_of_gt cubes) cap

private theorem reciprocal_odd_quotient (x k : ℕ) (hk : Odd k) :
    ((x^k+1)/(x+1))*(x+1)=x^k+1 := by
  apply Nat.div_mul_cancel
  simpa only [one_pow] using hk.nat_add_dvd_pow_add_pow x 1

private theorem reciprocal_layer_val {r x k : ℕ} (pr : r.Prime) (ro : Odd r) (ko : Odd k)
    (rx : r ∣ x+1) : ((x^k+1)/(x+1)).factorization r=k.factorization r := by
  have : Fact r.Prime := ⟨pr⟩
  have unit : ¬r ∣ x := fun dv => pr.not_dvd_one ((Nat.dvd_add_iff_right dv).mpr rx)
  have lte := padicValNat.pow_add_pow ro rx unit ko
  simp only [one_pow,←Nat.factorization_def _ pr] at lte
  have eq := reciprocal_odd_quotient x k ko
  have q0 : (x^k+1)/(x+1) ≠ 0 := by intro z; rw [z,zero_mul] at eq; exact Nat.succ_ne_zero _ eq.symm
  rw [←eq,Nat.factorization_mul q0 (by omega),Finsupp.add_apply] at lte
  omega

private theorem reciprocal_mod_one (x : ℕ) (h : ((x%3)*2)%3=2) : x%3=1 := by omega

private theorem reciprocal_mod_two (x : ℕ) (h : (2*(x%3))%3=1) : x%3=2 := by omega

set_option maxHeartbeats 600000 in
private theorem reciprocal_tower {B P m : ℕ} {S : Finset ℕ} (pp : P.Prime) (po : Odd P)
    (p2 : P%3=2) (be : Even B) (b3 : Nat.ModEq 3 B 1) (b5 : Nat.ModEq 5 B 1)
    (base : P ∣ B+1) (strict : (B+1).factorization P=1) (mo : Odd m) (member : P ∈ S)
    (force : ∀ r : ℕ, r.Prime → r%3=2 → r ≠ 2 → r ≠ 5 → r ∣ B^m+1 → ¬ r ∣ B+1 → r ∈ S) :
    m.factorization P+1 ≤ S.card ∧ (B^m+1).factorization P=m.factorization P+1 := by
  classical
  let v := m.factorization P
  let F := fun i : ℕ => B^(P^i)+1
  let Q := fun i : ℕ => F (i+1)/F i
  have ip : P.factorization P=1 := pp.factorization_self
  have seed_val : (B^m+1).factorization P=v+1 := by
    have : Fact P.Prime := ⟨pp⟩
    have unit : ¬P ∣ B := fun h => pp.not_dvd_one ((Nat.dvd_add_iff_right h).mpr base)
    have e := padicValNat.pow_add_pow po base unit mo
    simp only [one_pow,←Nat.factorization_def _ pp,strict] at e
    rw [e,add_comm]
  have fdef (i : ℕ) : F (i+1)=(B^(P^i))^P+1 := by dsimp only [F]; rw [pow_succ,pow_mul]
  have qmul (i : ℕ) : Q i*F i=F (i+1) := by
    dsimp only [Q]; rw [fdef]; exact reciprocal_odd_quotient _ _ po
  have prevLayer (i : ℕ) : F i ∣ F (i+1) := by
    calc F i ∣ Q i * F i := dvd_mul_left _ _
         _ = F (i+1) := qmul i
  have curLayer (i : ℕ) : Q i ∣ F (i+1) := by
    calc Q i ∣ Q i * F i := dvd_mul_right _ _
         _ = F (i+1) := qmul i
  have chain {i j : ℕ} (le : i≤j) : F i ∣ F j := by
    induction j,le using Nat.le_induction with
    | base => exact dvd_rfl
    | succ j _ ih => exact ih.trans (prevLayer j)
  have pF (i : ℕ) : P ∣ F i := by
    have d : F 0 ∣ F i := chain (Nat.zero_le i)
    apply dvd_trans _ d
    simpa [F] using base
  have qval (i r : ℕ) (rp : r.Prime) (ro : Odd r) (dv : r ∣ F i) :
      (Q i).factorization r=P.factorization r := by
    dsimp only [Q]; rw [fdef]; exact reciprocal_layer_val rp ro po dv
  have f3 (i : ℕ) : (F i)%3=2 := by
    simpa only [F,Nat.ModEq,one_pow,Nat.reduceAdd,Nat.reduceMod] using (b3.pow (P^i)).add_right 1
  have oddseed : Odd (B^m+1) := (be.pow_of_ne_zero mo.pos.ne').add_one
  have fiveSeed : ¬5 ∣ B^m+1 := by
    have e : Nat.ModEq 5 (B^m+1) 2 := by simpa only [one_pow] using (b5.pow m).add_right 1
    exact fun h => (by decide : ¬5 ∣ 2) ((e.dvd_iff (dvd_refl 5)).mp h)
  have fdiv {i : ℕ} (hi : i ≤ v) : F i ∣ B^m+1 := by
    obtain ⟨u,eu⟩ := (pp.pow_dvd_iff_le_factorization mo.pos.ne').mpr hi
    have uodd : Odd u := (Nat.odd_mul.mp (eu ▸ mo)).2
    rw [eu,pow_mul]
    simpa only [F,one_pow] using uodd.nat_add_dvd_pow_add_pow (B^(P^i)) 1
  have witnesses (i : ℕ) (hi : i<v) : ∃ r ∈ S.erase P, r.Prime ∧ Odd r ∧ r ∣ Q i := by
    have val : (Q i).factorization P=1 := (qval i P pp po (pF i)).trans ip
    have pQ : P ∣ Q i := Nat.dvd_of_factorization_pos (by omega)
    obtain ⟨T,eq⟩ := pQ
    have nQ : Q i ≠ 0 := by intro z; rw [z] at val; simp at val
    have pmiss : ¬P ∣ T := by
      intro pt
      have sq : P^2 ∣ Q i := by rw [eq,pow_two]; exact Nat.mul_dvd_mul_left P pt
      have h := (pp.pow_dvd_iff_le_factorization nQ).mp sq
      omega
    have qmod : Q i%3=1 := by
      have e := congrArg (fun u : ℕ => u%3) (qmul i)
      change (Q i*F i)%3=F (i+1)%3 at e
      rw [Nat.mul_mod,f3 i,f3 (i+1)] at e
      exact reciprocal_mod_one _ e
    have tmod : T%3=2 := by rw [eq,Nat.mul_mod,p2] at qmod; exact reciprocal_mod_two _ qmod
    obtain ⟨r,rp,rt,r3⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 T tmod
    have rQ : r ∣ Q i := by rw [eq]; exact rt.mul_left P
    have seed : r ∣ B^m+1 := (rQ.trans (curLayer i)).trans (fdiv (Nat.succ_le_of_lt hi))
    have r2 : r ≠ 2 := fun e => oddseed.not_two_dvd_nat (e ▸ seed)
    have r5 : r ≠ 5 := fun e => fiveSeed (e ▸ seed)
    have diff : r ≠ P := fun e => pmiss (e ▸ rt)
    have fresh : ¬ r ∣ B+1 := by
      intro d
      have d0 : r ∣ F 0 := by simpa only [F,pow_zero,pow_one] using d
      have zero := qval i r rp (rp.odd_of_ne_two r2) (d0.trans (chain (Nat.zero_le i)))
      have rnp : ¬r ∣ P := fun h => diff ((Nat.prime_dvd_prime_iff_eq rp pp).mp h)
      rw [Nat.factorization_eq_zero_of_not_dvd rnp] at zero
      exact (Nat.ne_of_gt (rp.factorization_pos_of_dvd nQ rQ)) zero
    exact ⟨r,Finset.mem_erase.mpr ⟨diff,force r rp r3 r2 r5 seed fresh⟩,rp,rp.odd_of_ne_two r2,rQ⟩
  let pick (i : ℕ) := if hi : i<v then (witnesses i hi).choose else P
  have spec (i : ℕ) (hi : i<v) : pick i ∈ S.erase P ∧ (pick i).Prime ∧ Odd (pick i) ∧ pick i ∣ Q i := by
    simpa only [pick,dif_pos hi] using (witnesses i hi).choose_spec
  have apart {i j : ℕ} (ij : i<j) (jv : j<v) : pick i ≠ pick j := by
    intro eq
    obtain ⟨outside,rp,ro,first⟩ := spec i (ij.trans jv)
    have toF : pick i ∣ F (i+1) := first.trans (curLayer i)
    have hits : pick i ∣ Q j := eq ▸ (spec j jv).2.2.2
    have prior := qval j (pick i) rp ro (toF.trans (chain (Nat.succ_le_of_lt ij)))
    have no : ¬pick i ∣ P := fun d => (Finset.mem_erase.mp outside).1 ((Nat.prime_dvd_prime_iff_eq rp pp).mp d)
    rw [Nat.factorization_eq_zero_of_not_dvd no] at prior
    have nQ : Q j ≠ 0 := by
      have e := qmul j
      intro z
      rw [z,zero_mul] at e
      exact Nat.succ_ne_zero _ e.symm
    have lo := rp.factorization_pos_of_dvd nQ hits
    exact (Nat.ne_of_gt lo) prior
  have count : (Finset.range v).card ≤ (S.erase P).card := by
    apply Finset.card_le_card_of_injOn pick
    · intro i hi
      exact (spec i (Finset.mem_range.mp hi)).1
    · intro i hi j hj eq
      rcases lt_trichotomy i j with lt|e|gt
      · exact (apart lt (Finset.mem_range.mp hj) eq).elim
      · exact e
      · exact (apart gt (Finset.mem_range.mp hi) eq.symm).elim
  have sc := Finset.card_erase_add_one member
  rw [Finset.card_range] at count
  exact ⟨by omega,seed_val⟩

/-- Every extra copy of 2424833 in the binary exponent forces a different
ordinary prime which is two modulo three. The distinguished prime itself
uses a further place in the support. -/
private theorem reciprocal_seed_bound_fresh {a : ℕ} {S : Finset ℕ} (phase : a%1024=512)
    (member : 2424833 ∈ S)
    (force : ∀ r : ℕ, r.Prime → r%3=2 → r ≠ 2 → r ≠ 5 → r ∣ 2^a+1 → ¬ r ∣ 2^512+1 → r ∈ S) :
    a.factorization 2424833+1 ≤ S.card ∧
      (2^a+1).factorization 2424833=a.factorization 2424833+1 := by
  let P : ℕ := 2424833
  let B : ℕ := 2^512
  let m := a/512
  have pp : P.Prime := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.Erdos1052C22.prime_F9_1
  have am : a=512*m := by dsimp [m]; omega
  have mo : Odd m := Nat.odd_iff.mpr (by dsimp [m]; omega)
  have vm : a.factorization P=m.factorization P := by
    rw [am,Nat.factorization_mul (by decide) mo.pos.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬P ∣ 512),zero_add]
  have base : P ∣ B+1 := by decide +kernel
  have base_no : ¬P^2 ∣ B+1 := by decide +kernel
  have strict : (B+1).factorization P=1 := by
    have lo : 1 ≤ (B+1).factorization P := (pp.dvd_iff_one_le_factorization (Nat.succ_ne_zero B)).mp base
    have hi : ¬2 ≤ (B+1).factorization P := fun h => base_no ((pp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero B)).mpr h)
    exact Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hi)) lo
  have seed_eq : 2^a+1=B^m+1 := by rw [am,pow_mul]
  have liftForce (r : ℕ) (rp : r.Prime) (hr : r%3=2) (r2 : r ≠ 2) (r5 : r ≠ 5)
      (d : r ∣ B^m+1) (fresh : ¬r ∣ B+1) : r ∈ S := by
    apply force r rp hr r2 r5 _ fresh
    rw [seed_eq]
    exact d
  have be : Even B := (by decide : Even (2:ℕ)).pow_of_ne_zero (by decide : (512:ℕ)≠0)
  have data := reciprocal_tower pp (by decide) (by decide) be
    (by decide +kernel) (by decide +kernel) base strict mo member liftForce
  change a.factorization P+1 ≤ S.card ∧ (2^a+1).factorization P=a.factorization P+1
  simpa only [vm,seed_eq] using data


/-- Three pairwise different residue-two roots already occur in the base
layer. Each further odd-power layer needs a new residue-two prime. -/
theorem reciprocal_seed_three {a : ℕ} {S : Finset ℕ} (phase : a%1024=512)
    (member : 2424833 ∈ S)
    (force : ∀ r : ℕ, r.Prime → r%3=2 → r ≠ 2 → r ≠ 5 → r ∣ 2^a+1 → r ∈ S) :
    a.factorization 2424833+3 ≤ S.card ∧
      (2^a+1).factorization 2424833=a.factorization 2424833+1 := by
  classical
  let C : ℕ := 7455602825647884208337395736200454918783366342657
  let D : ℕ := 741640062627530801524787141901937474059940781097519023905821316144415759504705008092818711693940737
  have powdiv : (2:ℕ)^512+1 ∣ 2^a+1 := by
    let m := a/512
    have am : a=512*m := by dsimp [m]; clear * - phase; omega
    have odd : Odd m := Nat.odd_iff.mpr (by dsimp [m]; clear * - phase; omega)
    rw [am,pow_mul]
    simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow ((2:ℕ)^512) 1
  have get (x : ℕ) (divisor : x∣2^512+1) (away : ¬2424833∣x) (x2 : ¬2∣x)
      (x5 : ¬5∣x) (x3 : x%3=2) : ∃r∈S, r.Prime ∧ r∣x ∧ r≠2424833 ∧ r∣2^512+1 := by
    obtain ⟨r,pr,rd,r3⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 x x3
    have d := rd.trans divisor
    exact ⟨r,force r pr r3 (fun e => x2 (e ▸ rd)) (fun e => x5 (e ▸ rd)) (d.trans powdiv),
      pr,rd,fun e => away (e ▸ rd),d⟩
  obtain ⟨r,rm,pr,rd,rP,rb⟩ := get C (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨s,sm,_,sd,sP,sb⟩ := get D (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have cop : C.gcd D=1 := by decide +kernel
  have apart : s≠r := by
    intro e
    have rD : r∣D := e ▸ sd
    have divisor := Nat.dvd_gcd rd rD
    rw [cop] at divisor
    exact pr.not_dvd_one divisor
  have ms : s∈S.erase r := Finset.mem_erase.mpr ⟨apart,sm⟩
  have pm : 2424833 ∈ (S.erase r).erase s := Finset.mem_erase.mpr
    ⟨sP.symm,Finset.mem_erase.mpr ⟨rP.symm,member⟩⟩
  have forced (q : ℕ) (pq : q.Prime) (q3 : q%3=2) (q2 : q≠2) (q5 : q≠5)
      (qroot : q∣2^a+1) (fresh : ¬q∣2^512+1) : q∈(S.erase r).erase s := by
    apply Finset.mem_erase.mpr
    refine ⟨fun e => fresh (e ▸ sb),Finset.mem_erase.mpr ⟨fun e => fresh (e ▸ rb),?_⟩⟩
    exact force q pq q3 q2 q5 qroot
  obtain ⟨bound,val⟩ := reciprocal_seed_bound_fresh phase pm forced
  have cardR := Finset.card_erase_add_one rm
  have cardS := Finset.card_erase_add_one ms
  exact ⟨by clear * - bound cardR cardS; omega,val⟩

/-- The simple prime 5 occupies the unique outgoing copy of 3, so every
other odd root in the same residue class belongs to repeated support. -/
private theorem binary_ternary_support {n : ℕ} {S : Finset ℕ}
    (perfect : Erdos1052.IsUnitaryPerfect n) (support : ∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (large : ∀ q∈S, 2626≤q) (two : 2∣n) (five : 5∣n)
    (r : ℕ) (prime : r.Prime) (res : r%3=2) (r2 : r≠2) (r5 : r≠5)
    (root : r∣2^padicValNat 2 n+1) : r∈S := by
  let family := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7.setup7 perfect support two
  obtain ⟨k,k',T,primeT,core,_,_,eq,Tmem⟩ := family
  have uniqueness := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.facts primeT core eq
  have out {x : ℕ} (hx : x<2626) (mem : x∈S) : False := (not_le_of_gt hx) (large x mem)
  have t5 : 5∈T := (Tmem 5).mpr ⟨by decide,by decide,five,out (by decide)⟩
  by_contra notin
  have tr := uniqueness.2.1 r prime r2 notin root
  have div : 3∣r+1 := by clear * - res; omega
  exact r5 (uniqueness.2.2.1 3 Nat.prime_three (by decide) (out (by decide)) r tr 5 t5 div (by decide))

theorem seed_family_profile {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (support : ∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (large : ∀ q∈S, 2626≤q) (five : 5∣n) (phase : padicValNat 2 n%1024=512)
    (fixed : 2424833^4∣n) :
    (padicValNat 2 n).factorization 2424833+3≤S.card ∧
    (2^padicValNat 2 n+1).factorization 2424833=(padicValNat 2 n).factorization 2424833+1 := by
  have two : 2∣n := Nat.dvd_of_factorization_pos (by
    rw [Nat.factorization_def n Nat.prime_two]
    clear * - phase
    omega)
  have p2 : 2424833^2∣n := (pow_dvd_pow 2424833 (by decide : 2≤4)).trans fixed
  have pp := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.Erdos1052C22.prime_F9_1
  have member := (support 2424833).mpr ⟨pp,by decide,p2⟩
  exact reciprocal_seed_three phase member (binary_ternary_support hn support large two five)

/-- A factor at least twice its comparison, up to one unit, pays this
fixed power of 2424833. The integer comparison uses 4095/2048. -/
private theorem reciprocal_count_power {C q : ℕ} (large : 2048 ≤ C)
    (floor : 2*C ≤ q+1) : 2424833^9*C^191 ≤ q^191 := by
  have rat : 4095*C ≤ 2048*q := by omega
  have raised := Nat.pow_le_pow_left rat 191
  simp only [mul_pow] at raised
  have num : 2424833^9*(2048:ℕ)^191 ≤ 4095^191 := by decide
  have scaled := (Nat.mul_le_mul_right (C^191) num).trans raised
  apply Nat.le_of_mul_le_mul_left (c := 2048^191) _ (by positivity)
  simpa only [mul_assoc,mul_left_comm,mul_comm] using scaled

/-- Distinct odd reciprocal primes consume a fixed part of each residual
exponent. The total of their positive P-adic weights is itself at most e. -/
theorem reciprocal_count {e : ℕ} (R : Finset ℕ) (w : ℕ → ℕ)
    (term : ∀ q ∈ R, q.Prime ∧ q ≠ 2 ∧ q ∣ 2424833^e+1 ∧
      0 < w q ∧ 2424833^(w q) ∣ q+1) :
    let V := ∑ q ∈ R, w q
    V ≤ e ∧ 9*R.card ≤ 191*(e-V) := by
  intro V
  let Q := ∏ q ∈ R, q
  have po : Odd (2424833:ℕ) := ⟨1212416,rfl⟩
  have whole : 0 < 2424833^e+1 := Nat.succ_pos _
  have twod : 2 ∣ 2424833^e+1 := by
    obtain ⟨j,h⟩ := (po.pow : Odd (2424833^e))
    omega
  have no2 : 2 ∉ R := fun z => (term 2 z).2.1 rfl
  have sub : insert 2 R ⊆ (2424833^e+1).primeFactors := by
    intro q hq
    apply Nat.mem_primeFactors.mpr
    rcases Finset.mem_insert.mp hq with eq | mem
    · exact eq ▸ ⟨Nat.prime_two,twod,whole.ne'⟩
    · exact ⟨(term q mem).1,(term q mem).2.2.1,whole.ne'⟩
  have div := (Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) sub).trans
    (Nat.prod_primeFactors_dvd _)
  rw [Finset.prod_insert no2] at div
  change 2*Q ∣ 2424833^e+1 at div
  have cap0 := Nat.le_of_dvd whole div
  have cap : Q ≤ 2424833^e := by omega
  have bound (q : ℕ) (hq : q ∈ R) :
      2424833^9*(2424833^(w q))^191 ≤ q^191 := by
    obtain ⟨qp,q2,_,wpos,k,h⟩ := term q hq
    have large := Nat.le_self_pow wpos.ne' 2424833
    have k2 : 2 ≤ k := by
      have qo := qp.odd_of_ne_two q2
      have co : Odd (2424833^(w q)) := po.pow
      obtain ⟨i,hi⟩ := qo
      obtain ⟨j,hj⟩ := co
      by_contra! tiny
      by_cases zero : k=0
      · simp [zero] at h
      · have one : k=1 := by omega
        rw [one,mul_one] at h
        omega
    apply reciprocal_count_power (by omega)
    have hh := Nat.mul_le_mul_left (2424833^w q) k2
    omega
  have prod := Finset.prod_le_prod' bound
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.prod_pow,
    Finset.prod_pow_eq_pow_sum,Finset.prod_pow] at prod
  change (2424833^9)^R.card * (2424833^V)^191 ≤ Q^191 at prod
  have top := prod.trans (Nat.pow_le_pow_left cap 191)
  rw [← pow_mul,← pow_mul,← pow_add,← pow_mul] at top
  have exp := (Nat.pow_le_pow_iff_right (by decide : 1 < (2424833:ℕ))).mp top
  omega

/-- At most three reciprocal suppliers would force the least to contribute
at most 42 and each of the other two at most 85, short of the demand at 256. -/
theorem reciprocal_four {e v : ℕ} {R : Finset ℕ} {w : ℕ → ℕ}
    (vmax : v ≤ 42) (depth : 256 ∣ e) (emin : 256 ≤ e)
    (balance : e = 1 + v + ∑ q ∈ R, w q) (growth : e-1 ≤ 2^R.card*v)
    (single : ∀ q ∈ R, 3*w q < e)
    (cuts : ∀ I ⊆ R, ∀ r ∈ I, (∀ q ∈ I, w r ≤ w q) → (∑ q ∈ I, w q) + w r < e) :
    4 ≤ R.card := by
  classical
  by_contra! few
  have p8 : 2^R.card ≤ 8 := by
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show R.card ≤ 3 by omega)
  have gross := Nat.mul_le_mul p8 vmax
  have exactE : e=256 := by omega
  by_cases empty : R=∅
  · simp [empty] at balance
    omega
  obtain ⟨r,hr,least⟩ := R.exists_min_image w (Finset.nonempty_iff_ne_empty.mpr empty)
  have whole := cuts R (fun _ h => h) r hr least
  have leastCap : w r ≤ v := by omega
  have restCap : (∑ q ∈ R.erase r, w q) ≤ (R.erase r).card*85 := by
    calc (∑ q ∈ R.erase r, w q) ≤ ∑ _q ∈ R.erase r, 85 := by
           apply Finset.sum_le_sum
           intro q hq
           have point := single q (Finset.mem_of_mem_erase hq)
           omega
         _ = _ := by simp
  have card := Finset.card_erase_add_one hr
  have rest := Finset.sum_erase_add R w hr
  omega

/-- The odd support is partitioned into reciprocal simple donors and
all other positive contributions. Every nonempty reciprocal subset pays
a strict cofactor penalty even after removing its smallest donation. -/
theorem reciprocal_profile {n P e b : ℕ} (pp : P.Prime) (large : 5≤P)
    (balance : e=b+∑ q∈n.primeFactors.erase 2,(1+q^n.factorization q).factorization P)
    (limits : ∀ q∈n.primeFactors.erase 2, n.factorization q=1 → P∣q+1 → q∣P^e+1 →
      Odd ((q+1).factorization P) → 1024*P^((q+1).factorization P)≤q) :
    let O := n.primeFactors.erase 2
    let w := fun q : ℕ => (1+q^n.factorization q).factorization P
    let R := O.filter (fun q => n.factorization q=1 ∧ P∣q+1 ∧ q∣P^e+1)
    let U := O.filter (fun q => q∉R ∧ 0<w q)
    let V := ∑ q∈R,w q
    let B := ∑ q∈U,w q
    let L := (R.filter (fun q => Odd (w q))).card
    e=b+V+B ∧ e-1≤2^R.card*(e-V-1) ∧ 1024^L≤P^(e-V) ∧
      (∀ I ⊆ R, ∀ r∈I, (∀ q∈I, w r≤w q) → (∑ q∈I,w q)+w r<e) ∧
      (U.Nonempty → ∃ q∈U, q≠P ∧ (n.factorization q≠1 ∨ ¬q∣P^e+1) ∧ B≤U.card*w q) := by
  classical
  intro O w R U V B L
  have po := pp.odd_of_ne_two (by omega)
  have inside : R⊆O := filter_subset _ _
  have part := remaining_sources O R w inside
  change (∑ q∈O,w q)=V+B at part
  change e=b+∑ q∈O,w q at balance
  have exactSum : e=b+V+B := by omega
  have rt {q : ℕ} (qr : q∈R) :
      q.Prime ∧ Odd q ∧ 0<w q ∧ P^(w q)∣q+1 ∧ P^(w q)≤q ∧
        (Odd (w q) → 1024*P^(w q)≤q) ∧ q∣P^e+1 := by
    obtain ⟨qo,simple,hit,out⟩ := mem_filter.mp qr
    obtain ⟨q2,qn⟩ := mem_erase.mp qo
    have qp := Nat.prime_of_mem_primeFactors qn
    have oq := qp.odd_of_ne_two q2
    have same : w q=(q+1).factorization P := by simp only [w,simple,pow_one,Nat.add_comm 1]
    have yes := (pp.dvd_iff_one_le_factorization (Nat.succ_ne_zero _)).mp hit
    have div : P^(w q) ∣ q+1 := same.symm ▸ Nat.ordProj_dvd (q+1) P
    have both : 2*P^(w q) ∣ q+1 :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr (po.pow (n:=w q)).not_two_dvd_nat).mul_dvd_of_dvd_of_dvd
        (even_iff_two_dvd.mp oq.add_one) div
    have size := Nat.le_of_dvd (Nat.succ_pos q) both
    have npos := pow_pos pp.pos (w q)
    exact ⟨qp,oq,same.symm ▸ yes,div,by omega,same.symm ▸ limits q (inside qr) simple hit out,out⟩
  have allD {I : Finset ℕ} (sub : I⊆R) : (∏ q∈I,q) ∣ P^e+1 :=
    Finset.prod_primes_dvd _ (fun q hq => (rt (sub hq)).1.prime) (fun q hq => (rt (sub hq)).2.2.2.2.2.2)
  have cuts (I : Finset ℕ) (sub : I⊆R) (r : ℕ) (hr : r∈I) (least : ∀ q∈I,w r≤w q) :
      (∑ q∈I,w q)+w r<e :=
    reciprocal_cut w large po (rt (sub hr)).2.2.1 ⟨r,hr⟩
      (fun q hq => ⟨(rt (sub hq)).2.1,least q hq,(rt (sub hq)).2.2.2.1⟩) (allD sub)
  refine ⟨exactSum,reciprocal_growth R w cuts,?_,cuts,?_⟩
  · exact odd_reciprocal_mass R w po pp.pos (fun q qr =>
      ⟨(rt qr).2.1,(rt qr).2.2.2.2.1,(rt qr).2.2.2.2.2.1⟩) (by omega) (allD (fun _ h => h))
  · intro nonempty
    obtain ⟨q,qu,maximal⟩ := U.exists_max_image w nonempty
    obtain ⟨qo,notR,positive⟩ := mem_filter.mp qu
    obtain ⟨q2,qn⟩ := mem_erase.mp qo
    have hit : P∣1+q^n.factorization q := (pp.dvd_iff_one_le_factorization (by positivity)).mpr positive
    have different : q≠P := by
      rintro rfl
      have pos := pp.factorization_pos_of_dvd (Nat.mem_primeFactors.mp qn).2.2
        (Nat.dvd_of_mem_primeFactors qn)
      exact pp.not_dvd_one ((Nat.dvd_add_left (dvd_pow_self q pos.ne')).mp hit)
    have kind : n.factorization q≠1 ∨ ¬q∣P^e+1 := by
      by_contra! bad
      apply notR
      refine mem_filter.mpr ⟨mem_erase.mpr ⟨q2,qn⟩,bad.1,?_,bad.2⟩
      simpa only [bad.1,pow_one,Nat.add_comm 1] using hit
    refine ⟨q,qu,different,kind,?_⟩
    calc B ≤ ∑ _r∈U,w q := sum_le_sum (fun r h => maximal r h)
         _ = U.card*w q := by simp

/-- Every odd supplier is simple and reciprocal. Four to 891 such primes and a second binary P-factor are necessary. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬Squarefree (n/2^padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) →
    let a := padicValNat 2 n
    let P : ℕ := 2424833
    let e := n.factorization P
    let v := a.factorization P
    let Y := fun N : Finset ℕ => ∏ z∈N,(((z:ℚ)+1)/((z:ℚ)-2-(N.card:ℚ)))
    Y S≤2101/2097 → 3∣n → 5∣n → 7∣n → 19∣n →
    (∀ N : Finset ℕ, S⊆N → (∀ z∈N, z.Prime ∧ 128≤z ∧ N.card+3≤z) →
      Y N≤2101/2097 → (∃ z∈N, z∣2^a+1 ∧ z%3=2) ∧ ∀ z∈N, z%3=2 → Even (n.factorization z)) →
    31∣n → (∀ q : ℕ, q.Prime → q∣n → q<2100 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607) →
    223∣n → 607∣n → 5001/5000 < ∏ z∈S,(1+5/(z:ℚ)) → 2≤S.card → S.card≤44 →
    (∀ z∈S, 2626≤z) → (∃ z∈S, z≤1100219) → a%1024=512 → P^4∣n → 256∣e →
    let O := n.primeFactors.erase 2
    let w := fun q : ℕ => (1+q^n.factorization q).factorization P
    let R := O.filter (fun q => n.factorization q=1 ∧ P∣q+1 ∧ q∣P^e+1)
    let U := O.filter (fun q => q∉R ∧ 0<w q)
    let V := ∑ q∈R,w q
    let L := (R.filter (fun q => Odd (w q))).card
    v+3≤S.card → (2^a+1).factorization P=v+1 →
    (∀ q∈R, 3*w q<e ∧ 1024∣q-1 ∧ ((q+1)/P^(w q))%1024=2 ∧
      (orderOf (P:ZMod q)).factorization 2=e.factorization 2+1 ∧ orderOf (P:ZMod q)∣(q-1)/2 ∧
      (Odd (w q) → 1024*P^(w q)≤q)) →
    (∀ I ⊆ R, ∀ r∈I, (∀ q∈I, w r≤w q) → (∑ q∈I,w q)+w r<e) →
    U=∅ → e=1+v+V → 214≤V → 512*P∣a → 4≤R.card → R.card≤891 →
    e-1≤2^R.card*v → e≤2^891*41+1 → 1024^L≤P^(1+v) → a≤A

/-- An odd component supplies P outside the reciprocal simple set. It carries at least its average share of the deficit. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬Squarefree (n/2^padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) →
    let a := padicValNat 2 n
    let P : ℕ := 2424833
    let e := n.factorization P
    let v := a.factorization P
    let Y := fun N : Finset ℕ => ∏ z∈N,(((z:ℚ)+1)/((z:ℚ)-2-(N.card:ℚ)))
    Y S≤2101/2097 → 3∣n → 5∣n → 7∣n → 19∣n →
    (∀ N : Finset ℕ, S⊆N → (∀ z∈N, z.Prime ∧ 128≤z ∧ N.card+3≤z) →
      Y N≤2101/2097 → (∃ z∈N, z∣2^a+1 ∧ z%3=2) ∧ ∀ z∈N, z%3=2 → Even (n.factorization z)) →
    31∣n → (∀ q : ℕ, q.Prime → q∣n → q<2100 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=607) →
    223∣n → 607∣n → 5001/5000 < ∏ z∈S,(1+5/(z:ℚ)) → 2≤S.card → S.card≤44 →
    (∀ z∈S, 2626≤z) → (∃ z∈S, z≤1100219) → a%1024=512 → P^4∣n → 256∣e →
    let O := n.primeFactors.erase 2
    let w := fun q : ℕ => (1+q^n.factorization q).factorization P
    let R := O.filter (fun q => n.factorization q=1 ∧ P∣q+1 ∧ q∣P^e+1)
    let U := O.filter (fun q => q∉R ∧ 0<w q)
    let V := ∑ q∈R,w q
    let L := (R.filter (fun q => Odd (w q))).card
    v+3≤S.card → (2^a+1).factorization P=v+1 →
    (∀ q∈R, 3*w q<e ∧ 1024∣q-1 ∧ ((q+1)/P^(w q))%1024=2 ∧
      (orderOf (P:ZMod q)).factorization 2=e.factorization 2+1 ∧ orderOf (P:ZMod q)∣(q-1)/2 ∧
      (Odd (w q) → 1024*P^(w q)≤q)) →
    (∀ I ⊆ R, ∀ r∈I, (∀ q∈I, w r≤w q) → (∑ q∈I,w q)+w r<e) →
    let B := ∑ q∈U,w q
    U.Nonempty → e=1+v+V+B → 214≤V+B → 9*R.card≤191*(1+v+B) →
    e-1≤2^R.card*(v+B) → 1024^L≤P^(1+v+B) →
    (∃ q∈U, q≠P ∧ (n.factorization q≠1 ∨ ¬q∣P^e+1) ∧ B≤U.card*w q) → a≤A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H4 := by
  classical
  rintro ⟨A,closed⟩ ⟨B,openCase⟩
  refine ⟨max A B,?_⟩
  intro n hn ns S exactS _min weight _four three five seven nineteen allN _sixteen _phase64
    thirtyone whitelist two23 six07 _fortyeight thick low high floor small phase fixed _layer depth
  let P : ℕ := 2424833
  let e := n.factorization P
  let a := padicValNat 2 n
  let v := a.factorization P
  let O := n.primeFactors.erase 2
  let w := fun q : ℕ => (1+q^n.factorization q).factorization P
  let R := O.filter (fun q => n.factorization q=1 ∧ P∣q+1 ∧ q∣P^e+1)
  let U := O.filter (fun q => q∉R ∧ 0<w q)
  let V := ∑ q∈R,w q
  let D := ∑ q∈U,w q
  let L := (R.filter (fun q => Odd (w q))).card
  obtain ⟨count,seed⟩ := seed_family_profile hn exactS floor five phase fixed
  change v+3≤S.card at count
  change (2^a+1).factorization P=v+1 at seed
  have pp : P.Prime := prime_F9_1
  have twopos : 0<n.factorization 2 := by
    rw [Nat.factorization_def n Nat.prime_two]
    exact lt_of_lt_of_le (by decide : 0<48) _fortyeight
  have two : 2∈n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,Nat.dvd_of_factorization_pos twopos.ne',hn.2.ne'⟩
  have full := seed_and_odd_ledger hn pp (by decide) two
  change e=(2^a+1).factorization P+∑ q∈O,w q at full
  rw [seed] at full
  have lowE : 4≤e := (pp.pow_dvd_iff_le_factorization hn.2.ne').mp fixed
  have ep : 0<e := lt_of_lt_of_le (by decide : 0<4) lowE
  have e256 : 256≤e := Nat.le_of_dvd ep depth
  have facts (q : ℕ) (qo : q∈O) (inbound : P∣q+1) (outbound : q∣P^e+1) :
      let x := (q+1).factorization P
      3*x<e ∧ 1024∣q-1 ∧ ((q+1)/P^x)%1024=2 ∧
      (orderOf (P:ZMod q)).factorization 2=e.factorization 2+1 ∧ orderOf (P:ZMod q)∣(q-1)/2 ∧
      (Odd x → 1024*P^x≤q) := by
    obtain ⟨q2,qn⟩ := mem_erase.mp qo
    have qp := Nat.prime_of_mem_primeFactors qn
    have distinct : P≠q := by
      rintro rfl
      exact pp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_refl P)).mpr inbound)
    have residue := reciprocal_floor pp qp q2 distinct ep depth outbound inbound
    have xPos := (pp.dvd_iff_one_le_factorization (Nat.succ_ne_zero _)).mp inbound
    exact ⟨reciprocal_carry (P:=P) (by decide) xPos outbound (Nat.ordProj_dvd _ _),
      residue.2.2.1,residue.2.2.2.1,residue.1,residue.2.1,residue.2.2.2.2.2⟩
  have localFacts (q : ℕ) (qr : q∈R) :
      3*w q<e ∧ 1024∣q-1 ∧ ((q+1)/P^(w q))%1024=2 ∧
      (orderOf (P:ZMod q)).factorization 2=e.factorization 2+1 ∧ orderOf (P:ZMod q)∣(q-1)/2 ∧
      (Odd (w q) → 1024*P^(w q)≤q) := by
    obtain ⟨qo,simple,hit,out⟩ := mem_filter.mp qr
    simpa only [w,simple,pow_one,Nat.add_comm 1] using facts q qo hit out
  have number := (reciprocal_count (e:=e) R w (by
    intro q qr
    obtain ⟨qo,simple,hit,out⟩ := mem_filter.mp qr
    obtain ⟨q2,qn⟩ := mem_erase.mp qo
    have val : w q=(q+1).factorization P := by simp only [w,simple,pow_one,Nat.add_comm 1]
    rw [val]
    exact ⟨Nat.prime_of_mem_primeFactors qn,q2,out,(pp.dvd_iff_one_le_factorization (Nat.succ_ne_zero _)).mp hit,
      Nat.ordProj_dvd _ _⟩)).2
  change 9*R.card≤191*(e-V) at number
  obtain ⟨equation,growth,mass,cuts,external⟩ := reciprocal_profile pp (by decide) full
    (fun q qo _simple hit out => (facts q qo hit out).2.2.2.2.2)
  change e=v+1+V+D at equation
  change e-1≤2^R.card*(e-V-1) at growth
  change 1024^L≤P^(e-V) at mass
  have limited : v≤41 := by clear * - count high; omega
  have oddFloor : 214≤V+D := by clear * - equation e256 limited; omega
  by_cases empty : U=∅
  · have Dz : D=0 := by simp only [D,empty,sum_empty]
    have E : e=1+v+V := by clear * - equation Dz; omega
    have residual : e-V-1=v := by clear * - E; omega
    have unspent : e-V=1+v := by clear * - E; omega
    rw [residual] at growth
    rw [unspent] at mass
    rw [unspent] at number
    have vp : 0<v := by
      by_contra! bad
      rw [Nat.le_zero.mp bad,mul_zero] at growth
      clear * - growth e256
      omega
    have pd : P∣a := Nat.dvd_of_factorization_pos vp.ne'
    have divides : 512*P∣a := (by decide : Nat.Coprime 512 P).mul_dvd_of_dvd_of_dvd
      (show 512∣a by clear * - phase; dsimp only [a]; omega) pd
    have many := reciprocal_four (w:=w) (limited.trans (by decide : 41≤42)) depth e256 E growth (fun q qr => (localFacts q qr).1) cuts
    have cardCap : R.card≤891 := by clear * - number limited; omega
    have fixedCap := bounded_exponent ep growth cardCap limited
    have x := closed n hn ns S exactS weight three five seven nineteen allN thirtyone whitelist two23 six07
      thick low high floor small phase fixed depth count seed localFacts cuts empty E (by clear * - oddFloor Dz; omega : 214≤V)
      divides many cardCap growth fixedCap mass
    exact x.trans (le_max_left _ _)
  · have nonempty := nonempty_iff_ne_empty.mpr empty
    have residual : e-V-1=v+D := by clear * - equation; omega
    have unspent : e-V=1+v+D := by clear * - equation; omega
    rw [residual] at growth
    rw [unspent] at mass
    rw [unspent] at number
    have x := openCase n hn ns S exactS weight three five seven nineteen allN thirtyone whitelist two23 six07
      thick low high floor small phase fixed depth count seed localFacts cuts nonempty (by clear * - equation; omega : e=1+v+V+D)
      oddFloor number growth mass (external nonempty)
    exact x.trans (le_max_right _ _)

/-- The two remaining bounds are restrictions of the original; the phase
and exponent conditions imply all the dyadic conditions that were suppressed. -/
theorem converse (h : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H4) : H1 ∧ H2 := by
  obtain ⟨A,bound⟩ := h
  refine ⟨⟨A,?_⟩,⟨A,?_⟩⟩
  all_goals
    intro n hn ns S exactS
    dsimp only
    intro weight three five seven nineteen allN thirtyone whitelist two23 six07 thick low high floor small phase fixed depth
    have minS (z : ℕ) (zS : z∈S) : 128≤z ∧ S.card+3≤z := by
      have hz := floor z zS
      clear * - hz high
      omega
    intros
    exact bound n hn ns S exactS minS weight (by clear * - phase; omega) three five seven nineteen allN
      (by clear * - phase; omega) (by clear * - phase; omega) thirtyone whitelist two23 six07
      (by clear * - phase; omega) thick low high floor small phase fixed (by clear * - depth; omega) depth

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
