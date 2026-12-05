import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1
import Mathlib

/-!
# The odd component at the least repeated prime

The quadratic component is one prime. A simple companion has a unique supplier
and forces a ternary component. A repeated companion requires a third repeated
odd prime, even below the analytic cutoff. In the higher binary phases the
whole component divides n; every one of its prime divisors has exact order and
an explicit incoming valuation. With precisely two repeated odd primes the binary carrier must be the other
mark. All three exponent bounds remain open.

Credit to @Pixelstorm44 for the parent; earlier notes #222774 and #246879
exhibit admissible parameters and #270444 treats the first small interval.
Notes #288813 and #291576 give the companion and finite-sieve calculations.
The proof uses the merged unitary product identity and the parent's order argument.
-/
-- uses note #288813
-- uses note #291576
-- uses note #294750
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)

theorem total {n c : ℕ} (good : Erdos1052.IsUnitaryPerfect n) (pc : c.Prime) (odd : c≠2) :
    ∑p∈n.primeFactors,(p^(n.factorization p)+1).factorization c=n.factorization c := by
  have h:=congrArg (fun z : ℕ => z.factorization c) (prod_eq_two_mul good)
  have hv : (2:ℕ).factorization c=0 := Nat.factorization_eq_zero_of_not_dvd
    (fun dv => odd ((Nat.prime_dvd_prime_iff_eq pc Nat.prime_two).mp dv))
  simpa only [Nat.factorization_prod_apply (g:=fun p : ℕ => p^(n.factorization p)+1)
    (fun _ _ => by positivity),Nat.factorization_mul (by decide : (2:ℕ)≠0) good.2.ne',
    Finsupp.add_apply,hv,zero_add,Nat.add_comm 1] using h

theorem block_dvd {n q c : ℕ} (good : Erdos1052.IsUnitaryPerfect n) (mq : q∈n.primeFactors)
    (pc : c.Prime) (odd : c≠2) (dv : c∣q^(n.factorization q)+1) : c∣n := by
  have h := (dvd_trans (show c∣1+q^(n.factorization q) by rwa [Nat.add_comm])
    (Finset.dvd_prod_of_mem (fun p : ℕ => 1+p^(n.factorization p)) mq))
  rw [prod_eq_two_mul good] at h
  exact (pc.dvd_mul.mp h).resolve_left (fun h => odd ((Nat.prime_dvd_prime_iff_eq pc Nat.prime_two).mp h))

theorem unique_supply {n c s q : ℕ} (good : Erdos1052.IsUnitaryPerfect n) (pc : c.Prime)
    (odd : c≠2) (one : n.factorization c=1) (ms : s∈n.primeFactors) (mq : q∈n.primeFactors)
    (ne : q≠s) (source : c∣s^(n.factorization s)+1) : ¬c∣q^(n.factorization q)+1 := by
  intro h
  let F:=fun p : ℕ => (p^(n.factorization p)+1).factorization c
  have sum : (∑p∈n.primeFactors,F p)=1 := (total good pc odd).trans one
  have decomp:=sum_erase_add n.primeFactors F ms
  have m := mem_erase.mpr ⟨ne,mq⟩
  have le : F q≤∑p∈n.primeFactors.erase s,F p := single_le_sum (fun _ _ => Nat.zero_le _) m
  have hs : 0<F s := pc.factorization_pos_of_dvd (by positivity) source
  have hq : 0<F q := pc.factorization_pos_of_dvd (by positivity) h
  omega

private theorem odd_lte {c x t : ℕ} (pc : c.Prime) (co : Odd c) (div : c∣x+1) (nd : ¬c∣x) (odd : Odd t) :
    (x^t+1).factorization c = (x+1).factorization c + t.factorization c := by
  have lte := Nat.emultiplicity_pow_add_pow pc co div nd odd
  simp only [one_pow] at lte
  have nz : t≠0 := by intro h; simp [h] at odd
  have val (y : ℕ) (ne : y≠0) : (y.factorization c : ℕ∞)=emultiplicity c y := by
    rw [Nat.factorization_def _ pc,padicValNat_eq_emultiplicity_of_ne_one pc.ne_one ne]
  rw [←val _ (by positivity),←val _ (by positivity),←val _ nz,←Nat.cast_add] at lte
  exact ENat.natCast_inj.mp lte

private theorem no_high {p z b v h : ℕ} (pp : p.Prime) (p2 : p≠2) (shape : p-1=2^v*h)
    (ho : Odd h) (vb : v≤b) (dv : p∣z^(2^b)+1) : False := by
  let : Fact p.Prime := ⟨pp⟩
  let x : ZMod p := z
  have a: x^(2^b) = -1 := by
    have eq := (ZMod.natCast_eq_zero_iff (z^(2^b)+1) p).mpr dv
    push_cast at eq; exact eq_neg_of_add_eq_zero_left eq
  have nz : x≠0 := by
    intro e; rw [e,zero_pow (by positivity : 2^b≠0)] at a
    exact (neg_ne_zero.mpr (one_ne_zero : (1:ZMod p)≠0)) a.symm
  obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le vb
  have E : 2^b*h=(p-1)*2^k := by rw [hk,pow_add,shape]; ring
  have eq := congrArg (fun w : ZMod p => w^h) a
  change (x^(2^b))^h=(-1)^h at eq
  rw [←pow_mul,E,pow_mul,ZMod.pow_card_sub_one_eq_one nz,one_pow,ho.neg_one_pow] at eq
  have two : (2:ZMod p)=0 := by linear_combination eq
  have d : p∣2 := (ZMod.natCast_eq_zero_iff 2 p).mp two
  exact p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp d)

private theorem roots {p : ℕ} [Fact p.Prime] {x a r s : ZMod p} (hx : x^2=a)
    (hr : r^2=a) (hs : -r=s) : x=r ∨ x=s := by
  have eq : (x-r)*(x+r)=0 := by linear_combination hx-hr
  rcases mul_eq_zero.mp eq with h|h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr ((eq_neg_of_add_eq_zero_left h).trans hs)

private theorem square_neg {p z : ℕ} (hit : p∣z^2+1) : (z:ZMod p)^2= -1 := by
  have eq := (ZMod.natCast_eq_zero_iff (z^2+1) p).mpr hit
  push_cast at eq; exact eq_neg_of_add_eq_zero_left eq

private theorem rows16 {z : ℕ} (hit : 16381∣z^2+1) :
    z%16381∈([181,16200] : List ℕ) := by
  let : Fact (Nat.Prime 16381) := ⟨by norm_num⟩
  have b:=roots (p:=16381) (r:=181) (s:=16200) (square_neg hit) (by decide) (by decide)
  rcases b with h|h <;> have hv:=congrArg ZMod.val h <;>
    change z%16381=_ at hv <;> rw [hv] <;> decide

private theorem rows37 {z : ℕ} (hit : 37657∣z^2+1) :
    z%37657∈([14545,23112] : List ℕ) := by
  let : Fact (Nat.Prime 37657) := ⟨by norm_num⟩
  have b:=roots (p:=37657) (r:=14545) (s:=23112) (square_neg hit) (by decide) (by decide)
  rcases b with h|h <;> have hv:=congrArg ZMod.val h <;>
    change z%37657=_ at hv <;> rw [hv] <;> decide

private theorem rows37quartic {z : ℕ} (hit : 37657∣z^4+1) :
    z%37657∈([14197,23460,15623,22034] : List ℕ) := by
  let : Fact (Nat.Prime 37657) := ⟨by norm_num⟩
  have hv : ((z:ZMod 37657)^2)^2 = -1 := by
    have e := (ZMod.natCast_eq_zero_iff (z^4+1) 37657).mpr hit
    push_cast at e; rw [←pow_mul]; exact eq_neg_of_add_eq_zero_left e
  have b:=roots (r:=14545) (s:=23112) hv (by decide) (by decide)
  rcases b with h|h
  · rcases roots (r:=14197) (s:=23460) h (by decide) (by decide) with t|t <;>
      have v:=congrArg ZMod.val t <;> change z%37657=_ at v <;> rw [v] <;> decide
  · rcases roots (r:=15623) (s:=22034) h (by decide) (by decide) with t|t <;>
      have v:=congrArg ZMod.val t <;> change z%37657=_ at v <;> rw [v] <;> decide

private theorem eliminate {z q b : ℕ} {L : List ℕ} (zp : z.Prime) (zmax : z<250100)
    (qz : q<z) (low : 16381≤q) (mem : z%q∈L)
    (small : ∀p : ℕ,p.Prime → p≠2 → p<1899 → ¬p∣z^(2^b)+1)
    (table : ∀r∈L, ∀j : Fin 16, let x:=r+q*j.val
      q<x → x<250100 → (∃g∈([2, 3, 5, 7, 11, 13, 31, 59, 67, 151] : List ℕ),1<g ∧ g<x ∧ g∣x) ∨
        ∃p∈([5,41,89,97] : List ℕ),p∣x^(2^b)+1) : False := by
  have n : z/q < 16 := (Nat.div_lt_iff_lt_mul (by omega : 0<q)).mpr (by omega)
  have t := table (z%q) mem ⟨z/q,n⟩
  dsimp only at t
  rw [Nat.mod_add_div] at t
  obtain ⟨g,_,g1,gz,dv⟩ | ⟨p,hp,d⟩:=t qz zmax
  · rcases (Nat.dvd_prime zp).mp dv with h|h <;> omega
  have ok : ∀p∈([5,41,89,97] : List ℕ), p.Prime ∧ p≠2 ∧ p<1899 := by decide
  obtain ⟨pr,two,lt⟩:=ok p hp
  exact small p pr two lt d

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
theorem no_small {z b : ℕ} (zp : z.Prime) (zmax : z<250100) (bl : 1≤b)
    (small : ∀p : ℕ,p.Prime → p≠2 → p<1899 → ¬p∣z^(2^b)+1)
    (exc : ∀p : ℕ,p.Prime → p≠2 → p<z → p∣z^(2^b)+1 → p=16381 ∨ p=37657)
    {p : ℕ} (pp : p.Prime) (p2 : p≠2) (lt : p<z) (dv : p∣z^(2^b)+1) : False := by
  rcases exc p pp p2 lt dv with rfl|rfl
  · by_cases h : 2≤b
    · exact no_high pp p2 (v:=2) (h:=4095) (by decide) (by decide) h dv
    have eb : b=1 := by omega
    subst b
    exact eliminate zp zmax lt (by decide) (rows16 dv) small (by decide +kernel)
  · by_cases h : 3≤b
    · exact no_high pp p2 (v:=3) (h:=4707) (by decide) (by decide) h dv
    have eb : b=1 ∨ b=2 := by omega
    rcases eb with rfl|rfl
    · exact eliminate zp zmax lt (by decide) (rows37 dv) small (by decide +kernel)
    · exact eliminate zp zmax lt (by decide) (rows37quartic dv) small (by decide +kernel)

private theorem product_lower {z : ℕ} (L : List ℕ) (h : ∀p∈L,z≤p) :
    z^L.length ≤ L.prod := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.length_cons,List.prod_cons,pow_succ]
    rw [mul_comm p]
    exact Nat.mul_le_mul (ih (fun q hq => h q (List.mem_cons_of_mem _ hq))) (h p List.mem_cons_self)

theorem packet {z b : ℕ} (zp : z.Prime) (lo : 2622≤z) (hi : z<250100) (bl : 1≤b)
    (small : ∀p : ℕ,p.Prime → p≠2 → p<1899 → ¬p∣z^(2^b)+1)
    (exc : ∀p : ℕ,p.Prime → p≠2 → p<z → p∣z^(2^b)+1 → p=16381 ∨ p=37657) :
    let M := (z^(2^b)+1)/2
    1<M ∧ Odd M ∧ 2*M=z^(2^b)+1 ∧
    (∀p∈M.primeFactors,z<p) ∧ M.primeFactorsList.length<2^b ∧ (b=1 → M.Prime) := by
  intro M
  have ep : 0<2^b := by positivity
  have zo := zp.odd_of_ne_two (by omega)
  have half : 2*M=z^(2^b)+1 := by
    have even := (zo.pow (n:=2^b)).add_one.two_dvd
    dsimp [M]; omega
  have z2 : 2≤z := by omega
  have e2 : 2^1≤2^b := Nat.pow_le_pow_right (by decide) bl
  have big : 2<z^(2^b) := lt_of_lt_of_le (by omega : 2<z)
    (by simpa using Nat.pow_le_pow_right (by omega : 0<z) (show 1≤2^b by omega))
  have mlo : 1<M := by omega
  have mlt : M<z^(2^b) := by omega
  have mod4 : z^(2^b)%4=1 := by
    obtain ⟨v,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : b≠0)
    have zs : z^2%4=1 := by
      have tab : ∀x : Fin 4,x.val%2=1 → (x.val^2)%4=1 := by decide
      rw [Nat.pow_mod]; exact tab ⟨z%4,Nat.mod_lt _ (by decide)⟩ (by have := Nat.odd_iff.mp zo; dsimp; omega)
    rw [pow_succ,Nat.mul_comm (2^v),pow_mul,Nat.pow_mod,zs,one_pow]; decide
  have mo : Odd M := Nat.odd_iff.mpr (by omega)
  have factors {p : ℕ} (pp : p.Prime) (dv : p∣M) : z<p := by
    have hit := dv.trans (half ▸ dvd_mul_left M 2 : M∣z^(2^b)+1)
    have p2 : p≠2 := fun h => (Nat.not_even_iff_odd.mpr mo) (even_iff_two_dvd.mpr (h ▸ dv))
    have diff : p≠z := by
      rintro rfl
      exact pp.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self p ep.ne')).mp hit)
    by_contra! h
    exact no_small zp hi bl small exc pp p2 (by omega) hit
  have flex : ∀p∈M.primeFactors,z<p := fun p h => factors (Nat.prime_of_mem_primeFactors h) (Nat.dvd_of_mem_primeFactors h)
  have count := product_lower (z:=z) M.primeFactorsList (fun p hp =>
    (factors (Nat.prime_of_mem_primeFactorsList hp) ((Nat.mem_primeFactorsList_iff_dvd (by omega : M≠0) (Nat.prime_of_mem_primeFactorsList hp)).mp hp)).le)
  rw [Nat.prod_primeFactorsList (by omega)] at count
  have len : M.primeFactorsList.length<2^b := by
    by_contra! no
    have := Nat.pow_le_pow_right zp.pos no; omega
  refine ⟨mlo,mo,half,flex,len,?_⟩
  intro e
  by_contra nh
  have sq:=Nat.minFac_sq_le_self (by omega : 0<M) nh
  have pgt:=factors (Nat.minFac_prime (by omega : M≠1)) (Nat.minFac_dvd M)
  rw [e,pow_one] at mlt
  have le:=Nat.pow_le_pow_left pgt.le 2
  omega

theorem ternary {z P : ℕ} (zp : z.Prime) (lo : 2622≤z) (pair : 2*P=z^2+1) :
    let m:=(z-1)/2
    let W:=m^2+m+1
    2*W=P+1 ∧ Odd W ∧ ∀q : ℕ,q.Prime → q∣W → q%3=1 := by
  intro m W
  have oz:=Nat.odd_iff.mp (zp.odd_of_ne_two (by omega))
  have eq:z=2*m+1 := by dsimp [m];omega
  have pair2 : 2*W=P+1 := by dsimp [W];rw [eq] at pair;nlinarith
  have wodd : Odd W := by
    obtain ⟨t,ht⟩ | ⟨t,ht⟩:=Nat.even_or_odd m
    · exact Nat.odd_iff.mpr (by dsimp [W];rw [ht];ring_nf;omega)
    · exact Nat.odd_iff.mpr (by dsimp [W];rw [ht];ring_nf;omega)
  refine ⟨pair2,wodd,?_⟩
  intro q qp dv
  let : Fact q.Prime:=⟨qp⟩
  let x : ZMod q:=m
  have zero : x^2+x+1=0 := by
    have := (ZMod.natCast_eq_zero_iff W q).mpr dv
    dsimp [W] at this;push_cast at this;exact this
  have q3 : q≠3 := by
    rintro rfl
    have h4 : 4*W=z^2+3 := by omega
    have t : 3∣z^2+3 := h4 ▸ dvd_mul_of_dvd_right dv 4
    have z3:=Nat.prime_three.dvd_of_dvd_pow ((Nat.dvd_add_left (dvd_refl 3)).mp t)
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three zp).mp z3;omega
  have notone : x≠1 := by
    intro h
    rw [h] at zero
    have z3 : (3:ZMod q)=0 := by linear_combination zero
    exact q3 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff 3 q).mp z3))
  have h3 : x^3=1 := by linear_combination (x-1)*zero
  have nz : x≠0 := by intro e;rw [e,zero_pow (by decide : 3≠0)] at h3;exact zero_ne_one h3
  have ord : orderOf x=3 := orderOf_eq_prime h3 notone
  have d:=orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  rw [ord] at d
  have pos:=qp.pos;omega

theorem supplied {z n P u : ℕ} (good : Erdos1052.IsUnitaryPerfect n) (zp : z.Prime) (lo : 2622≤z)
    (pp : P.Prime) (pair : 2*P=z^2+1) (mz : z∈n.primeFactors) (uo : Odd u)
    (expo : n.factorization z=2*u) (fo : Odd (n.factorization P)) :
    let m:=(z-1)/2
    let W:=m^2+m+1
    P∈n.primeFactors ∧ W∣n ∧ W∣P^(n.factorization P)+1 := by
  intro m W
  have d : P∣z^2+1 := pair ▸ dvd_mul_left P 2
  have pbig : 1783<P := by nlinarith [sq_nonneg (z-2622 : ℤ),Nat.mul_self_le_mul_self lo]
  have dv : z^2+1∣z^(n.factorization z)+1 := by
    rw [expo,pow_mul];simpa only [one_pow] using uo.nat_add_dvd_pow_add_pow (z^2) 1
  have mp:=Nat.mem_primeFactors.mpr ⟨pp,block_dvd good mz pp (by omega) (d.trans dv),good.2.ne'⟩
  have H:=ternary zp lo pair
  have w : W∣P+1 := H.1 ▸ dvd_mul_left W 2
  have pw : W∣P^(n.factorization P)+1 := w.trans (by simpa only [one_pow] using fo.nat_add_dvd_pow_add_pow P 1)
  have prod:=Finset.dvd_prod_of_mem (fun p : ℕ => 1+p^n.factorization p) mp
  rw [prod_eq_two_mul good,add_comm] at prod
  exact ⟨mp,H.2.1.coprime_two_right.dvd_of_dvd_mul_left (pw.trans prod),pw⟩

theorem small_children {z n P u : ℕ} (good : Erdos1052.IsUnitaryPerfect n) (zp : z.Prime) (lo : 2622≤z)
    (pp : P.Prime) (pair : 2*P=z^2+1) (mz : z∈n.primeFactors) (uo : Odd u)
    (expo : n.factorization z=2*u) (fo : Odd (n.factorization P))
    (small : ∀q : ℕ,q.Prime → q∣n → q<1899 →
      q=2 ∨ q=3 ∨ q=5 ∨ q=7 ∨ q=19 ∨ q=31 ∨ q=223 ∨ q=991 ∨ q=1783)
    (sim : ∀q∈n.primeFactors,q≠2 → q<z → n.factorization q=1)
    (d223 : 223∣n) (d991 : 991∣n) (d1783 : 1783∣n) :
    let m:=(z-1)/2
    let W:=m^2+m+1
    ∀q : ℕ,q.Prime → q<1899 → q∣W → (q=19 ∨ q=991 ∨ q=1783) ∧ ¬q^2∣W := by
  intro m W q qp lim hit
  obtain ⟨mp,wn,wp⟩:=supplied good zp lo pp pair mz uo expo fo
  have mod3:=(ternary zp lo pair).2.2 q qp hit
  have q2 : q≠2 := by omega
  have mq:=Nat.mem_primeFactors.mpr ⟨qp,hit.trans wn,good.2.ne'⟩
  have sq:=sim q mq q2 (by omega)
  have no2 : ¬q^2∣W := fun d => by
    have t:=(qp.pow_dvd_iff_le_factorization good.2.ne').mp (d.trans wn);omega
  have pbig : 1783<P := by nlinarith [Nat.mul_self_le_mul_self lo]
  have avoid {s : ℕ} (sp : s.Prime) (s2 : s≠2) (sl : s≤1783) (ds : s∣n) (step : q∣s+1) : False := by
    have ms:=Nat.mem_primeFactors.mpr ⟨sp,ds,good.2.ne'⟩
    have e:=sim s ms s2 (by omega)
    exact unique_supply good qp q2 sq ms mp (by omega) (by simpa [e] using step) (hit.trans wp)
  refine ⟨?_,no2⟩
  rcases small q qp (hit.trans wn) lim with h|h|h|h|h|h|h|h|h
  all_goals subst q
  all_goals first | omega | exact (avoid (by norm_num) (by decide) (by decide) d223 (by decide)).elim | exact (avoid (by norm_num) (by decide) (by decide) d991 (by decide)).elim | exact (avoid (by norm_num) (by decide) (by decide) d1783 (by decide)).elim

theorem rank {z P : ℕ} {S : Finset ℕ} (mz : z∈S) (mp : P∈S) (pair : 2*P=z^2+1)
    (high : 12503≤z) (mass : (2501/2500 : ℚ)<∏q∈S,(1+5/(q:ℚ))) : 3≤S.card := by
  have minP : 78162505≤P := by nlinarith [Nat.mul_self_le_mul_self high]
  have ne : z≠P := by intro h; rw [←h] at pair;nlinarith [sq_nonneg ((z:ℤ)-2)]
  have sub : ({z,P} : Finset ℕ)⊆S := by
    intro q h; simp only [Finset.mem_insert,Finset.mem_singleton] at h; rcases h with rfl|rfl <;> assumption
  by_contra! few
  have c : ({z,P} : Finset ℕ).card=2 := by simp [ne]
  have eq:=Finset.eq_of_subset_of_card_le sub (by omega)
  rw [←eq,Finset.prod_insert (by simpa using ne),Finset.prod_singleton] at mass
  have zq : (12503:ℚ)≤z := by exact_mod_cast high
  have pq : (78162505:ℚ)≤P := by exact_mod_cast minP
  have bound1 : 1+5/(z:ℚ)≤1+5/12503 := add_le_add_right (div_le_div_of_nonneg_left (by norm_num) (by norm_num) zq) _
  have bound2 : 1+5/(P:ℚ)≤1+5/78162505 := add_le_add_right (div_le_div_of_nonneg_left (by norm_num) (by norm_num) pq) _
  have bound:= mul_le_mul bound1 bound2 (by positivity) (by norm_num)
  exact (by norm_num : ¬(2501/2500:ℚ)<(1+5/12503)*(1+5/78162505)) (mass.trans_le bound)

theorem shell_order {q t b : ℕ} (qp : q.Prime) (qlo : 2<q) (dv : q∣t^(2^b)+1) :
    orderOf (t : ZMod q)=2^(b+1) ∧ 2^(b+1)∣q-1 := by
  let : Fact q.Prime := ⟨qp⟩
  have eq := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  push_cast at eq
  have neg : (t : ZMod q)^(2^b) = -1 := eq_neg_of_add_eq_zero_left eq
  have ord : orderOf (t : ZMod q)=2^(b+1) := orderOf_eq_prime_pow (p:=2) (n:=b)
    (by rw [neg]; exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.Erdos1052C17.neg_one_ne_one qlo)
    (by rw [pow_succ,pow_mul,neg]; norm_num)
  have nonzero : (t : ZMod q)≠0 := by
    intro h; rw [h,zero_pow (by positivity : (2:ℕ)^b≠0)] at neg
    exact one_ne_zero (neg_eq_zero.mp neg.symm)
  exact ⟨ord,ord ▸ ZMod.orderOf_dvd_card_sub_one nonzero⟩

theorem rank_three {z P a : ℕ} {S : Finset ℕ} (zp : z.Prime) (pp : P.Prime)
    (lo : 2622≤z) (mz : z∈S) (mp : P∈S) (pair : 2*P=z^2+1)
    (ad : 128∣a) (binary : ∃r∈S,r∣2^a+1 ∧ r%3=2)
    (mass : (2501/2500 : ℚ)<∏q∈S,(1+5/(q:ℚ))) : 3≤S.card := by
  by_contra! few
  have hi : z<12503 := by by_contra! h; have := rank mz mp pair h mass; omega
  have ne : z≠P := by intro h;rw [←h] at pair;nlinarith [sq_nonneg ((z:ℤ)-2)]
  have sub : ({z,P} : Finset ℕ)⊆S := by
    intro p h; simp only [Finset.mem_insert,Finset.mem_singleton] at h;rcases h with rfl|rfl <;> assumption
  have cnt : ({z,P} : Finset ℕ).card=2 := by simp [ne]
  have eqS := Finset.eq_of_subset_of_card_le sub (by omega)
  obtain ⟨r,mem,dv,phase⟩ := binary
  rw [←eqS,Finset.mem_insert,Finset.mem_singleton] at mem
  have P3 : P%3≠2 := by
    have nz : z%3≠0 := by
      intro h;have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three zp).mp (Nat.dvd_of_mod_eq_zero h);omega
    have sq : z^2%3=1 := by
      rw [Nat.pow_mod]; have bound:=Nat.mod_lt z (by decide : 0<3)
      interval_cases (z%3) <;> first | decide | contradiction
    omega
  have id : r=z := mem.resolve_right (fun e => P3 (e ▸ phase))
  subst r
  obtain ⟨k,hk⟩:=ad
  have hit : z∣(2^k)^(2^7)+1 := by simpa only [←pow_mul,show (2:ℕ)^7=128 by decide,Nat.mul_comm k 128,←hk] using dv
  have de := (shell_order zp (by omega) hit).2
  change 256∣z-1 at de
  have row : z=3329 := by
    obtain ⟨j,hj⟩:=de
    have val : z=256*j+1 := by omega
    have pred : ∀j : Fin 49, let t:=256*j.val+1
      2622≤t → t<12503 → t%3=2 → t=3329 ∨
      (∃d∈([5,7,17,37,43,67,101] : List ℕ), 1<d ∧ d<t ∧ d∣t) ∨ 5∣(t^2+1)/2 := by decide +kernel
    obtain special | ⟨d,_,d1,dt,div⟩ | bad := pred ⟨j,by omega⟩ (by dsimp;omega) (by dsimp;omega) (by simpa [←val] using phase)
    · exact val.trans special
    · rw [←val] at div dt; rcases (Nat.dvd_prime zp).mp div with h|h <;> omega
    · rw [←val] at bad
      have Peq : (z^2+1)/2=P := by omega
      rw [Peq] at bad
      have five := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) pp).mp bad
      nlinarith [Nat.mul_self_le_mul_self lo]
  subst z
  have van : (2:ZMod 3329)^1664=1 := by decide +kernel
  have neg := (ZMod.natCast_eq_zero_iff (2^a+1) 3329).mpr dv
  push_cast at neg
  have neg' : (2:ZMod 3329)^a = -1 := eq_neg_of_add_eq_zero_left neg
  have pow := congrArg (fun v : ZMod 3329 => v^13) neg'
  change ((2:ZMod 3329)^a)^13=(-1)^13 at pow
  rw [←pow_mul,show a*13=1664*k by omega,pow_mul,van,one_pow] at pow
  exact (by decide : (1:ZMod 3329)≠(-1)^13) pow

theorem below_min {n z : ℕ} {S : Finset ℕ} (good : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (minz : ∀p∈S,z≤p) :
    ∀q∈n.primeFactors, q≠2 → q<z → n.factorization q=1 := by
  intro q m ne below
  have qp:=Nat.prime_of_mem_primeFactors m
  have pos:=qp.factorization_pos_of_dvd good.2.ne' (Nat.dvd_of_mem_primeFactors m)
  by_contra h
  have mS:=(hs q).mpr ⟨qp,ne,(qp.pow_dvd_iff_le_factorization good.2.ne').mpr (by omega)⟩
  exact (Nat.not_le_of_gt below) (minz q mS)

theorem shell_supply {n z D u M : ℕ} (good : Erdos1052.IsUnitaryPerfect n) (mz : z∈n.primeFactors)
    (uo : Odd u) (expo : n.factorization z=D*u) (half : 2*M=z^D+1) (oddM : Odd M) :
    M∣n ∧ ∀p∈M.primeFactors,
      (z^(n.factorization z)+1).factorization p=M.factorization p+u.factorization p ∧
      M.factorization p+u.factorization p≤n.factorization p := by
  have lift : z^D+1∣z^(n.factorization z)+1 := by
    rw [expo,pow_mul];simpa only [one_pow] using uo.nat_add_dvd_pow_add_pow (z^D) 1
  have prod:=Finset.dvd_prod_of_mem (fun p:ℕ => 1+p^(n.factorization p)) mz
  rw [OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul good,add_comm] at prod
  have MM : M∣z^D+1 := half ▸ dvd_mul_left M 2
  have mn:=oddM.coprime_two_right.dvd_of_dvd_mul_left ((MM.trans lift).trans prod)
  refine ⟨mn,?_⟩
  intro p mp
  have pp:=Nat.prime_of_mem_primeFactors mp
  have pm:=Nat.dvd_of_mem_primeFactors mp
  have p2 : p≠2 := fun e => (Nat.not_even_iff_odd.mpr oddM) (even_iff_two_dvd.mpr (e ▸ pm))
  have nt : ¬p∣2 := fun d => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp d)
  have hit:=pm.trans MM
  have nd : ¬p∣z^D := fun h => pp.not_dvd_one ((Nat.dvd_add_right h).mp hit)
  have elt:=odd_lte pp (pp.odd_of_ne_two p2) hit nd uo
  have zm : (z^D+1).factorization p=M.factorization p := by
    rw [←half,Nat.factorization_mul (by decide : (2:ℕ)≠0) ((Nat.mem_primeFactors.mp mp).2.2),Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nt,zero_add]
  have eq : (z^(n.factorization z)+1).factorization p=M.factorization p+u.factorization p := by
    simpa only [expo,pow_mul,zm] using elt
  have total:=total good pp p2
  have le:=Finset.single_le_sum (s:=n.primeFactors) (f:=fun r : ℕ => (r^(n.factorization r)+1).factorization p) (fun _ _ => Nat.zero_le _) mz
  rw [total,eq] at le
  exact ⟨eq,le⟩

theorem binary_phase {a r : ℕ} (rp : r.Prime) (rlo : 2<r) (ad : 128∣a) (dv : r∣2^a+1) : 256∣r-1 := by
  obtain ⟨k,hk⟩:=ad
  have h : r∣(2^k)^(2^7)+1 := by simpa only [←pow_mul,show (2:ℕ)^7=128 by decide,Nat.mul_comm k 128,←hk] using dv
  exact (shell_order rp rlo h).2

theorem other_carrier {z P a : ℕ} {S : Finset ℕ} (zp : z.Prime) (pp : P.Prime) (lo : 2622≤z)
    (minz : ∀s∈S,z≤ s) (card : S.card=2) (pair : 2*P=z^2+1) (ad : 128∣a)
    (binary : ∃r∈S,r∣2^a+1 ∧ r%3=2) (primeS : ∀s∈S,s.Prime)
    (mass : (2501/2500:ℚ)<∏s∈S,(1+5/(s:ℚ)))
    (forbid : ¬13∣((z-1)/2)^2+(z-1)/2+1) :
    ∃r∈S,z<r ∧ r∣2^a+1 ∧ r%3=2 ∧ 256∣r-1 := by
  obtain ⟨r,mr,dv,phase⟩:=binary
  have zr:=minz r mr
  have rd:=binary_phase (primeS r mr) (by omega) ad dv
  refine ⟨r,mr,?_,dv,phase,rd⟩
  by_contra! le
  have ze : r=z := by omega
  subst r
  have hi : z<25003 := by
    by_contra! h
    have ub : ∏s∈S,(1+5/(s:ℚ)) ≤ ∏_s∈S,(1+5/25003:ℚ) := by
      apply Finset.prod_le_prod (fun _ _ => by positivity)
      intro s hs
      have bound : (25003:ℚ)≤ s := by exact_mod_cast h.trans (minz s hs)
      exact add_le_add_right (div_le_div_of_nonneg_left (by norm_num) (by norm_num) bound) _
    rw [Finset.prod_const,card] at ub
    exact (by norm_num : ¬(2501/2500:ℚ)<(1+5/25003)^2) (mass.trans_le ub)
  obtain ⟨j,hj⟩:=rd
  have val : z=256*j+1 := by omega
  have tab : ∀j : Fin 98, let t:=256*j.val+1
      2622≤t → t<25003 → t%3=2 → t=3329 ∨ t=17921 ∨
      (∃d∈([5,7,11,13,17,19,31,37,43,47,67,101] : List ℕ),1<d ∧ d<t ∧ d∣t) ∨
      (∃d∈([5,3733] : List ℕ),1<d ∧ d<(t^2+1)/2 ∧ d∣(t^2+1)/2) := by decide +kernel
  have test:=tab ⟨j,by omega⟩
  change 2622≤256*j+1 → _ at test
  rw [←val] at test
  obtain e|e|⟨d,_,h1,h2,dvd⟩|⟨d,_,h1,h2,dvd⟩:=test lo hi phase
  · rw [e] at dv
    obtain ⟨k,hk⟩:=ad
    have van : (2:ZMod 3329)^1664=1 := by decide +kernel
    have neg := (ZMod.natCast_eq_zero_iff (2^a+1) 3329).mpr dv
    push_cast at neg
    have pow := congrArg (fun v : ZMod 3329 => v^13) (eq_neg_of_add_eq_zero_left neg)
    change ((2:ZMod 3329)^a)^13=(-1)^13 at pow
    rw [←pow_mul,show a*13=1664*k by omega,pow_mul,van,one_pow] at pow
    exact (by decide : (1:ZMod 3329)≠(-1)^13) pow
  · rw [e] at forbid; exact forbid (by decide)
  · rcases (Nat.dvd_prime zp).mp dvd with h|h <;> omega
  · have Peq : (z^2+1)/2=P := by omega
    rw [Peq] at h2 dvd
    rcases (Nat.dvd_prime pp).mp dvd with h|h <;> omega

private theorem companion_ne_two {z P : ℕ} (lo : 2622≤z) (half : 2*P=z^2+1) : P≠2 := by
  have lb : 6874884≤z^2 := by simpa only [pow_two] using Nat.mul_self_le_mul_self lo
  omega

private theorem simple_valuation {f t : ℕ} (le : 1+t≤f) (unit : f=1) (pos : 0<t) : False := by omega
private theorem repeated_valuation {f t : ℕ} (le : 1+t≤f) (ne : f≠1) : 2≤f := by omega
private theorem above_one {b : ℕ} (pos : 1≤b) (ne : b≠1) : 2≤b := by omega
private theorem prime_above_two {z p : ℕ} (lo : 2622≤z) (lt : z<p) : 2<p := by omega
private theorem impossible_thirteen (h : (13:ℕ)=19 ∨ (13:ℕ)=991 ∨ (13:ℕ)=1783) : False := by rcases h with h|h|h <;> contradiction

/-- The simple companion has one source. Its successor supplies a restricted ternary component. -/
def H1 : Prop :=
  ∀ z : ℕ, ∃ A : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
    let a:=padicValNat 2 n
    z.Prime → 2622≤z → z<250100 → Erdos1052.IsUnitaryPerfect n →
    (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → z∈S → (∀p∈S,z≤p) → S.card≤20 →
    (∀p∈S,128≤p ∧ S.card+3≤p) →
    (∏p∈S,(((p:ℚ)+1)/((p:ℚ)-2-S.card)))≤2101/2097 →
    2501/2500<(∏p∈S,(1+5/(p:ℚ))) → 128∣a →
    (∀N : Finset ℕ,S⊆N → (∀p∈N,p.Prime ∧ 128≤p ∧ N.card+3≤p) →
      (∏p∈N,(((p:ℚ)+1)/((p:ℚ)-2-N.card)))≤2101/2097 →
      (∃p∈N,p∣2^a+1 ∧ p%3=2) ∧ ∀p∈N,p%3=2 → Even (n.factorization p)) →
    (∀q : ℕ,q.Prime → q∣n → q<1899 → q∈([2,3,5,7,19,31,223,991,1783] : List ℕ)) →
    (∀q∈([3,5,7,19,31,223,991,1783] : List ℕ),q∣n) →
    ∀u : ℕ, Odd u → n.factorization z=2*u →
    let P:=(z^2+1)/2
    P.Prime → P∣n → 2≤S.card → n.factorization P=1 → ¬P∣u →
    (∀r∈n.primeFactors,r≠z → ¬P∣r^n.factorization r+1) →
    let m:=(z-1)/2
    let W:=m^2+m+1
    W∣n → (∀q : ℕ,q.Prime → q∣W → q%3=1) →
    (∀q : ℕ,q.Prime → q<1899 → q∣W → (q=19 ∨ q=991 ∨ q=1783) ∧ ¬q^2∣W) →
    (S.card=2 → ∃r∈S,z<r ∧ r∣2^a+1 ∧ r%3=2 ∧ 256∣r-1 ∧ Even (n.factorization r)) → a≤A

/-- The repeated quadratic companion consumes one repeated-prime slot and forces a third. -/
def H2 : Prop :=
  ∀ z : ℕ, ∃ A : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
    let a:=padicValNat 2 n
    z.Prime → 2622≤z → z<250100 → Erdos1052.IsUnitaryPerfect n →
    (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → z∈S → (∀p∈S,z≤p) → S.card≤20 →
    (∀p∈S,128≤p ∧ S.card+3≤p) →
    (∏p∈S,(((p:ℚ)+1)/((p:ℚ)-2-S.card)))≤2101/2097 →
    2501/2500<(∏p∈S,(1+5/(p:ℚ))) → 128∣a →
    (∀N : Finset ℕ,S⊆N → (∀p∈N,p.Prime ∧ 128≤p ∧ N.card+3≤p) →
      (∏p∈N,(((p:ℚ)+1)/((p:ℚ)-2-N.card)))≤2101/2097 →
      (∃p∈N,p∣2^a+1 ∧ p%3=2) ∧ ∀p∈N,p%3=2 → Even (n.factorization p)) →
    (∀q : ℕ,q.Prime → q∣n → q<1899 → q∈([2,3,5,7,19,31,223,991,1783] : List ℕ)) →
    (∀q∈([3,5,7,19,31,223,991,1783] : List ℕ),q∣n) →
    ∀u : ℕ, Odd u → n.factorization z=2*u →
    let P:=(z^2+1)/2
    P.Prime → P∣n → P∈S → 3≤S.card →
    (z^(n.factorization z)+1).factorization P=1+u.factorization P →
    1+u.factorization P≤n.factorization P → a≤A

/-- All factors of the higher component have exact binary order and known incoming valuation. -/
def H3 : Prop :=
  ∀ z b : ℕ, ∃ A : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
    let a:=padicValNat 2 n
    z.Prime → 2622≤z → z<250100 → Erdos1052.IsUnitaryPerfect n →
    (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → z∈S → (∀p∈S,z≤p) → S.card≤20 →
    (∀p∈S,128≤p ∧ S.card+3≤p) →
    (∏p∈S,(((p:ℚ)+1)/((p:ℚ)-2-S.card)))≤2101/2097 →
    2501/2500<(∏p∈S,(1+5/(p:ℚ))) → 128∣a →
    (∀N : Finset ℕ,S⊆N → (∀p∈N,p.Prime ∧ 128≤p ∧ N.card+3≤p) →
      (∏p∈N,(((p:ℚ)+1)/((p:ℚ)-2-N.card)))≤2101/2097 →
      (∃p∈N,p∣2^a+1 ∧ p%3=2) ∧ ∀p∈N,p%3=2 → Even (n.factorization p)) →
    (∀q : ℕ,q.Prime → q∣n → q<1899 → q∈([2,3,5,7,19,31,223,991,1783] : List ℕ)) →
    (∀q∈([3,5,7,19,31,223,991,1783] : List ℕ),q∣n) →
    2≤S.card → 2≤b → b≤7 → ∀u : ℕ, Odd u → n.factorization z=2^b*u →
    let M:=(z^(2^b)+1)/2
    1<M → Odd M → M∣n → M.primeFactorsList.length<2^b →
    (∀p∈M.primeFactors,z<p ∧ orderOf (z:ZMod p)=2^(b+1) ∧ 2^(b+1)∣p-1 ∧
      (z^(n.factorization z)+1).factorization p=M.factorization p+u.factorization p ∧
      M.factorization p+u.factorization p≤n.factorization p) → a≤A

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro simple repeated higher z b
  obtain ⟨A,hA⟩:=simple z
  obtain ⟨B,hB⟩:=repeated z
  obtain ⟨C,hC⟩:=higher z b
  refine ⟨max (max A B) C,?_⟩
  intro n zp lo hi bl bh small exc good _ S hs lower upper _ d3 d5 d7 d19 allN _ _ d31 allowed d223 d991 d1783 _ mass cards ad maxcard zS minz eu
  obtain ⟨u,uo,expo⟩:=eu
  have mz : z∈n.primeFactors := zp.mem_primeFactors ((dvd_pow_self z (by decide : (2:ℕ)≠0)).trans ((hs z).mp zS).2.2) good.2.ne'
  have sl : ∀q : ℕ,q.Prime → q∣n → q<1899 → q∈([2,3,5,7,19,31,223,991,1783] : List ℕ) := by
    intro q qp qd ql; simpa using allowed q qp qd ql
  have seeds : ∀q∈([3,5,7,19,31,223,991,1783] : List ℕ),q∣n := by
    intro q h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  obtain ⟨big,oddM,half,more,len,first⟩:=packet zp lo hi bl small exc
  obtain ⟨mn,vals⟩:=shell_supply good mz uo expo half oddM
  have witnesses := allN S Subset.rfl (fun p hp => ⟨((hs p).mp hp).1,lower p hp⟩) upper
  by_cases one : b=1
  · subst b
    simp only [pow_one] at expo half oddM mn vals first big
    let P:=(z^2+1)/2
    have pp : P.Prime:=first trivial
    have pP : P∈P.primeFactors:=pp.mem_primeFactors (dvd_refl P) pp.ne_zero
    obtain ⟨v,le⟩:=vals P pP
    change (z^(n.factorization z)+1).factorization P=P.factorization P+u.factorization P at v
    change P.factorization P+u.factorization P≤n.factorization P at le
    rw [pp.factorization_self] at v le
    have q2:=companion_ne_two lo (show 2*P=z^2+1 from half)
    have sim:=below_min good hs minz
    by_cases oneP : n.factorization P=1
    · have po : Odd (n.factorization P):=oneP ▸ (by decide : Odd 1)
      have nu : ¬P∣u := by
        intro hit; have un : u≠0 := by intro h; simp [h] at uo
        have pos:=pp.factorization_pos_of_dvd un hit
        exact simple_valuation le oneP pos
      have zd : P∣z^(n.factorization z)+1 := by
        by_contra hf
        have zero := Nat.factorization_eq_zero_of_not_dvd hf
        exact Nat.succ_ne_zero _ (by simpa only [Nat.add_comm 1] using v.symm.trans zero)
      have onlyP := fun r (hr : r∈n.primeFactors) (ne : r≠z) => unique_supply good pp q2 oneP mz hr ne zd
      have next:=supplied good zp lo pp half mz uo expo po
      have forbidden:=small_children good zp lo pp half mz uo expo po allowed sim d223 d991 d1783
      have avoid13 : ¬13∣((z-1)/2)^2+(z-1)/2+1 := by
        intro hit;exact impossible_thirteen (forbidden 13 (by decide) (by decide) hit).1
      have other := fun (card : S.card=2) => other_carrier zp pp lo minz card half ad witnesses.1 (fun s ms => ((hs s).mp ms).1) mass avoid13
      have res:=hA n S zp lo hi good hs zS minz maxcard lower upper mass ad allN sl seeds u uo expo pp mn cards oneP nu onlyP next.2.1 (ternary zp lo half).2.2 forbidden (by
        intro card;obtain ⟨r,mr,lt,dv,phase,mod⟩:=other card
        exact ⟨r,mr,lt,dv,phase,mod,witnesses.2 r mr phase⟩)
      exact le_trans res ((le_max_left A B).trans (le_max_left _ _))
    · have pc : P∈S := (hs P).mpr ⟨pp,q2,(pp.pow_dvd_iff_le_factorization good.2.ne').mpr (repeated_valuation le oneP)⟩
      have rank3:=rank_three zp pp lo zS pc half ad witnesses.1 mass
      have res:=hB n S zp lo hi good hs zS minz maxcard lower upper mass ad allN sl seeds u uo expo pp mn pc rank3 v le
      exact le_trans res ((le_max_right A B).trans (le_max_left _ _))
  · have res:=hC n S zp lo hi good hs zS minz maxcard lower upper mass ad allN sl seeds cards (above_one bl one) bh u uo expo big oddM mn len (by
      intro p hp
      have pgt:=more p hp
      have md:=Nat.dvd_of_mem_primeFactors hp
      have divides:=dvd_mul_left ((z^(2^b)+1)/2) 2
      rw [half] at divides
      have hit:=md.trans divides
      have ord:=shell_order (Nat.prime_of_mem_primeFactors hp) (prime_above_two lo pgt) hit
      exact ⟨pgt,ord.1,ord.2,vals p hp⟩)
    exact le_trans res (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
