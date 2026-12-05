import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic

/-!
# Where the powers of 257 must come from in the large-exponent branch

Write the multiplicity of 257 as e = 2^(t+25) w with w odd. If a prime
dividing 257^e+1 has successor 2 * 257^l, quadratic reciprocity and the
order of a square give 2^(t+18) ∣ l. All these distinct primes divide
the single integer 2^(256*w)-1, so their combined multiplicity is < 32*w.

The exact factorization balance then localizes a third of the remaining
multiplicity in one of three explicit sets. A mixed prime from the 257
seed also imposes a congruence on its complementary cofactor. In every
case a prime of the base seed 257^(2^(t+25))+1 has a successor divisible
by an ordinary prime outside the forced seven-prime set.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2_H4_R2

namespace Fermat257

theorem rootLevel {p k : ℕ} (pp : p.Prime) (big : 2<p) {x : ZMod p}
    (neg : x^(2^k)=-1) : 2^(k+1)∣p-1 := by
  let _ : Fact p.Prime := ⟨pp⟩
  have n1 : (-1 : ZMod p)≠1 := by
    intro h
    have zero : (2:ZMod p)=0 := by linear_combination -h
    have dv : p∣2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast zero)
    exact (Nat.not_le_of_gt big) (Nat.le_of_dvd (by decide) dv)
  have nz : x≠0 := by
    rintro rfl
    rw [zero_pow (pow_ne_zero _ (by decide))] at neg
    exact (neg_ne_zero.mpr one_ne_zero) neg.symm
  have full : x^(2^(k+1))=1 := by rw [pow_succ,pow_mul,neg]; norm_num
  obtain ⟨i,le,eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (orderOf_dvd_of_pow_eq_one full)
  have hi : i=k+1 := by
    by_contra ne
    have smaller : i≤k := by omega
    have pow1 := orderOf_dvd_iff_pow_eq_one.mp (eq ▸ pow_dvd_pow 2 smaller : orderOf x ∣ 2^k)
    exact n1 (neg.symm.trans pow1)
  rw [←hi,←eq]
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)

theorem seedLevel {p h w : ℕ} (pp : p.Prime) (big : 2<p) (dv : p∣257^(2^h*w)+1) :
    2^(h+1)∣p-1 := by
  have z := (ZMod.natCast_eq_zero_iff _ p).mpr dv
  push_cast at z
  apply rootLevel pp big (x:=(257:ZMod p)^w)
  rw [←pow_mul,Nat.mul_comm w]
  exact eq_neg_of_add_eq_zero_left z

/-- A root that returns a factor of 257 is a quadratic-residue root.
Reciprocity adds a full power of two to the congruence on p. -/
theorem chargedLevel {p h w : ℕ} (pp : p.Prime) (big : 2<p) (dv : p∣257^(2^h*w)+1)
    (charge : 257∣p+1) : 2^(h+2)∣p-1 := by
  let _ : Fact p.Prime := ⟨pp⟩
  let _ : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  have zero := (ZMod.natCast_eq_zero_iff _ 257).mpr charge
  push_cast at zero
  have sq : IsSquare (p : ZMod 257) := by
    refine ⟨16,?_⟩
    have e : (p:ZMod 257) = -1 := eq_neg_of_add_eq_zero_left zero
    rw [e]; decide
  obtain ⟨u,hu⟩ := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p:=257) (q:=p) (by decide) (by omega)).mp sq
  have eq : (257:ZMod p)=u^2 := by simpa [pow_two] using hu
  have z := (ZMod.natCast_eq_zero_iff _ p).mpr dv
  push_cast at z
  have neg : (u^w)^(2^(h+1))=-1 := by
    rw [eq,←pow_mul] at z
    rw [←pow_mul,pow_succ]
    rw [show w*(2^h*2)=2*(2^h*w) by ring]
    exact eq_neg_of_add_eq_zero_left z
  exact rootLevel pp big neg

theorem terminalLevel {p t w l : ℕ} (pp : p.Prime) (big : 2<p)
    (dv : p∣257^(2^(t+25)*w)+1) (form : p+1=2*257^l) : 2^(t+18)∣l := by
  have lp : 0<l := by
    by_contra! no
    have e : l=0 := by omega
    rw [e,pow_zero,mul_one] at form
    omega
  have charge : 257∣p+1 := form ▸ (dvd_pow_self 257 lp.ne').mul_left 2
  have lvl := chargedLevel pp big dv charge
  have pos : 0<257^l := by positivity
  have ps : p-1=2*(257^l-1) := by omega
  rw [ps,show t+25+2=t+26+1 by omega,pow_succ,mul_comm (2^(t+26)) 2] at lvl
  have half := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) lvl
  have evenl : Even l := by
    by_contra no
    obtain ⟨k,hk⟩ := Nat.not_even_iff_odd.mp no
    have d : 512∣257^l-1 := (show (2:ℕ)^9∣2^(t+26) from pow_dvd_pow 2 (by omega)).trans half
    have a : 257^l ≡ 1 [MOD 512] := ((Nat.modEq_iff_dvd' pos).mpr d).symm
    have b : 257^l ≡ 257 [MOD 512] := by
      rw [hk,pow_succ,pow_mul]
      simpa using ((show 257^2 ≡ 1 [MOD 512] by decide).pow k).mul_right 257
    exact (by decide : ¬(257 ≡ 1 [MOD 512])) (b.symm.trans a)
  have lte := padicValNat.pow_two_sub_one (by decide : 1<257) (by decide) lp.ne' evenl
  have hpos : 1<257^l := one_lt_pow₀ (by decide) lp.ne'
  have low := (padicValNat_dvd_iff_le (p:=2) (by omega : 257^l-1≠0)).mp half
  have v1 : padicValNat 2 258=1 := by
    have a := (padicValNat_dvd_iff_le (p:=2) (a:=258) (n:=1) (by decide)).mp (by decide)
    have b := mt (padicValNat_dvd_iff_le (p:=2) (a:=258) (n:=2) (by decide)).mpr (by decide)
    omega
  have v8 : padicValNat 2 256=8 := by
    have a := (padicValNat_dvd_iff_le (p:=2) (a:=256) (n:=8) (by decide)).mp (by decide)
    have b := mt (padicValNat_dvd_iff_le (p:=2) (a:=256) (n:=9) (by decide)).mpr (by decide)
    omega
  change padicValNat 2 (257^l-1)+1 = padicValNat 2 258+padicValNat 2 256+padicValNat 2 l at lte
  exact (padicValNat_dvd_iff_le (p:=2) lp.ne').mpr (by omega)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (exists_prime_mod3 exists_quot_mod facts prime_dvd_prime_pow)

theorem binaryOnce {a : ℕ} (res : a%16=8)
    (good : ∀p : ℕ,p.Prime → p∣2^a+1 → p%3=2 → p=257) :
    (2^a+1).factorization 257=1 ∧ ¬257∣a := by
  let w := a/8
  have aw : a=8*w := by dsimp [w]; omega
  have ow : Odd w := by refine ⟨a/16,?_⟩; dsimp [w]; omega
  have no : ¬257∣w := by
    intro bad
    obtain ⟨k,hk⟩ := bad
    have ok : Odd k := (Nat.odd_mul.mp (hk ▸ ow)).2
    have sub : 2^2056+1∣2^a+1 := by
      rw [aw,hk,←Nat.mul_assoc,pow_mul]
      simpa only [one_pow] using ok.nat_add_dvd_pow_add_pow (2^2056) 1
    let M := (2^2056+1)/257^2
    have m : M%3=2 := by dsimp only [M]; decide +kernel
    have d : M∣2^2056+1 := by dsimp only [M]; decide +kernel
    have nz : ¬257∣M := by dsimp only [M]; decide +kernel
    obtain ⟨p,pp,pd,m3⟩ := exists_prime_mod3 M m
    exact nz (good p pp (pd.trans (d.trans sub)) m3 ▸ pd)
  obtain ⟨Q,fac,mod⟩ := exists_quot_mod (z:=256) ow
  have eq : 2^a+1=257*Q := by
    rw [aw,pow_mul]
    simpa only [show (2:ℕ)^8=256 by decide,Nat.add_comm 1] using fac
  have qpos : Q≠0 := fun z => by rw [z,mul_zero] at eq; omega
  have qno : ¬257∣Q := by
    intro d
    exact no (Nat.dvd_of_mod_eq_zero (mod ▸ Nat.mod_eq_zero_of_dvd d))
  have pp : Nat.Prime 257 := by norm_num
  constructor
  · rw [eq,Nat.factorization_mul (by decide) qpos,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd qno,add_zero,pp.factorization_self]
  · rw [aw]
    exact fun d => (pp.dvd_mul.mp d).elim (by decide) no

/-- All direct roots with a successor supported on 2 and 257 divide the same
    integer with exponent depending only on the odd part of e. -/
theorem commonBinary {p t w l : ℕ} (pp : p.Prime) (big : 2<p)
    (dv : p∣257^(2^(t+25)*w)+1) (form : p+1=2*257^l) : p∣2^(256*w)-1 := by
  obtain ⟨k,hk⟩ := terminalLevel pp big dv form
  have seed := (ZMod.natCast_eq_zero_iff _ p).mpr dv
  push_cast at seed
  have neg : (257:ZMod p)^(2^(t+25)*w)=-1 := eq_neg_of_add_eq_zero_left seed
  have rel : (2:ZMod p)*257^l=1 := by
    have hz := congrArg (Nat.cast : ℕ→ZMod p) form
    push_cast at hz
    simpa using hz.symm
  have exp : l*(256*w)=(2^(t+25)*w)*(2*k) := by
    rw [hk,show t+25=(t+18)+7 by omega,pow_add]
    norm_num
    ring
  have elm : ((257:ZMod p)^l)^(256*w)=1 := by
    rw [←pow_mul,exp,pow_mul,neg,pow_mul]
    norm_num
  have bin := congrArg (fun z : ZMod p => z^(256*w)) rel
  change ((2:ZMod p)*257^l)^(256*w)=(1:ZMod p)^(256*w) at bin
  rw [mul_pow,elm,mul_one,one_pow] at bin
  have mod : 1 ≡ 2^(256*w) [MOD p] := (ZMod.natCast_eq_natCast_iff ..).mp (by push_cast; exact bin.symm)
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mp mod

theorem totalPure {T : Finset ℕ} {t w : ℕ} (wp : 0<w) (charge : ℕ→ℕ)
    (pr : ∀p∈T,p.Prime ∧ 2<p)
    (dv : ∀p∈T,p∣257^(2^(t+25)*w)+1)
    (form : ∀p∈T,p+1=2*257^(charge p)) :
    (∑p∈T,charge p)<32*w ∧ 2^(t+18)*T.card ≤ ∑p∈T,charge p ∧
      (∏p∈T,p) ∣ 2^(256*w)-1 := by
  have cd := Finset.prod_primes_dvd _ (fun p hp => (pr p hp).1.prime)
    (fun p hp => commonBinary (pr p hp).1 (pr p hp).2 (dv p hp) (form p hp))
  have product : 2^(8*∑p∈T,charge p) ≤ ∏p∈T,p := by
    rw [pow_mul,←Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod' (fun p hp => ?_)
    have le := Nat.pow_le_pow_left (by decide : 2^8≤257) (charge p)
    have pos : 0<257^(charge p) := by positivity
    have eq := form p hp
    omega
  have exp : 0<256*w := by omega
  have pos : 1<(2:ℕ)^(256*w) := one_lt_pow₀ (by decide) exp.ne'
  have le := Nat.le_of_dvd (by omega : 0<2^(256*w)-1) cd
  have pbound : 2^(8*∑p∈T,charge p)<2^(256*w) := by omega
  have lt := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp pbound
  refine ⟨by omega,?_,cd⟩
  have per (p : ℕ) (hp : p∈T) : 2^(t+18)≤charge p := by
    have nz : charge p≠0 := by
      intro z
      have eq := form p hp
      rw [z,pow_zero,mul_one] at eq
      have hi := (pr p hp).2
      omega
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero nz) (terminalLevel (pr p hp).1 (pr p hp).2 (dv p hp) (form p hp))
  simpa [Nat.mul_comm] using Finset.sum_le_sum per

theorem totalCharge {a e : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (E : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (once : (2^a+1).factorization 257=1) :
    1+(∑p∈P,(p+1).factorization 257)=e := by
  let v (n : ℕ) := n.factorization 257
  have vm {x y : ℕ} (x0 : x≠0) (y0 : y≠0) : v (x*y)=v x+v y := by
    simp only [v,Nat.factorization_mul x0 y0,Finsupp.add_apply]
  have vp {f : ℕ→ℕ} (h : ∀p∈P,f p≠0) : v (∏p∈P,f p)=∑p∈P,v (f p) := by
    simp only [v,Nat.factorization_prod h,Finset.sum_apply']
  have zp : 0<∏p∈P,p := Finset.prod_pos (fun p hp => (pr p hp).1.pos)
  have sp : 0<∏p∈P,(p+1) := Finset.prod_pos (fun _ _ => by omega)
  have clean : (∑p∈P,v p)=0 := by
    apply Finset.sum_eq_zero
    intro p hp
    exact Nat.factorization_eq_zero_of_not_dvd (fun d => (pr p hp).2.2 ((Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 257) (pr p hp).1).mp d).symm)
  have z257 : v (257^e)=e := by simp [v,Nat.factorization_pow,(show Nat.Prime 257 by norm_num).factorization_self]
  have ztwo : v (2^(a+1))=0 := Nat.factorization_eq_zero_of_not_dvd (fun d =>
    (by decide : ¬257∣2) ((show Nat.Prime 257 by norm_num).dvd_of_dvd_pow d))
  have zseed : v (1+257^e)=0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    cases e with
    | zero => decide
    | succ e =>
      have d : 257∣257^(e+1) := dvd_pow_self _ (by omega)
      intro h
      exact (by decide : ¬257∣1) ((Nat.dvd_add_iff_left d).mpr h)
  have eq := congrArg v E
  rw [vm (by positivity) sp.ne',vm (by positivity) (by positivity),vm (by positivity) zp.ne',
    vm (by positivity) (by positivity),vp (fun _ _ => Nat.succ_ne_zero _),vp (fun p hp => (pr p hp).1.ne_zero),
    clean,z257,ztwo,zseed,show v (2^a+1)=1 from once] at eq
  simpa [v] using eq

/-- Total return from the binary seed is controlled by the binary exponent. -/
theorem binaryCapacity (a : ℕ) (B : Finset ℕ) (hp : ∀p∈B,p.Prime ∧ p≠2 ∧ p∣2^a+1) (apos : 0<a) :
    8*(∑p∈B,(p+1).factorization 257)≤a := by
  have dv := Finset.prod_primes_dvd (2^a+1) (fun p h => (hp p h).1.prime) (fun p h => (hp p h).2.2)
  have prod : 2^(8*∑p∈B,(p+1).factorization 257) ≤ ∏p∈B,p := by
    rw [pow_mul,←Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod' (fun p hr => ?_)
    let l := (p+1).factorization 257
    have le := Nat.pow_le_pow_left (by decide : 2^8≤257) l
    have dvd := Nat.ordProj_dvd (p+1) 257
    have odd : Odd (257^l) := (by decide : Odd 257).pow
    have pp := (hp p hr).1.odd_of_ne_two (hp p hr).2.1
    have bound := Nat.le_of_dvd (Nat.succ_pos p) dvd
    change 257^l≤p+1 at bound
    change (2^8)^l≤p
    obtain ⟨i,hi⟩ := odd
    obtain ⟨j,hj⟩ := pp
    omega
  have cap := prod.trans (Nat.le_of_dvd (Nat.succ_pos _) dv)
  by_contra! bad
  have next := Nat.pow_le_pow_right (by decide : 0<2) (show a+1 ≤ 8*(∑p∈B,(p+1).factorization 257) by omega)
  have large : 1<2^a := one_lt_pow₀ (by decide) apos.ne'
  rw [pow_succ] at next
  omega

/-- Remove the powers of 2 and 257 from a successor. All the other prime
factors are simple, so their product occurs with no exponents. -/
theorem oddPart {p : ℕ} (evenSucc : 2∣p+1)
    (squarefree : ∀q : ℕ,q.Prime → q≠2 → q≠257 → ¬q*q∣p+1) :
    let U := ((p+1).primeFactors.erase 2).erase 257
    p+1=2^((p+1).factorization 2)*257^((p+1).factorization 257)*(∏q∈U,q) := by
  intro U
  let W := insert 257 (p+1).primeFactors
  have two : 2∈W := Finset.mem_insert_of_mem (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,evenSucc,Nat.succ_ne_zero _⟩)
  have q257 : 257∈W.erase 2 := Finset.mem_erase.mpr ⟨by decide,Finset.mem_insert_self ..⟩
  have eq : (∏q∈W,q^((p+1).factorization q))=p+1 := by
    have h := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_primeFactors_pow_self (Nat.succ_ne_zero p)
    by_cases z : 257∈(p+1).primeFactors
    · simpa only [W,Finset.insert_eq_of_mem z] using h
    have nz : ¬257∣p+1 := fun d => z (Nat.mem_primeFactors.mpr ⟨by norm_num,d,Nat.succ_ne_zero _⟩)
    simpa [W,Finset.prod_insert z,Nat.factorization_eq_zero_of_not_dvd nz] using h
  have erase : (W.erase 2).erase 257=U := by ext q; simp [U,W]; tauto
  rw [←Finset.mul_prod_erase _ _ two,←Finset.mul_prod_erase _ _ q257,erase,←mul_assoc] at eq
  apply eq.symm.trans
  congr 1
  apply Finset.prod_congr rfl
  intro q hq
  obtain ⟨q257,hr⟩ := Finset.mem_erase.mp hq
  obtain ⟨q2,pr⟩ := Finset.mem_erase.mp hr
  obtain ⟨qp,qd,qn⟩ := Nat.mem_primeFactors.mp pr
  have lo := qp.factorization_pos_of_dvd qn qd
  have hi : ¬2≤(p+1).factorization q := fun h => squarefree q qp q2 q257 (by simpa [pow_two] using (qp.pow_dvd_iff_le_factorization qn).mpr h)
  rw [show (p+1).factorization q=1 by omega,pow_one]

set_option maxRecDepth 4000 in
theorem mixedChild {p : ℕ} {P : Finset ℕ} (big : 1783<p)
    (level : 512∣p-1) (pp : p.Prime) (pP : p∈P)
    (noSquare : ∀r : ℕ,r.Prime → r≠2 → r≠257 → ¬r*r∣p+1)
    (supply : ∀r : ℕ,r.Prime → r≠2 → r≠257 → r∣p+1 → r∈P)
    (unique : ∀ s∈P, ∀r : ℕ,r.Prime → r≠2 → r≠257 → r∣p+1 → r∣s+1 → p=s)
    (core : ({3,5,7,19,31,223,1783}:Finset ℕ)⊆P)
    (mixed : p+1≠2*257^((p+1).factorization 257)) :
    ∃ r∈P, r∉({3,5,7,19,31,223,1783}:Finset ℕ) ∧ r∣p+1 := by
  classical
  by_contra! all
  obtain ⟨v,hv⟩ := level
  have pform : p=512*v+1 := by omega
  have b : (p+1).factorization 2=1 := by
    have one : 2∣p+1 := by omega
    have lo := Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero p) one
    have hi : ¬2≤(p+1).factorization 2 := fun h => (by omega : ¬4∣p+1) ((Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mpr h)
    change 0<(p+1).factorization 2 at lo
    omega
  let U := ((p+1).primeFactors.erase 2).erase 257
  have fac := oddPart (p:=p) (by omega) noSquare
  change p+1=2^((p+1).factorization 2)*257^((p+1).factorization 257)*(∏r∈U,r) at fac
  rw [b,pow_one] at fac
  have sub : U⊆({19,31,1783}:Finset ℕ) := by
    intro r hr
    obtain ⟨rz,hr'⟩ := Finset.mem_erase.mp hr
    obtain ⟨r2,rf⟩ := Finset.mem_erase.mp hr'
    obtain ⟨rp,rd,_⟩ := Nat.mem_primeFactors.mp rf
    have rin := supply r rp r2 rz rd
    have pool : r∈({3,5,7,19,31,223,1783}:Finset ℕ) := by by_contra h; exact all r rin h rd
    have forbid {s : ℕ} (sc : s∈({3,5,7,19,31,223,1783}:Finset ℕ)) (ss : s≤1783) (sd : r∣s+1) : False :=
      (by omega : p≠s) (unique s (core sc) r rp r2 rz rd sd)
    simp only [Finset.mem_insert,Finset.mem_singleton] at pool ⊢
    rcases pool with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (forbid (s:=5) (by decide) (by decide) (by decide)).elim
    · exact (forbid (s:=19) (by decide) (by decide) (by decide)).elim
    · exact (forbid (s:=223) (by decide) (by decide) (by decide)).elim
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact (forbid (s:=1783) (by decide) (by decide) (by decide)).elim
    · exact Or.inr (Or.inr rfl)
  have half : 256*v+1=257^((p+1).factorization 257)*(∏r∈U,r) := by
    rw [Nat.mul_assoc] at fac
    omega
  have res : (∏r∈U,r) ≡ 1 [MOD 256] := by
    have mod := ((show 257 ≡ 1 [MOD 256] by decide).pow ((p+1).factorization 257)).mul_right (∏r∈U,r)
    rw [←half,one_pow,one_mul] at mod
    exact mod.symm.trans (by change (256*v+1)%256=1%256; omega)
  have finite : ∀ V∈({19,31,1783}:Finset ℕ).powerset,
      (∏r∈V,r)%256=1 → (∏r∈V,r)=1 := by decide +kernel
  have one := finite U (Finset.mem_powerset.mpr sub) res
  exact mixed (by rwa [one,mul_one] at fac)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1 (base_facts)

theorem allocation {a t w : ℕ} (wp : 0<w) (ha : 24≤a) (res : a%16=8) (P : Finset ℕ)
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257)
    (core : ({3,5,7,19,31,223,1783}:Finset ℕ)⊆P)
    (E : (2^a+1)*(1+257^(2^(t+25)*w))*(∏p∈P,(p+1))=2^(a+1)*257^(2^(t+25)*w)*(∏p∈P,p)) :
    let e := 2^(t+25)*w
    let B := (2^a+1).primeFactors.erase 257
    let M := ((257^e+1).primeFactors.erase 2).filter (fun p : ℕ => 257∣p+1 ∧ ((p+1).primeFactors.filter (fun r => r≠2 ∧ r≠257 ∧ r∉({3,5,7,19,31,223,1783}:Finset ℕ))).Nonempty)
    let I := P.filter (fun p => 257∣p+1 ∧ ¬p∣2^a+1 ∧ ¬p∣257^e+1)
    let l := fun p : ℕ => (p+1).factorization 257
    ¬257∣a ∧ 8*(∑p∈B,l p)≤a ∧
    (∀p∈M, 2^(t+27)∣p-1) ∧
    (∀p∈I, ∃! q, q∈P ∧ p∣q+1) ∧
    (e-32*w≤3*(∑p∈B,l p) ∨ e-32*w≤3*(∑p∈M,l p) ∨ e-32*w≤3*(∑p∈I,l p)) := by
  intro e B M I l
  have hp (p : ℕ) (h : p∈P) := And.intro (pr p h).1 (pr p h).2.1
  obtain ⟨_,fromBin,_,_,_,_,_,_⟩ := facts hp (prime_dvd_prime_pow (by norm_num : Nat.Prime 257)) E
  obtain ⟨_,_,mod3,_,sq,source,used⟩ := base_facts hp E (core (by decide : 5∈({3,5,7,19,31,223,1783}:Finset ℕ))) (core (by decide : 19∈({3,5,7,19,31,223,1783}:Finset ℕ)))
  have valid (p : ℕ) (pp : p.Prime) (d : p∣2^a+1) (m : p%3=2) : p=257 := by
    by_contra ne
    have n2 : p≠2 := by
      rintro rfl
      have v : 2∣2^a := dvd_pow_self 2 (by omega)
      exact (by decide : ¬2∣1) ((Nat.dvd_add_iff_right v).mpr d)
    have pin := fromBin p pp n2 (by simpa using ne) d
    have no5 : p≠5 := by
      rintro rfl
      have fac : a=4*(a/4) := by omega
      have one : 2^a ≡ 1 [MOD 5] := by
        rw [fac,pow_mul]; simpa only [one_pow] using (show 2^4 ≡ 1 [MOD 5] by decide).pow (a/4)
      have dz := Nat.mod_eq_zero_of_dvd d
      change 2^a%5=1%5 at one
      omega
    have := mod3 p pin (by omega) no5
    omega
  obtain ⟨once,nd⟩ := binaryOnce res valid
  have budget := totalCharge pr E once
  change 1+(∑p∈P,l p)=e at budget
  let R := (257^e+1).primeFactors.erase 2
  let T := R.filter (fun p => p+1=2*257^(l p))
  have rinfo {p} (h : p∈R) : p.Prime ∧ 2<p ∧ p∣257^e+1 := by
    obtain ⟨n2,fac⟩ := Finset.mem_erase.mp h
    obtain ⟨pp,d,_⟩ := Nat.mem_primeFactors.mp fac
    exact ⟨pp,lt_of_le_of_ne pp.two_le (Ne.symm n2),d⟩
  have tinfo {p} (h : p∈T) := rinfo (Finset.mem_filter.mp h).1
  have pure := (totalPure wp l (T:=T) (fun _ h => ⟨(tinfo h).1,(tinfo h).2.1⟩)
    (fun _ h => (tinfo h).2.2) (fun _ h => (Finset.mem_filter.mp h).2)).1
  have rb (p : ℕ) (pB : p∈B) : p.Prime ∧ p≠2 ∧ p∣2^a+1 := by
    obtain ⟨_,h⟩ := Finset.mem_erase.mp pB
    obtain ⟨pp,d,_⟩ := Nat.mem_primeFactors.mp h
    refine ⟨pp,?_,d⟩
    rintro rfl
    exact (by decide : ¬2∣1) ((Nat.dvd_add_iff_right (dvd_pow_self 2 (by omega : a≠0))).mpr d)
  have ml (p : ℕ) (pm : p∈M) : 2^(t+27)∣p-1 := by
    obtain ⟨r,c,_⟩ := Finset.mem_filter.mp pm
    exact chargedLevel (rinfo r).1 (rinfo r).2.1 (rinfo r).2.2 c
  have interior (p : ℕ) (pi : p∈I) : ∃! q, q∈P ∧ p∣q+1 := by
    obtain ⟨pP,_,nb,nf⟩ := Finset.mem_filter.mp pi
    have pp := (pr p pP).1
    have dv := (Finset.dvd_prod_of_mem (fun q : ℕ => q) pP).mul_left (2^(a+1)*257^e)
    rw [←E] at dv
    rcases pp.dvd_mul.mp dv with bad|some
    · rcases pp.dvd_mul.mp bad with b|f
      · exact (nb b).elim
      · exact (nf (by simpa only [Nat.add_comm 1] using f)).elim
    obtain ⟨q,qP,qd⟩ := (Prime.dvd_finsetProd_iff pp.prime _).mp some
    exact ⟨q,⟨qP,qd⟩,fun r hr => used r hr.1 q qP p pp (pr p pP).2.1 (pr p pP).2.2 hr.2 qd⟩
  refine ⟨nd,binaryCapacity a B rb (by omega),ml,interior,?_⟩
  let A := P.filter (fun p => 257∣p+1)
  have eqA : (∑p∈A,l p)=∑p∈P,l p := by
    apply Finset.sum_subset (Finset.filter_subset ..)
    intro p pP no
    exact Nat.factorization_eq_zero_of_not_dvd (fun z => no (Finset.mem_filter.mpr ⟨pP,z⟩))
  have cover : A⊆((T∪B)∪M)∪I := by
    intro p ph
    obtain ⟨pP,ch⟩ := Finset.mem_filter.mp ph
    obtain ⟨pp,n2,nz⟩ := pr p pP
    by_cases b : p∣2^a+1
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_erase.mpr
        ⟨nz,Nat.mem_primeFactors.mpr ⟨pp,b,Nat.succ_ne_zero _⟩⟩)))
    by_cases f : p∣257^e+1
    · have r : p∈R := Finset.mem_erase.mpr ⟨n2,Nat.mem_primeFactors.mpr ⟨pp,f,Nat.succ_ne_zero _⟩⟩
      by_cases pure : p+1=2*257^(l p)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨r,pure⟩)))
      have lv := chargedLevel pp (rinfo r).2.1 f ch
      have sz : 512∣p-1 := (show (2:ℕ)^9∣2^(t+25+2) from pow_dvd_pow 2 (by omega)).trans lv
      have high : 1783<p := by
        have large : (2:ℕ)^11≤p-1 := (Nat.pow_le_pow_right (by decide) (by omega : 11≤t+25+2)).trans
          (Nat.le_of_dvd (by have := (rinfo r).2.1; omega) lv)
        norm_num at large; omega
      obtain ⟨q,qP,nc,dq⟩ := mixedChild high sz pp pP (sq p pP) (source p pP)
        (fun s hs k kp k2 kz x y => used p pP s hs k kp k2 kz x y) core pure
      obtain ⟨qr,q2,qz⟩ := pr q qP
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨r,ch,q,Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨qr,dq,Nat.succ_ne_zero _⟩,q2,qz,nc⟩⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨pP,ch,b,f⟩)
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f:=l) cover (fun _ _ _ => Nat.zero_le _)
  have bound (J K : Finset ℕ) : (∑p∈J∪K,l p) ≤ (∑p∈J,l p)+(∑p∈K,l p) := by
    have split := Finset.sum_union_inter (s₁:=J) (s₂:=K) (f:=l)
    omega
  have u1 := bound T B
  have u2 := bound (T∪B) M
  have u3 := bound ((T∪B)∪M) I
  omega

theorem mirror {e p : ℕ} (ep : 0<e) (pp : p.Prime) (big : 2<p) (d : p∣257^e+1)
    (ch : 257∣p+1) :
    let l := (p+1).factorization 257
    257^l∣(257^e+1)/p+1 ∧ 2*l<e := by
  intro l
  let c := (257^e+1)/p
  let g := 257^l
  have pos : 0<g := by dsimp [g]; positivity
  have lp : 0<l := (show Nat.Prime 257 by norm_num).factorization_pos_of_dvd (Nat.succ_ne_zero _) ch
  have gp : 257≤g := by
    calc 257 = 257^1 := by simp
         _ ≤ _ := Nat.pow_le_pow_right (by decide) lp
  have eq : p*c=257^e+1 := Nat.mul_div_cancel' d
  have gd : g∣p+1 := Nat.ordProj_dvd _ _
  have op := pp.odd_of_ne_two (by omega)
  have d2 : 2∣p+1 := by obtain ⟨j,jp⟩ := op; exact ⟨j+1,by omega⟩
  have cg : Nat.Coprime 2 g := (by decide : Nat.Coprime 2 257).pow_right l
  have small := Nat.le_of_dvd (Nat.succ_pos p) (cg.mul_dvd_of_dvd_of_dvd d2 gd)
  have cut : l≤e := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1<257)).mp
    have pd := Nat.le_of_dvd (Nat.succ_pos _) d
    change g≤257^e
    omega
  have gm : g∣257^e := pow_dvd_pow 257 cut
  have sum : (p+1)*c=257^e+(c+1) := by rw [Nat.add_mul,eq,one_mul]; omega
  have gc : g∣c+1 := (Nat.dvd_add_iff_right gm).mpr (sum ▸ gd.mul_right c)
  refine ⟨gc,?_⟩
  have sc := Nat.le_of_dvd (Nat.succ_pos _) gc
  have low : (2*g-1)*(g-1)≤p*c := Nat.mul_le_mul (by omega) (by omega)
  have h1 : 2*g-1+1=2*g := by omega
  have h2 : g-1+1=g := by omega
  have gr : g^2<257^e := by
    generalize ha : 2*g-1=x at h1 low
    generalize hb : g-1=y at h2 low
    rw [←h2] at h1 gp ⊢
    have xx : x=2*y+1 := by omega
    rw [xx,eq] at low
    have yl : 3≤y := by omega
    nlinarith only [low,gp,Nat.mul_le_mul_left y yl]
  apply (Nat.pow_lt_pow_iff_right (by decide : 1<257)).mp
  simpa only [Nat.mul_comm 2 l,pow_mul] using gr

theorem characterFactor (n : ℕ) : 0<n → ¬(n^8 ≡ 1 [MOD 257]) →
    ∃p : ℕ, p.Prime ∧ p∣n ∧ ¬(p^8 ≡ 1 [MOD 257]) := by
  induction n using Nat.recOnMul with
  | zero => omega
  | one => intro _ h; exact (h (by decide)).elim
  | prime p hp => exact fun _ h => ⟨p,hp,dvd_rfl,h⟩
  | mul a b ha hb =>
    intro pos bad
    have ap : 0<a := by by_contra h; simp [show a=0 by omega] at pos
    have bp : 0<b := by by_contra h; simp [show b=0 by omega] at pos
    by_cases small : a^8 ≡ 1 [MOD 257]
    · have nb : ¬(b^8 ≡ 1 [MOD 257]) := fun h => bad (by simpa [mul_pow] using small.mul h)
      obtain ⟨p,pp,d,h⟩ := hb bp nb
      exact ⟨p,pp,d.trans (dvd_mul_left _ _),h⟩
    · obtain ⟨p,pp,d,h⟩ := ha ap small
      exact ⟨p,pp,d.trans (dvd_mul_right _ _),h⟩

theorem unchargedSeed (b : ℕ) (bp : 0<b) :
    ∃p : ℕ, p.Prime ∧ p≠2 ∧ p∣257^b+1 ∧ ¬(p^8 ≡ 1 [MOD 257]) ∧ ¬257∣p+1 := by
  let N := (257^b+1)/2
  have a : 257^b ≡ 1 [MOD 4] := by simpa only [one_pow] using (show 257 ≡ 1 [MOD 4] by decide).pow b
  change 257^b%4=1%4 at a
  have eq : 2*N=257^b+1 := by dsimp [N]; omega
  have nd : ¬2∣N := by omega
  have z : 257∣257^b := dvd_pow_self _ bp.ne'
  have m : N ≡ 129 [MOD 257] := by
    have d := Nat.mod_eq_zero_of_dvd z
    change N%257=129%257
    omega
  have bad : ¬(N^8 ≡ 1 [MOD 257]) := fun h =>
    (by decide : ¬(129^8 ≡ 1 [MOD 257])) ((m.pow 8).symm.trans h)
  obtain ⟨p,pp,d,ne⟩ := characterFactor N (by omega) bad
  refine ⟨p,pp,fun p2 => nd (p2 ▸ d),eq ▸ d.mul_left 2,ne,?_⟩
  intro ch
  have small := Nat.mod_lt p (by decide : 0<257)
  have r : p ≡ 256 [MOD 257] := by change p%257=256%257; omega
  exact ne ((r.pow 8).trans (by decide : 256^8 ≡ 1 [MOD 257]))

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1 (base_facts)

theorem seedAnchor {a t w : ℕ} (hw : Odd w) (P : Finset ℕ)
    (pr : ∀p∈P,p.Prime ∧ p≠2 ∧ p≠257) (hc : ({3,5,7,19,31,223,1783}:Finset ℕ)⊆P)
    (E : (2^a+1)*(1+257^(2^(t+25)*w))*(∏p∈P,(p+1)) = 2^(a+1)*257^(2^(t+25)*w)*(∏p∈P,p)) :
    ∃p∈P, ∃q∈P, p∣257^(2^(t+25))+1 ∧ ¬(p^8 ≡ 1 [MOD 257]) ∧ ¬257∣p+1 ∧ q∉({3,5,7,19,31,223,1783}:Finset ℕ) ∧ q∣p+1 := by
  let b := 2^(t+25)
  have bp : 0<b := by dsimp [b]; positivity
  obtain ⟨p,pp,n2,ds,bad,unch⟩ := unchargedSeed b bp
  have big : 2<p := lt_of_le_of_ne pp.two_le (Ne.symm n2)
  have nz : p≠257 := by
    rintro rfl
    exact (by decide : ¬257∣1) ((Nat.dvd_add_iff_right (dvd_pow_self 257 bp.ne')).mpr ds)
  have d : p∣257^(2^(t+25)*w)+1 := ds.trans (by
    simpa only [one_pow,←pow_mul,b] using hw.nat_add_dvd_pow_add_pow (257^b) 1)
  have hp (p : ℕ) (h : p∈P) := And.intro (pr p h).1 (pr p h).2.1
  obtain ⟨_,_,_,_,_,_,ff,_⟩ := facts hp (prime_dvd_prime_pow (by norm_num : Nat.Prime 257)) E
  have pP := ff p pp n2 (by simpa using nz) (by simpa only [Nat.add_comm 1] using d)
  obtain ⟨_,_,_,_,sq,source,used⟩ := base_facts hp E (hc (by decide : 5∈({3,5,7,19,31,223,1783}:Finset ℕ))) (hc (by decide : 19∈({3,5,7,19,31,223,1783}:Finset ℕ)))
  have lv := seedLevel pp big d
  have cut : 512∣p-1 := (show (2:ℕ)^9∣2^(t+25+1) from pow_dvd_pow 2 (by omega)).trans lv
  have large : (2:ℕ)^11≤p-1 := (Nat.pow_le_pow_right (by decide) (by omega : 11≤t+25+1)).trans
    (Nat.le_of_dvd (by omega) lv)
  norm_num at large
  have mix : p+1≠2*257^((p+1).factorization 257) := by
    rw [Nat.factorization_eq_zero_of_not_dvd unch]; simp; omega
  obtain ⟨q,qP,newq,dq⟩ := mixedChild (by omega) cut pp pP (sq p pP) (source p pP)
    (fun s hs k kp k2 kz x y => used p pP s hs k kp k2 kz x y) hc mix
  exact ⟨p,pP,q,qP,ds,bad,unch,newq,dq⟩

end Fermat257

/-- Extract the exact power of two once the first 25 factors are known. -/
theorem exponentShape {e : ℕ} (ep : 0<e) (ed : 2^25∣e) :
    ∃ t w : ℕ, 0<w ∧ Odd w ∧ e=2^(t+25)*w := by
  obtain ⟨h,w,wo,ee⟩ := Nat.exists_eq_pow_mul_and_not_dvd ep.ne' 2 (by decide)
  have wp : 0<w := Nat.pos_of_ne_zero (fun z => wo (z ▸ dvd_zero 2))
  have ow : Odd w := Nat.not_even_iff_odd.mp (fun even => wo (even_iff_two_dvd.mp even))
  have cop := (Nat.prime_two.coprime_iff_not_dvd.mpr wo).pow_left 25
  rw [ee] at ed
  have hd : 2^25∣2^h := cop.dvd_of_dvd_mul_right ed
  have hl : 25≤h := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (Nat.le_of_dvd (by positivity) hd)
  exact ⟨h-25,w,wp,ow,by rwa [show h-25+25=h by omega]⟩

/-- The binary seed supplies a large share of the factors of 257. -/
def H1 : Prop := ∃ A : ℕ, ∀ a t w : ℕ, ∀ P : Finset ℕ,
  let e := 2^(t+25)*w
  let l := fun p : ℕ => (p+1).factorization 257
  let B := (2^a+1).primeFactors.erase 257
  Odd w → a%16=8 → 24≤a → ¬257∣a →
  (∀r∈({163,173,191,193,211,223,227,229}:Finset ℕ), a%(16*r)≠8*r) →
  ({3,5,7,19,31,223,1783}:Finset ℕ)⊆P →
  (∀p∈P, p.Prime ∧ p≠2 ∧ p≠257 ∧ (p∈({3,5,7,19,31,223,1783}:Finset ℕ) ∨ 651≤p)) →
  (2^a+1)*(1+257^e)*(∏p∈P,(p+1)) = 2^(a+1)*257^e*(∏p∈P,p) →
  (∃p∈P, ∃q∈P, p∣257^(2^(t+25))+1 ∧ ¬(p^8 ≡ 1 [MOD 257]) ∧ ¬257∣p+1 ∧ q∉({3,5,7,19,31,223,1783}:Finset ℕ) ∧ q∣p+1) →
  8*(∑p∈B,l p)≤a →
  e-32*w≤3*(∑p∈B,l p) → a≤A

/-- Mixed roots of the 257 seed supply a large share of the factors of 257. -/
def H2 : Prop := ∃ A : ℕ, ∀ a t w : ℕ, ∀ P : Finset ℕ,
  let e := 2^(t+25)*w
  let l := fun p : ℕ => (p+1).factorization 257
  let M := ((257^e+1).primeFactors.erase 2).filter (fun p : ℕ => 257∣p+1 ∧ ((p+1).primeFactors.filter (fun r => r≠2 ∧ r≠257 ∧ r∉({3,5,7,19,31,223,1783}:Finset ℕ))).Nonempty)
  Odd w → a%16=8 → 24≤a → ¬257∣a →
  (∀r∈({163,173,191,193,211,223,227,229}:Finset ℕ), a%(16*r)≠8*r) →
  ({3,5,7,19,31,223,1783}:Finset ℕ)⊆P →
  (∀p∈P, p.Prime ∧ p≠2 ∧ p≠257 ∧ (p∈({3,5,7,19,31,223,1783}:Finset ℕ) ∨ 651≤p)) →
  (2^a+1)*(1+257^e)*(∏p∈P,(p+1)) = 2^(a+1)*257^e*(∏p∈P,p) →
  (∃p∈P, ∃q∈P, p∣257^(2^(t+25))+1 ∧ ¬(p^8 ≡ 1 [MOD 257]) ∧ ¬257∣p+1 ∧ q∉({3,5,7,19,31,223,1783}:Finset ℕ) ∧ q∣p+1) →
  (∀p∈M, 2^(t+27)∣p-1 ∧ 257^(l p)∣(257^e+1)/p+1 ∧ 2*l p<e) →
  e-32*w≤3*(∑p∈M,l p) → a≤A

/-- Internal prime successors supply a large share of the factors of 257. -/
def H3 : Prop := ∃ A : ℕ, ∀ a t w : ℕ, ∀ P : Finset ℕ,
  let e := 2^(t+25)*w
  let l := fun p : ℕ => (p+1).factorization 257
  let I := P.filter (fun p => 257∣p+1 ∧ ¬p∣2^a+1 ∧ ¬p∣257^e+1)
  Odd w → a%16=8 → 24≤a → ¬257∣a →
  (∀r∈({163,173,191,193,211,223,227,229}:Finset ℕ), a%(16*r)≠8*r) →
  ({3,5,7,19,31,223,1783}:Finset ℕ)⊆P →
  (∀p∈P, p.Prime ∧ p≠2 ∧ p≠257 ∧ (p∈({3,5,7,19,31,223,1783}:Finset ℕ) ∨ 651≤p)) →
  (2^a+1)*(1+257^e)*(∏p∈P,(p+1)) = 2^(a+1)*257^e*(∏p∈P,p) →
  (∃p∈P, ∃q∈P, p∣257^(2^(t+25))+1 ∧ ¬(p^8 ≡ 1 [MOD 257]) ∧ ¬257∣p+1 ∧ q∉({3,5,7,19,31,223,1783}:Finset ℕ) ∧ q∣p+1) →
  (∀p∈I, ∃! q, q∈P ∧ p∣q+1) →
  e-32*w≤3*(∑p∈I,l p) → a≤A

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

set_option maxHeartbeats 480000 in
set_option maxRecDepth 4096 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2.H4 := by
  rintro ⟨A,uA⟩ ⟨B,uB⟩ ⟨C,uC⟩
  refine ⟨max A (max B C),?_⟩
  intro n hn hu he32 ha16 ha24 h3N h5N h7N hn13 h19N h31N hn37 hn61 hn127 hn151 h223N h1783N gap residues ediv
  let a := padicValNat 2 n
  let e := n.factorization 257
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({257} : Finset ℕ))
  have hn0 := hn.2.ne'
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨h257N, hs⟩ := simple_of_unique_repeated hn0 hu
  have h257P := Nat.mem_primeFactors.mpr ⟨hz, h257N, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn h257P (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  have mem {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq257 : q ≠ 257) (hqd : q ∣ n) :
      q ∈ P := by
    simp only [P, Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton]
    exact ⟨⟨hq2, Nat.mem_primeFactors.mpr ⟨hq, hqd, hn0⟩⟩, hq257⟩
  have h3P : 3 ∈ P := mem (by norm_num) (by decide) (by decide) h3N
  have h5P : 5 ∈ P := mem (by norm_num) (by decide) (by decide) h5N
  have h7P : 7 ∈ P := mem (by norm_num) (by decide) (by decide) h7N
  have h19P : 19 ∈ P := mem (by norm_num) (by decide) (by decide) h19N
  have h31P : 31 ∈ P := mem (by norm_num) (by decide) (by decide) h31N
  have h223P : 223 ∈ P := mem (by norm_num) (by decide) (by decide) h223N
  have h1783P : 1783 ∈ P := mem (by norm_num) (by decide) (by decide) h1783N
  have hfixed : ({3, 5, 7, 19, 31, 223, 1783} : Finset ℕ) ⊆ P := by
    simp [Finset.insert_subset_iff, h3P, h5P, h7P, h19P, h31P, h223P, h1783P]
  have ep : 0<e := hz.factorization_pos_of_dvd hn0 h257N
  obtain ⟨t,w,wp,ow,et⟩ := exponentShape ep ediv
  change (2^a+1)*(1+257^e)*(∏p∈P,(p+1)) = 2^(a+1)*257^e*(∏p∈P,p) at E
  rw [et] at E
  have pr (p : ℕ) (ph : p∈P) : p.Prime ∧ p≠2 ∧ p≠257 :=
    ⟨(hP p ph).1,(hP p ph).2, by simpa using (Finset.mem_filter.mp ph).2⟩
  have full (p : ℕ) (ph : p∈P) : p.Prime ∧ p≠2 ∧ p≠257 ∧ (p∈({3,5,7,19,31,223,1783}:Finset ℕ) ∨ 651≤p) := by
    obtain ⟨pp,n2,nz⟩ := pr p ph
    refine ⟨pp,n2,nz,?_⟩
    by_cases c : p∈({3,5,7,19,31,223,1783}:Finset ℕ)
    · exact Or.inl c
    · exact Or.inr (gap p pp n2 nz (Nat.dvd_of_mem_primeFactors (Finset.mem_of_mem_erase (Finset.mem_filter.mp ph).1)) c)
  obtain ⟨nd,cap,levels,interior,cases⟩ := Fermat257.allocation wp ha24 ha16 P pr hfixed E
  have anchor := Fermat257.seedAnchor ow P pr hfixed E
  rcases cases with hb|hm|hi
  · exact (uA a t w P ow ha16 ha24 nd residues hfixed full E anchor cap hb).trans (le_max_left _ _)
  · apply (show B ≤ max A (max B C) from (le_max_left ..).trans (le_max_right ..)).trans'
    apply uB a t w P ow ha16 ha24 nd residues hfixed full E anchor _ hm
    intro p pm
    obtain ⟨root,ch,_⟩ := Finset.mem_filter.mp pm
    obtain ⟨n2,fac⟩ := Finset.mem_erase.mp root
    obtain ⟨pp,d,_⟩ := Nat.mem_primeFactors.mp fac
    exact ⟨levels p pm,Fermat257.mirror (by positivity) pp (lt_of_le_of_ne pp.two_le (Ne.symm n2)) d ch⟩
  · exact (uC a t w P ow ha16 ha24 nd residues hfixed full E anchor interior hi).trans
      ((le_max_right ..).trans (le_max_right ..))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R3_H2_R1_H1_R2_H4_R2
