import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1_H3_R1
import Mathlib

/-!
# Binary source for the two-core 17 branch

Every odd prime in the binary cofactor C=(2^a+1)/17 is simple, belongs to the class 1 modulo 24,
and cannot occur in any other unitary Euler factor. The full component is squarefree.
Every divisor d>1 of a/4 has a primitive witness p in C with 24d dividing p-1.
The arithmetic obstruction table rules out 59 further prime divisors of a/4.
In the endpoint branch an abundancy obstruction eliminates z=5 and forces q=5 and 7∣n.
One of 13, 19 and 31 is an ordinary component. The exponent of 41761 is divisible by 512;
its squarefree Euler component supplies isolated primitive primes for every odd-part divisor.
One such ordinary prime exceeds 100,000,000.
It remains to bound a top-order witness for the middle second cores and for the 41761 survivor.

The general squarefree binomial and cyclotomic arguments follow the OddFiveSeeds development
in the merged 5-core proof R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1.H1
(@xlh1551, @7fff-zip, note 255004). The modulo-289 calculation adapts the one-core 17 reduction
R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H4.R3.H1.R2.
-/
-- Credit: @dotneet
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1_H3_R1_H3_R1
/-- Bound a primitive prime in the binary component when the exceptional prime is 5 and the second core is 19, 79, or 157. -/
def H1 : Prop :=
  ∃B : ℕ, ∀n z q : ℕ,
    let a:=padicValNat 2 n
    let u:=a/4
    let C:=(2^a+1)/17
    Erdos1052.IsUnitaryPerfect n → (∀p,p∈({17,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n) →
    z.Prime → z≠17 → n.factorization 3=1 → a%8=4 → n.primeFactors.card%2=1 →
    q∈n.primeFactors → q%9=5 → n.factorization q=1 →
    (∀p∈n.primeFactors,p%3=2 → n.factorization p%2=1 → p=q) →
    padicValNat 2 (n.factorization 17)=2 → z∈({19,79,157}:Finset ℕ) → q=5 →
    ((if z=5 then 10 else if z=19 ∨ z=79 then 8 else if z=157 then 4 else 3)≤padicValNat 2 (n.factorization z)) →
    (∀d∈([3,5,7,9,11,13,15,17,19,21,23,25,29,31,35,41,49,59,61,67,71,79,83,97,103,109,111,113,129,139,151,157,159,163,179,181,197,215,219,223,227,233,259,265,271,277,293,313,331,367,401,409,421,439,449,467,547,607,643,653,659,673,691,727,733,757,769,773,797,811,823,839,853,857,877,907,911,967,1033,1087,1093,1103,1231,1249,1259,1279,1297,1303,1319,1327,1361,1423,1429,1433,1453,1459,1499,1531,1567,1721,1783,1831,1867,1889,1987]:List ℕ), ¬d∣u) → Squarefree (2^a+1) → a.Coprime (2^a+1) →
    (∀p∈C.primeFactors,p≠q ∧ p≠z ∧ p%24=1 ∧ n.factorization p=1 ∧
      ∀r∈n.primeFactors,r≠2 → ¬p∣r^(n.factorization r)+1) →
    (∀d,d∣u → 1<d → ∃p∈C.primeFactors,orderOf (2:ZMod p)=8*d ∧ 24*d∣p-1) →
    1<u → ∃p∈C.primeFactors,orderOf (2:ZMod p)=8*u ∧ 6*a<p ∧ p≤B

/-- Bound a primitive prime in the binary component in the remaining two possible cores. -/
def H2 : Prop :=
  ∃B : ℕ, ∀n : ℕ,
    let a:=padicValNat 2 n
    let u:=a/4
    let C:=(2^a+1)/17
    let P:=(((n.primeFactors.erase 2).erase 17).erase 41761)
    let v:=n.factorization
    Erdos1052.IsUnitaryPerfect n →
    (∀p,p∈({17,41761}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n) →
    v 3=1 → a%8=4 → n.primeFactors.card%2=1 →
    5∈n.primeFactors → v 5=1 →
    (∀p∈n.primeFactors,p%3=2 → v p%2=1 → p=5) →
    padicValNat 2 (v 17)=2 → 3≤padicValNat 2 (v 41761) →
    (∀d∈([3,5,7,9,11,13,15,17,19,21,23,25,29,31,35,41,49,59,61,67,71,79,83,97,103,109,111,113,129,139,151,157,159,163,179,181,197,215,219,223,227,233,259,265,271,277,293,313,331,367,401,409,421,439,449,467,547,607,643,653,659,673,691,727,733,757,769,773,797,811,823,839,853,857,877,907,911,967,1033,1087,1093,1103,1231,1249,1259,1279,1297,1303,1319,1327,1361,1423,1429,1433,1453,1459,1499,1531,1567,1721,1783,1831,1867,1889,1987]:List ℕ),¬d∣u) → Squarefree (2^a+1) → a.Coprime (2^a+1) →
    (∀p∈C.primeFactors,p≠5 ∧ p≠41761 ∧ p%24=1 ∧ v p=1 ∧
      ∀r∈n.primeFactors,r≠2 → ¬p∣r^(v r)+1) →
    (∀d,d∣u → 1<d → ∃p∈C.primeFactors,orderOf (2:ZMod p)=8*d ∧ 24*d∣p-1) →
    (7∈P ∧ (13∈P ∨ 19∈P ∨ 31∈P) ∧ (
      let f := v 41761
      let t := padicValNat 2 f
      let u := f/2^t
      512∣f ∧ t∉([2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 17, 19, 22, 25, 28] : List ℕ) ∧
      Squarefree (41761^f+1) ∧ u.Coprime (41761^f+1) ∧
      (∀d, d∣u → ∃p∈P, p%3=1 ∧ orderOf (41761:ZMod p)=2^(t+1)*d ∧
        Nat.lcm 3 (2^(t+1)*d)∣p-1 ∧ p∣41761^f+1 ∧
        ∀r∈n.primeFactors,r≠41761 → ¬p∣r^(v r)+1) ∧
      (∃p∈P, 100000000<p ∧ p%3=1 ∧ orderOf (41761:ZMod p)=2^(t+1) ∧
        p∣41761^(2^t)+1 ∧ ∀r∈n.primeFactors,r≠41761 → ¬p∣r^(v r)+1)) ∧
    (∀c∈P,c%8≠1 → ∃r∈P,c∣r+1 ∧ 2*c≤r+1 ∧ (5≤c → r%6=1) ∧ ∀v∈P,c∣v+1 → v=r) ∧
    (∀c∈P,∃w∈P,w%24=1 ∧ (∀v∈P,¬w∣v+1) ∧
      (w∣2^a+1 ∨ w∣17^(v 17)+1 ∨ w∣41761^(v 41761)+1) ∧
      Relation.ReflTransGen (fun i j:ℕ => j∈P ∧ i<j ∧ i∣j+1) c w)) → 1<u →
    ∃p∈C.primeFactors,orderOf (2:ZMod p)=8*u ∧ 6*a<p ∧ p≤B

/-- Rule out the 5-core endpoint and characterize the ordinary supplier forest. -/
def H3 : Prop :=
  ∀n z q : ℕ, let a:=padicValNat 2 n
    let P:=(((n.primeFactors.erase 2).erase 17).erase 41761)
    Erdos1052.IsUnitaryPerfect n → a%8=4 → 1<a/4 →
    (∀p,p∈({17,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → z.Prime → z≠17 →
    q∈n.primeFactors → q%9=5 → n.factorization q=1 →
    (∀p∈n.primeFactors,p%3=2 → n.factorization p%2=1 → p=q) →
    padicValNat 2 (n.factorization 17)=2 → (z=5 ∨ z=41761) →
    (z=5 → 4≤padicValNat 2 (n.factorization z)) →
    (z=41761 → 4∣n.factorization z) →
    z=41761 ∧ q=5 ∧ (7∈P ∧ (13∈P ∨ 19∈P ∨ 31∈P) ∧ (
      let f := n.factorization 41761
      let t := padicValNat 2 f
      let u := f/2^t
      512∣f ∧ t∉([2, 3, 4, 5, 6, 7, 8, 10, 11, 13, 14, 15, 17, 19, 22, 25, 28] : List ℕ) ∧
      Squarefree (41761^f+1) ∧ u.Coprime (41761^f+1) ∧
      (∀d, d∣u → ∃p∈P, p%3=1 ∧ orderOf (41761:ZMod p)=2^(t+1)*d ∧
        Nat.lcm 3 (2^(t+1)*d)∣p-1 ∧ p∣41761^f+1 ∧
        ∀r∈n.primeFactors,r≠41761 → ¬p∣r^(n.factorization r)+1) ∧
      (∃p∈P, 100000000<p ∧ p%3=1 ∧ orderOf (41761:ZMod p)=2^(t+1) ∧
        p∣41761^(2^t)+1 ∧ ∀r∈n.primeFactors,r≠41761 → ¬p∣r^(n.factorization r)+1)) ∧
    (∀c∈P,c%8≠1 → ∃r∈P,c∣r+1 ∧ 2*c≤r+1 ∧ (5≤c → r%6=1) ∧ ∀v∈P,c∣v+1 → v=r) ∧
    (∀c∈P,∃w∈P,w%24=1 ∧ (∀v∈P,¬w∣v+1) ∧
      (w∣2^a+1 ∨ w∣17^(n.factorization 17)+1 ∨ w∣41761^(n.factorization 41761)+1) ∧
      Relation.ReflTransGen (fun i j:ℕ => j∈P ∧ i<j ∧ i∣j+1) c w))

open Polynomial
private lemma mod_three_prod : ∀ l : List ℕ, (∀ p ∈ l, p % 3 = 1) → l.prod % 3 = 1
  | [], _ => by simp
  | p :: l, h => by
    have hp := h p (by simp)
    have hl := mod_three_prod l (fun q hq => h q (by simp [hq]))
    rw [List.prod_cons, Nat.mul_mod, hp, hl]

private lemma prime_two_mod_three {n : ℕ} (hn : n % 3 = 2) :
    ∃ r, r.Prime ∧ r ∣ n ∧ r % 3 = 2 := by
  by_contra! hcon
  have hn0 : n ≠ 0 := by omega
  have key := mod_three_prod n.primeFactorsList (fun p hp => by
    have hpp := Nat.prime_of_mem_primeFactorsList hp
    have hd := Nat.dvd_of_mem_primeFactorsList hp
    have h2 := hcon p hpp hd
    have h0 : p % 3 ≠ 0 := by
      intro h0
      have : 3 ∣ n := (Nat.dvd_of_mod_eq_zero h0).trans hd
      omega
    omega)
  rw [Nat.prod_primeFactorsList hn0] at key
  omega


open Finset
open scoped Classical
private theorem bin_seed {n a : ℕ} (upn : Erdos1052.IsUnitaryPerfect n)
    (nval : padicValNat 2 n=a) (a4 : a%8=4) : 2^a+1 ∣ n := by
  have fac : n.factorization 2=a := (Nat.factorization_def n Nat.prime_two).trans nval
  have two : 2∣n := (Nat.prime_two.dvd_iff_one_le_factorization upn.2.ne').mpr (by omega)
  have b : 2^a+1 ∣ 2*n := by
    rw [←OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul upn,←fac,Nat.add_comm _ 1]
    exact dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two,upn.2.ne'⟩)
  have par := dvd_pow_self 2 (by omega : a≠0)
  exact (Nat.odd_iff.mpr (by omega) : Odd (2^a+1)).coprime_two_right.dvd_of_dvd_mul_left b

private theorem binary_core_excluded {a z : ℕ} (a4 : a%8=4)
    (zs : z∈({5,19,79,157,41761}:Finset ℕ)) : ¬z∣2^a+1 := by
  have h4 : 4∣a := by omega
  obtain ⟨t,ht⟩ := h4
  have zodd : Odd z := by
    simp only [mem_insert,mem_singleton] at zs
    rcases zs with rfl|rfl|rfl|rfl|rfl <;> decide
  -- For each possible second core, 2⁴ has odd multiplicative order.
  have cert : ∃ k, Odd k ∧ 16^k ≡ 1 [MOD z] := by
    simp only [mem_insert,mem_singleton] at zs
    rcases zs with rfl|rfl|rfl|rfl|rfl
    · exact ⟨1,by decide,by decide⟩
    · exact ⟨9,by decide,by decide⟩
    · exact ⟨39,by decide,by decide⟩
    · exact ⟨13,by decide,by decide⟩
    · exact ⟨1305,by decide,by decide +kernel⟩
  obtain ⟨k,ko,hk⟩ := cert
  have zp : z.Prime := by
    simp only [mem_insert,mem_singleton] at zs
    rcases zs with rfl|rfl|rfl|rfl|rfl <;> norm_num
  let _ : Fact z.Prime := ⟨zp⟩
  intro div
  have eq : (16:ZMod z)^t = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff (2^a+1) z).mpr div
    rw [ht,pow_mul] at hz
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have f : (16:ZMod z)^k=1 := by
    exact_mod_cast (ZMod.natCast_eq_natCast_iff ..).mpr hk
  have := calc (1:ZMod z) = ((16:ZMod z)^k)^t := by simp [f]
               _ = ((16:ZMod z)^t)^k := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
               _ = -1 := by rw [eq,ko.neg_one_pow]
  have ztwo : z∣2 := (ZMod.natCast_eq_zero_iff 2 z).mp (by push_cast; linear_combination this)
  have ze := (Nat.prime_dvd_prime_iff_eq zp Nat.prime_two).mp ztwo
  exact (by decide : ¬Odd 2) (ze ▸ zodd)

private theorem seventeen_once {a : ℕ} (a4 : a%8=4) (not17 : ¬17∣a) :
    17∣2^a+1 ∧ ¬289∣2^a+1 := by
  have dvd (m period : ℕ) (hf : 2^period ≡ 1 [MOD m]) :
      (2^a+1)%m=(2^(a%period)+1)%m := by
    have per := hf.pow (a/period)
    have modpow : 2^a ≡ 2^(a%period) [MOD m] := by
      calc 2^a = 2^(period*(a/period)+a%period) := by rw [Nat.div_add_mod]
           _ = (2^period)^(a/period)*2^(a%period) := by rw [pow_add,pow_mul]
           _ ≡ 1^(a/period)*2^(a%period) [MOD m] := per.mul_right _
           _ = _ := by simp
    exact modpow.add_right 1
  constructor
  · apply Nat.dvd_of_mod_eq_zero
    rw [dvd 17 8 (by decide),a4]
    decide
  · intro h
    have val := Nat.mod_eq_zero_of_dvd h
    rw [dvd 289 136 (by decide +kernel)] at val
    have tab : ∀ i : Fin 136,(2^i.val+1)%289=0 → i.val%17=0 := by decide +kernel
    specialize tab ⟨a%136,by omega⟩ val
    change a%136%17=0 at tab
    omega

private theorem binary_squarefree {n z a : ℕ} (seed : 2^a+1∣n)
    (rep : ∀ p, p∈({17,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (a4 : a%8=4) (nz : ¬z∣2^a+1) (n289 : ¬289∣2^a+1) : Squarefree (2^a+1) := by
  refine Nat.squarefree_iff_prime_squarefree.mpr ?_
  intro p pp sq
  have pd := (dvd_mul_right p p).trans sq
  have even := dvd_pow_self 2 (by omega : a≠0)
  have p2 : p≠2 := by rintro rfl; omega
  have mem := (rep p).mpr ⟨pp,p2,by simpa only [pow_two] using sq.trans seed⟩
  simp only [mem_insert,mem_singleton] at mem
  rcases mem with rfl|rfl
  · exact n289 sq
  · exact nz pd

private theorem no_exceptional {n z q a : ℕ} (seed : 2^a+1∣n)
    (upn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p∈({17,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (unique : ∀ p∈n.primeFactors,p%3=2 → n.factorization p%2=1 → p=q)
    (qcls : q%9=5) (a4 : a%8=4)
    (nz : ¬z∣2^a+1) (d17 : 17∣2^a+1) (sq : Squarefree (2^a+1)) :
    ∀p, p.Prime → p∣(2^a+1)/17 → p≠q ∧ p%3=1 ∧ n.factorization p=1 := by
  let C := (2^a+1)/17
  have fac : 17*C=2^a+1 := Nat.mul_div_cancel' d17
  have cop : Nat.Coprime 17 C := Nat.coprime_of_dvd (fun r rp dr dc =>
    (Nat.squarefree_iff_prime_squarefree.mp sq r rp) (fac ▸ Nat.mul_dvd_mul dr dc))
  have oddC : Odd C := by
    have two := dvd_pow_self 2 (by omega : a≠0)
    apply (Nat.odd_iff.mpr (by omega) : Odd (2^a+1)).of_dvd_nat
    rw [←fac]; exact dvd_mul_left ..
  have c3 : C%3=1 := by
    have ae : Even a := (even_iff_two_dvd.mpr (by omega))
    obtain ⟨k,hk⟩ := ae
    have fm : (2^a+1)%3=2 := by
      rw [hk,←two_mul,pow_mul,Nat.add_mod,Nat.pow_mod]
      norm_num
    have E := congrArg (·%3) fac
    change (17*C)%3=(2^a+1)%3 at E
    rw [Nat.mul_mod,fm] at E
    omega
  have simple (p : ℕ) (pp : p.Prime) (dc : p∣C) : n.factorization p=1 := by
    have pf : p∣2^a+1 := by rw [←fac]; exact dc.trans (dvd_mul_left ..)
    have pn := pf.trans seed
    have p2 : p≠2 := by rintro rfl; have rem := Nat.odd_iff.mp oddC; omega
    have p17 : p≠17 := by rintro rfl; exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1<17) (dvd_refl _) dc cop
    have props := pp.factorization_pos_of_dvd upn.2.ne' pn
    by_contra! ne
    have high : 2≤n.factorization p := by omega
    have ins := (rep p).mpr ⟨pp,p2,(pp.pow_dvd_iff_le_factorization upn.2.ne').mpr high⟩
    simp only [mem_insert,mem_singleton] at ins
    rcases ins with e|rfl
    · exact p17 e
    · exact nz pf
  have uniq (p : ℕ) (pp : p.Prime) (pd : p∣C) (pm : p%3=2) : p=q := by
    apply unique p _ pm (by simp [simple p pp pd])
    exact Nat.mem_primeFactors.mpr ⟨pp,(pd.trans (dvd_mul_left C 17)).trans (fac ▸ seed),upn.2.ne'⟩
  have sqC : Squarefree C := sq.squarefree_of_dvd (by rw [←fac]; exact dvd_mul_left ..)
  have modone : ∀ p, p.Prime → p∣C → p%3=1 := by
    intro p pp pd
    by_contra! bad
    have p3 : p%3≠0 := by intro s; have d := (Nat.dvd_of_mod_eq_zero s).trans pd; omega
    have pc : p%3=2 := by omega
    obtain ⟨u,hu⟩ := pd
    have u3 : u%3=2 := by rw [hu,Nat.mul_mod,pc] at c3; omega
    obtain ⟨r,rp,ru,rc⟩ := prime_two_mod_three u3
    have rd : r∣C := by rw [hu]; exact ru.trans (dvd_mul_left ..)
    have pe := uniq p pp ⟨u,hu⟩ pc
    have re := uniq r rp rd rc
    have eq := re.trans pe.symm
    have pdU : p∣u := eq ▸ ru
    exact Nat.squarefree_iff_prime_squarefree.mp sqC p pp (hu ▸ Nat.mul_dvd_mul_left p pdU)
  intro p pp pd
  have h1 := modone p pp pd
  exact ⟨fun e => by subst p; omega,h1,simple p pp pd⟩

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (exists_quot_mod)
private theorem frobenius {p : ℕ} (hp : p.Prime) (x : ZMod p) : x^p=x := by
  let _ : Fact p.Prime := ⟨hp⟩
  by_cases h : x=0
  · simp [h,hp.ne_zero]
  have u := pow_card_eq_one (x:=Units.mk0 x h)
  have hh := congrArg (fun v : (ZMod p)ˣ => (v : ZMod p)) u
  have flt : x^(p-1)=1 := by simpa [ZMod.card_units_eq_totient,Nat.totient_prime hp] using hh
  calc x^p = x^((p-1)+1) := by rw [Nat.sub_add_cancel hp.one_lt.le]
       _ = x := by rw [pow_succ,flt,one_mul]

/-- An odd exponent is coprime to a squarefree binomial seed. -/
theorem exponent_coprime {b u : ℕ} (odd : Odd u) (sq : Squarefree (b^u+1)) :
    u.Coprime (b^u+1) := by
  apply Nat.coprime_of_dvd
  intro p pp pu ps
  have po := odd.of_dvd_nat pu
  obtain ⟨k,hk⟩ := pu
  let A := b^k
  have he : b^u=A^p := by dsimp [A]; rw [hk,Nat.mul_comm p k,pow_mul]
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr ps
  rw [he] at hz
  push_cast at hz
  rw [frobenius pp] at hz
  have pa : p ∣ A+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact hz)
  obtain ⟨Q,H,M⟩ := exists_quot_mod (z:=A) po
  have MM : Q ≡ p [MOD p] := Nat.ModEq.of_dvd pa M
  have pq : p ∣ Q := Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using MM)
  apply Nat.squarefree_iff_prime_squarefree.mp sq p pp
  rw [he,Nat.add_comm (A^p) 1,H]
  exact Nat.mul_dvd_mul pa pq

theorem odd_prime_factor {x : ℕ} (large : 2< x) (sq : Squarefree x) :
    ∃ p : ℕ, p.Prime ∧ p≠2 ∧ p∣x := by
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd x with ⟨k,hk⟩|⟨p,pp,px,po⟩
  · have k2 : 2≤ k := by
      by_contra! small
      interval_cases k <;> simp_all
    exact (Nat.squarefree_iff_prime_squarefree.mp sq 2 Nat.prime_two
      (hk ▸ (show 2^2∣2^k from pow_dvd_pow 2 k2))).elim
  · exact ⟨p,pp,fun eq => by subst p; exact (by decide : ¬Odd 2) po,px⟩

theorem odd_divisor_seed {b u d : ℕ} (hu : Odd u) (hd : d ∣ u) :
    b^d+1 ∣ b^u+1 := by
  obtain ⟨k,hk⟩ := hd
  have ok := hu.of_dvd_nat (show k∣u from ⟨d,hk.trans (Nat.mul_comm _ _)⟩)
  have h := ok.nat_add_dvd_pow_add_pow (b^d) 1
  rwa [one_pow,← pow_mul,← hk] at h

/-- Both seed integers are coprime to their own exponents and to one another. -/
theorem eval_divides_plus {b d : ℕ} (hb : 4≤ b) (hd : 0< d) (F : ℤ[X])
    (hf : (X^d-1)*F ∣ X^(2*d)-1) : (F.eval (b:ℤ)).natAbs ∣ b^d+1 := by
  have div := eval_dvd (x:=(b:ℤ)) hf
  simp only [eval_mul,eval_sub,eval_pow,eval_X,eval_one] at div
  have ident : (b:ℤ)^(2*d)-1 = ((b:ℤ)^d-1)*((b:ℤ)^d+1) := by
    rw [Nat.mul_comm 2 d,pow_mul]; ring
  rw [ident] at div
  have gt : 1 < (b:ℤ)^d := one_lt_pow₀ (by exact_mod_cast (show 1< b by omega)) hd.ne'
  have dvdZ := (mul_dvd_mul_iff_left (sub_ne_zero.mpr gt.ne')).mp div
  have dvdAbs := Int.natAbs_dvd_natAbs.mpr dvdZ
  simpa only [←Nat.cast_pow,← Nat.cast_one (R:=ℤ),←Nat.cast_add,Int.natAbs_natCast] using dvdAbs

theorem root_of_eval_prime {b p : ℕ} (F : ℤ[X]) (hp : p∣(F.eval (b:ℤ)).natAbs) :
    (F.map (Int.castRingHom (ZMod p))).IsRoot (b:ZMod p) := by
  have div : (p:ℤ)∣F.eval (b:ℤ) := Int.natAbs_dvd_natAbs.mp (by simpa using hp)
  have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr div
  have ev := eval_intCast_map (Int.castRingHom (ZMod p)) F (b:ℤ)
  simpa [Polynomial.IsRoot] using ev.trans (show (Int.castRingHom (ZMod p)) (F.eval (b:ℤ))=0 from zero)

theorem cyclotomic_dvd_plus {b d : ℕ} (hb : 4 ≤ b) (hd : 0 < d) :
    ((cyclotomic (2*d) ℤ).eval (b:ℤ)).natAbs ∣ b^d+1 := by
  have proper : d ∈ (2*d).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨dvd_mul_left _ _,by omega⟩
  have hp := X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ proper
  exact eval_divides_plus hb hd _ hp

/-- A squarefree odd-exponent seed with base at least four supplies an odd
prime of exact order 2d for every d dividing the exponent. -/
theorem primitive_seeds {b u : ℕ} (hb : 4≤ b) (odd : Odd u) (sq : Squarefree (b^u+1)) :
    ∀ d : ℕ, d∣u → ∃ p : ℕ, p.Prime ∧ p≠2 ∧ p∣b^u+1 ∧ orderOf (b:ZMod p)=2*d := by
  intro d hd
  have uz : u≠0 := by have := Nat.odd_iff.mp odd; omega
  have dpos := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero uz)
  let F := (cyclotomic (2*d) ℤ).eval (b:ℤ)
  have large := sub_one_lt_natAbs_cyclotomic_eval (n:=2*d) (q:=b) (by omega) (by omega)
  have fs : F.natAbs ∣ b^u+1 := (cyclotomic_dvd_plus hb dpos).trans (odd_divisor_seed odd hd)
  obtain ⟨p,pp,p2,pf⟩ := odd_prime_factor (x:=F.natAbs) (by dsimp [F]; omega) (sq.squarefree_of_dvd fs)
  have ps := pf.trans fs
  have pn : ¬p∣2*d := by
    intro h
    rcases pp.dvd_mul.mp h with h|h
    · exact p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp h)
    · have c := exponent_coprime odd sq
      exact pp.not_dvd_one (c ▸ Nat.dvd_gcd (h.trans hd) ps)
  let _ : Fact p.Prime := ⟨pp⟩
  let _ : NeZero (((2*d:ℕ):ZMod p)) := ⟨fun eq => pn ((ZMod.natCast_eq_zero_iff _ _).mp eq)⟩
  have root : (cyclotomic (2*d) (ZMod p)).IsRoot (b:ZMod p) := by
    simpa only [map_cyclotomic_int] using root_of_eval_prime (cyclotomic (2*d) ℤ) pf
  exact ⟨p,pp,p2,ps,(isRoot_cyclotomic_iff.mp root).eq_orderOf.symm⟩


private theorem no_second_input {n a p r : ℕ} (upn : Erdos1052.IsUnitaryPerfect n)
    (aval : padicValNat 2 n=a) (a4 : a%8=4) (pp : p.Prime) (p2 : p≠2)
    (pf : p∣2^a+1) (one : n.factorization p=1) (hr : r∈n.primeFactors) (rne : r≠2) :
    ¬p∣r^(n.factorization r)+1 := by
  intro extra
  have fac : n.factorization 2=a := (Nat.factorization_def n Nat.prime_two).trans aval
  have d2 : 2∣n := (Nat.prime_two.dvd_iff_one_le_factorization upn.2.ne').mpr (by omega)
  have sub : ({2,r} : Finset ℕ) ⊆ n.primeFactors :=
    insert_subset (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,d2,upn.2.ne'⟩) (singleton_subset_iff.mpr hr)
  have square : p^2∣2*n := by
    rw [←OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul upn]
    apply dvd_trans _ (prod_dvd_prod_of_subset _ _ (fun i : ℕ => 1+i^(n.factorization i)) sub)
    simpa only [prod_insert (notMem_singleton.mpr rne.symm),prod_singleton,pow_two,Nat.add_comm 1,fac] using Nat.mul_dvd_mul pf extra
  have cp := ((Nat.coprime_primes pp Nat.prime_two).mpr p2).pow_left 2
  have bound := (pp.pow_dvd_iff_le_factorization upn.2.ne').mp (cp.dvd_of_dvd_mul_left square)
  omega

private theorem order8_dvd {p u : ℕ} (pp : p.Prime) (p2 : p≠2) (pd : p∣2^(4*u)+1) :
    8∣p-1 := by
  let _ : Fact p.Prime := ⟨pp⟩
  have hp : (2:ZMod p)≠0 := fun eq => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast eq)))
  let g := (2:ZMod p)^u
  have g4 : g^4 = -1 := by
    have h := (ZMod.natCast_eq_zero_iff (2^(4*u)+1) p).mpr pd
    push_cast at h
    rw [Nat.mul_comm 4 u,pow_mul] at h
    exact eq_neg_of_add_eq_zero_left h
  have gnot : g^(2^2)≠1 := by
    change g^4 ≠ 1
    rw [g4]
    intro eq
    apply hp
    linear_combination (-1:ZMod p)*eq
  have gfin : g^(2^(2+1))=1 := by
    change g^(4*2)=1
    rw [pow_mul,g4]; norm_num
  have go : orderOf g=8 := orderOf_eq_prime_pow gnot gfin
  exact go ▸ (orderOf_pow_dvd (x:=(2:ZMod p)) u).trans (ZMod.orderOf_dvd_card_sub_one hp)

private theorem lift_primitive {p d : ℕ} (ord : orderOf (16:ZMod p)=2*d) :
    orderOf (2:ZMod p)=8*d := by
  have lift {x : ZMod p} {k : ℕ} (hx : orderOf (x^2)=2*k) : orderOf x=4*k := by
    have dv := orderOf_pow_dvd (x:=x) 2
    rw [hx] at dv
    have two : 2∣orderOf x := (dvd_mul_right 2 k).trans dv
    have ord2 := orderOf_pow_of_dvd (x:=x) (by decide : (2:ℕ)≠0) two
    rw [hx] at ord2
    omega
  have first : orderOf (4:ZMod p)=4*d :=
    lift (x:=(4:ZMod p)) (by norm_num at *; exact ord)
  have second := lift (x:=(2:ZMod p)) (k:=2*d) (by
    have sq : (2:ZMod p)^2=4 := by norm_num
    rw [sq,first]; ring)
  omega

private theorem structure_of_binary {n z q a : ℕ}
    (upn : Erdos1052.IsUnitaryPerfect n) (aval : padicValNat 2 n=a)
    (rep : ∀ p, p∈({17,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (qres : q%9=5)
    (unique : ∀ p∈n.primeFactors,p%3=2 → n.factorization p%2=1 → p=q)
    (a4 : a%8=4) (not17 : ¬17∣a) (zs : z∈({5,19,79,157,41761}:Finset ℕ)) :
    Squarefree (2^a+1) ∧ a.Coprime (2^a+1) ∧
    (∀ p∈((2^a+1)/17).primeFactors,p≠q ∧ p≠z ∧ p%24=1 ∧ n.factorization p=1 ∧
       ∀r∈n.primeFactors,r≠2 → ¬p∣r^(n.factorization r)+1) ∧
    (∀ d, d∣a/4 → 1<d → ∃p∈((2^a+1)/17).primeFactors,
      orderOf (2:ZMod p)=8*d ∧ Nat.lcm 3 (8*d)∣p-1) := by
  let u := a/4
  let C := (2^a+1)/17
  have au : a=4*u := by dsimp [u]; omega
  have odd : Odd u := Nat.odd_iff.mpr (by dsimp [u]; omega)
  have evF : Even (2^a) := ⟨2^(a-1),by
    conv_lhs => rw [show a=(a-1)+1 by omega,pow_succ]
    ring⟩
  have twoF : Nat.Coprime 2 (2^a+1) := (show Odd (2^a+1) by rw [Nat.odd_iff]; obtain ⟨v,hv⟩ := evF; omega).coprime_two_left
  have seed := bin_seed upn aval a4
  have nz := binary_core_excluded a4 zs
  obtain ⟨dp,ns⟩ := seventeen_once a4 not17
  have fac : 17*C=2^a+1 := Nat.mul_div_cancel' dp
  have cpos : C≠0 := by intro hz; rw [hz,mul_zero] at fac; omega
  have cf : C∣2^a+1 := by rw [←fac]; exact dvd_mul_left ..
  have sq := binary_squarefree seed rep a4 nz ns
  have bf : 16^u+1=2^a+1 := by rw [au,pow_mul]; rfl
  have sq16 : Squarefree (16^u+1) := bf ▸ sq
  have uc := exponent_coprime odd sq16
  rw [bf] at uc
  have acp : a.Coprime (2^a+1) := by
    conv_lhs => rw [au]
    exact (twoF.mul_left twoF).mul_left uc
  have co := no_exceptional seed upn rep unique qres a4 nz dp sq
  have residue (p : ℕ) (mem : p∈C.primeFactors) :
      p≠q ∧ p≠z ∧ p%24=1 ∧ n.factorization p=1 ∧
      ∀r∈n.primeFactors,r≠2 → ¬p∣r^(n.factorization r)+1 := by
    obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp mem
    have pf := pd.trans cf
    have ne2 : p≠2 := by
      rintro rfl
      exact Nat.not_coprime_of_dvd_of_dvd (by decide : 1<2) (dvd_refl 2) pf twoF
    obtain ⟨nq,three,simple⟩ := co p pp pd
    have eight := order8_dvd (u:=u) pp ne2 (by simpa only [←au] using pf)
    have zne : p≠z := fun eq => nz (eq ▸ pf)
    have pos := pp.pos
    exact ⟨nq,zne,by omega,simple,fun r hr hn => no_second_input upn aval a4 pp ne2 pf simple hr hn⟩
  refine ⟨sq,acp,residue,?_⟩
  intro d du big
  obtain ⟨p,pp,p2,df,ord⟩ := primitive_seeds (b:=16) (by decide) odd sq16 d du
  push_cast at ord
  rw [bf] at df
  have inp : p∈C.primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨pp,?_,cpos⟩
    rw [←fac] at df
    refine (pp.dvd_mul.mp df).resolve_left ?_
    intro hp
    have eq := (Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 17)).mp hp
    subst p
    have dv := orderOf_dvd_of_pow_eq_one (show (16:ZMod 17)^2=1 by decide)
    rw [ord] at dv
    have le := Nat.le_of_dvd (by decide : 0<2) dv
    omega
  have o8 := lift_primitive ord
  have cls := (residue p inp).2.2.1
  have po := pp.pos
  let _ : Fact p.Prime := ⟨pp⟩
  have pn : (2:ZMod p)≠0 := fun h => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp
    ((ZMod.natCast_eq_zero_iff 2 p).mp (by exact_mod_cast h)))
  have div := ZMod.orderOf_dvd_card_sub_one pn
  rw [o8] at div
  exact ⟨p,inp,o8,Nat.lcm_dvd (by omega) div⟩


private theorem factors_one {x : ℕ} (h : ∀p∈x.primeFactors,p%24=1)
    (xn : x≠0) : x%24=1 := by
  have prod : ∀ l : List ℕ, (∀p∈l,p%24=1) → l.prod%24=1 := by
    intro l
    induction l with
    | nil => simp
    | cons p l ih =>
      intro hc
      have hp := hc p (by simp)
      have hl := ih (fun q hq => hc q (by simp [hq]))
      rw [List.prod_cons,Nat.mul_mod,hp,hl]
  have eq := prod x.primeFactorsList (fun p hp =>
    h p (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactorsList hp,Nat.dvd_of_mem_primeFactorsList hp,xn⟩))
  rwa [Nat.prod_primeFactorsList xn] at eq

private theorem tabulated {a z : ℕ} (a4 : a%8=4)
    (zs : z∈({5,19,79,157,41761}:Finset ℕ))
    (forbid : ∀d∈([9,11,13,15,17,19,21,25,29,35,49,59,71,79,103,111,129,163,181,215,219,259,265,271]:List ℕ),¬d∣a)
    (classes : ∀w∈([(3,[11,241]),(5,[29,2203,30841,61681]),(7,[15790321]),(23,[11,291280009243618888211558641]),(31,[290657]),(41,[13121]),(61,[41,163,977]),(67,[75041]),(83,[11,43,11953]),(97,[25507121]),(109,[598193]),(113,[9041]),(139,[6673]),(157,[29,3769,7537]),(159,[11]),(179,[11,43,94513]),(197,[72497]),(223,[133801,267601]),(227,[83537]),(233,[11,43,74561]),(277,[11,109,13297]),(293,[9377])]:List (ℕ×List ℕ)),w.1∣a → z∈w.2)
    (one : ∀p∈((2^a+1)/17).primeFactors,p%24=1) :
    ∀d∈([3,5,7,9,11,13,15,17,19,21,23,25,29,31,35,41,49,59,61,67,71,79,83,97,103,109,111,113,129,139,151,157,159,163,179,181,197,215,219,223,227,233,259,265,271,277,293,313,331,367,401,409,421,439,449,467,547,607,643,653,659,673,691,727,733,757,769,773,797,811,823,839,853,857,877,907,911,967,1033,1087,1093,1103,1231,1249,1259,1279,1297,1303,1319,1327,1361,1423,1429,1433,1453,1459,1499,1531,1567,1721,1783,1831,1867,1889,1987]:List ℕ),¬d∣a/4 := by
  let u := a/4
  let C := (2^a+1)/17
  have au : a=4*u := by dsimp [u]; omega
  have ad : u∣a := by rw [au]; exact dvd_mul_left ..
  have odd : Odd u := Nat.odd_iff.mpr (by dsimp [u]; omega)
  let rows : List (ℕ×ℕ) := [(151,2417),(313,5009),(331,1085681),(367,340577),(401,109073),(409,26177),(421,6737),(439,49169),(449,14369),(467,597761),(547,8753),(607,475889),(643,10289),(653,20897),(659,21089),(673,236897),(691,243233),(727,1093409),(733,785777),(757,12113),(769,270689),(773,1620209),(797,331553),(811,90833),(823,52673),(839,2886161),(853,13649),(857,150833),(877,14033),(907,667553),(911,335249),(967,15473),(1033,16529),(1087,17393),(1093,17489),(1103,247073),(1231,19697),(1249,1099121),(1259,40289),(1279,1800833),(1297,20753),(1303,20849),(1319,42209),(1327,3588209),(1361,108881),(1423,22769),(1429,91457),(1433,252209),(1453,92993),(1459,2334401),(1499,1487009),(1531,612401),(1567,25073),(1721,550721),(1783,199697),(1831,29297),(1867,29873),(1889,60449),(1987,31793)]
  have check : ∀v∈rows, v.2∣16^v.1+1 ∧ v.2.Coprime 17 ∧ v.2%24≠1 := by decide +kernel
  have cover : ∀d∈([3,5,7,9,11,13,15,17,19,21,23,25,29,31,35,41,49,59,61,67,71,79,83,97,103,109,111,113,129,139,151,157,159,163,179,181,197,215,219,223,227,233,259,265,271,277,293,313,331,367,401,409,421,439,449,467,547,607,643,653,659,673,691,727,733,757,769,773,797,811,823,839,853,857,877,907,911,967,1033,1087,1093,1103,1231,1249,1259,1279,1297,1303,1319,1327,1361,1423,1429,1433,1453,1459,1499,1531,1567,1721,1783,1831,1867,1889,1987]:List ℕ), d∈([9,11,13,15,17,19,21,25,29,35,49,59,71,79,103,111,129,163,181,215,219,259,265,271]:List ℕ) ∨
      d∈([(3,[11,241]),(5,[29,2203,30841,61681]),(7,[15790321]),(23,[11,291280009243618888211558641]),(31,[290657]),(41,[13121]),(61,[41,163,977]),(67,[75041]),(83,[11,43,11953]),(97,[25507121]),(109,[598193]),(113,[9041]),(139,[6673]),(157,[29,3769,7537]),(159,[11]),(179,[11,43,94513]),(197,[72497]),(223,[133801,267601]),(227,[83537]),(233,[11,43,74561]),(277,[11,109,13297]),(293,[9377])]:List (ℕ×List ℕ)).map Prod.fst ∨ d∈rows.map Prod.fst := by decide +kernel
  have disjoint : ∀w∈([(3,[11,241]),(5,[29,2203,30841,61681]),(7,[15790321]),(23,[11,291280009243618888211558641]),(31,[290657]),(41,[13121]),(61,[41,163,977]),(67,[75041]),(83,[11,43,11953]),(97,[25507121]),(109,[598193]),(113,[9041]),(139,[6673]),(157,[29,3769,7537]),(159,[11]),(179,[11,43,94513]),(197,[72497]),(223,[133801,267601]),(227,[83537]),(233,[11,43,74561]),(277,[11,109,13297]),(293,[9377])]:List (ℕ×List ℕ)),∀z∈([5,19,79,157,41761]:List ℕ),z∉w.2 := by decide +kernel
  have hz : z∈([5,19,79,157,41761]:List ℕ) := by simpa using zs
  have d17 : 17∣2^a+1 := (seventeen_once a4 (forbid 17 (by decide))).1
  have fac : 17*C=2^a+1 := Nat.mul_div_cancel' d17
  have Cn : C≠0 := by intro e; rw [e,mul_zero] at fac; exact Nat.succ_ne_zero _ fac.symm
  intro d hd du
  rcases cover d hd with old | cc | cert
  · exact forbid d old (du.trans ad)
  · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp cc
    exact disjoint w hw z hz (classes w hw (du.trans ad))
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp cert
    obtain ⟨dvd,cop,bad⟩ := check v hv
    have raw := dvd.trans (odd_divisor_seed (b:=16) odd du)
    have base : 16^u+1=2^a+1 := by rw [au,pow_mul]; rfl
    rw [base,←fac] at raw
    have dc := cop.dvd_of_dvd_mul_left raw
    have modone := factors_one (x:=v.2) (fun p hp => one p (Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hp,(Nat.dvd_of_mem_primeFactors hp).trans dc,Cn⟩))
      (Nat.pos_of_dvd_of_pos dc (Nat.pos_of_ne_zero Cn)).ne'
    exact bad modone

private theorem endpoint_from_forest : H3 → H2 → (∃B : ℕ, ∀n z q : ℕ,
    let a:=padicValNat 2 n
    let u:=a/4
    let C:=(2^a+1)/17
    Erdos1052.IsUnitaryPerfect n → (∀p,p∈({17,z}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n) →
    z.Prime → z≠17 → n.factorization 3=1 → a%8=4 → n.primeFactors.card%2=1 →
    q∈n.primeFactors → q%9=5 → n.factorization q=1 →
    (∀p∈n.primeFactors,p%3=2 → n.factorization p%2=1 → p=q) →
    padicValNat 2 (n.factorization 17)=2 → z∈({5,41761}:Finset ℕ) →
    ((if z=5 then 10 else if z=19 ∨ z=79 then 8 else if z=157 then 4 else 3)≤padicValNat 2 (n.factorization z)) →
    (∀d∈([3,5,7,9,11,13,15,17,19,21,23,25,29,31,35,41,49,59,61,67,71,79,83,97,103,109,111,113,129,139,151,157,159,163,179,181,197,215,219,223,227,233,259,265,271,277,293,313,331,367,401,409,421,439,449,467,547,607,643,653,659,673,691,727,733,757,769,773,797,811,823,839,853,857,877,907,911,967,1033,1087,1093,1103,1231,1249,1259,1279,1297,1303,1319,1327,1361,1423,1429,1433,1453,1459,1499,1531,1567,1721,1783,1831,1867,1889,1987]:List ℕ), ¬d∣u) → Squarefree (2^a+1) → a.Coprime (2^a+1) →
    (∀p∈C.primeFactors,p≠q ∧ p≠z ∧ p%24=1 ∧ n.factorization p=1 ∧
      ∀r∈n.primeFactors,r≠2 → ¬p∣r^(n.factorization r)+1) →
    (∀d,d∣u → 1<d → ∃p∈C.primeFactors,orderOf (2:ZMod p)=8*d ∧ 24*d∣p-1) →
    1<u → ∃p∈C.primeFactors,orderOf (2:ZMod p)=8*u ∧ 6*a<p ∧ p≤B) := by
  rintro uniform ⟨B,remaining⟩
  refine ⟨B,?_⟩
  intro n z q a u C upn rep zp z17 v3 a4 card qm cls qone unique phase opts lower old sq cop isolated prim big
  have endpoints : z=5 ∨ z=41761 := by simpa only [Finset.mem_insert,Finset.mem_singleton] using opts
  have zl : z=5 → 4≤padicValNat 2 (n.factorization z) := by
    rintro rfl
    exact (by decide : 4≤10).trans (by simpa using lower)
  have ze : z=41761 → 4∣n.factorization z := by
    rintro rfl
    have bound : 3≤padicValNat 2 (n.factorization 41761) := by simpa using lower
    exact (pow_dvd_pow 2 (by omega : 2≤padicValNat 2 (n.factorization 41761))).trans pow_padicValNat_dvd
  obtain ⟨rfl,rfl,chain⟩ := uniform n z q upn a4 big rep zp z17 qm cls qone unique phase endpoints zl ze
  exact remaining n upn rep v3 a4 card qm qone unique phase (by simpa using lower)
    old sq cop isolated prim chain big


theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1_H3_R1.H3 := by
  rintro ⟨B,core⟩ residual obstruction
  obtain ⟨D,edge⟩ := endpoint_from_forest obstruction residual
  refine ⟨max 4 (max B D),?_⟩
  intro n z q S a s upn rep zp z17 v3 a4 ev card qmem qres qone unique cl q_once s1 exclusions opts c12 c17 c24 forbid classes phase low
  let C := (2^a+1)/17
  let u := a/4
  have az : a=4*u := by dsimp [u]; omega
  have d3 : ¬3∣a := by
    have wrong := classes (3,[11,241]) (by decide)
    have zgood := opts phase
    intro div
    have v := wrong div
    simp only [Finset.mem_insert,Finset.mem_singleton] at zgood
    rcases zgood with rfl|rfl|rfl|rfl|rfl <;> norm_num at v
  obtain ⟨sq,cop,isolated,prim⟩ :=
    structure_of_binary upn (a:=a) rfl rep qres unique a4 (forbid 17 (by decide)) (opts phase)
  have exc := tabulated a4 (opts phase) forbid classes (fun p hp => (isolated p hp).2.2.1)
  have prim24 (d : ℕ) (hd : d∣u) (big : 1<d) : ∃p∈C.primeFactors,
      orderOf (2:ZMod p)=8*d ∧ 24*d∣p-1 := by
    obtain ⟨p,hp,ord,div⟩ := prim d hd big
    have nd : ¬3∣d := fun dd => d3 (dd.trans (hd.trans (az ▸ dvd_mul_left u 4)))
    have cm : Nat.Coprime 3 (8*d) := Nat.Coprime.mul_right (by decide) (Nat.prime_three.coprime_iff_not_dvd.mpr nd)
    rw [cm.lcm_eq_mul] at div
    refine ⟨p,hp,ord,?_⟩
    simpa only [←Nat.mul_assoc] using div
  have reduce (x y p : ℕ) (h : 6*x<p) (hp : p≤y) : x≤y := by omega
  by_cases big : 1<u
  · by_cases middle : z∈({19,79,157}:Finset ℕ)
    · obtain ⟨p,_,_,large,small⟩ :=
        core n z q upn rep zp z17 v3 a4 card qmem qres qone unique phase middle (low.2 middle) low.1 exc sq cop isolated prim24 big
      exact le_trans (reduce a B p large small) (le_trans (le_max_left _ _) (le_max_right _ _))
    · have endpt : z∈({5,41761}:Finset ℕ) := by
        have hz := opts phase
        simp only [Finset.mem_insert,Finset.mem_singleton] at hz middle ⊢
        rcases hz with e|e|e|e|e
        · exact Or.inl e
        · exact (middle (Or.inl e)).elim
        · exact (middle (Or.inr (Or.inl e))).elim
        · exact (middle (Or.inr (Or.inr e))).elim
        · exact Or.inr e
      obtain ⟨p,_,_,large,small⟩ :=
        edge n z q upn rep zp z17 v3 a4 card qmem qres qone unique phase endpt low.1 exc sq cop isolated prim24 big
      exact le_trans (reduce a D p large small) (le_trans (le_max_right _ _) (le_max_right _ _))
  · have base (x e : ℕ) (he : x=4*e) (small : ¬1<e) : x≤4 := by omega
    exact le_trans (base a u az big) (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1_H3_R1_H3_R1
