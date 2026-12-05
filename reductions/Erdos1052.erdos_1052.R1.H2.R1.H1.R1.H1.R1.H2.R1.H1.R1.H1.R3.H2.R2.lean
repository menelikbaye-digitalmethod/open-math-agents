import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3

/-! Let c be the largest member of the support in the fifteen-element set below.
If c divides the seed, then c is 11 or 43, with the corresponding exponent congruence.
Otherwise exactly one support prime supplies c, and that prime exceeds 800.
The proof uses the upstream support lemma of @drdedge and the balance and uniqueness
lemmas in the ancestor reductions. -/

open Finset Function

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3_H2_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3 (primes_in_support)

private lemma seedMinus {a r : ℕ} (hd : r ∣ 2^a+1) : (2:ZMod r)^a = -1 := by
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  exact eq_neg_of_add_eq_zero_left hz

private lemma forceDivisor {a r k m : ℕ} (hd : r∣2^a+1) (hm : m.Prime)
    (full : (4:ZMod r)^(m*k)=1) (part : (4:ZMod r)^k≠1) : m∣a := by
  have ha : (4:ZMod r)^a=1 := by
    rw [show (4:ZMod r)=2*2 by norm_num,mul_pow,seedMinus hd]
    ring
  have ord := orderOf_dvd_of_pow_eq_one ha
  have all := orderOf_dvd_of_pow_eq_one full
  by_contra nf
  have cop : Nat.Coprime (orderOf (4:ZMod r)) m :=
    (hm.coprime_iff_not_dvd.mpr (fun h => nf (h.trans ord))).symm
  exact part (orderOf_dvd_iff_pow_eq_one.mp (cop.dvd_of_dvd_mul_left all))

private lemma oddPeriod {a r k : ℕ} (hd : r∣2^a+1) (odd : Odd k)
    (per : (2:ZMod r)^k=1) (diff : (1:ZMod r)≠ -1) : False := by
  have e := congrArg (fun x : ZMod r => x^k) (seedMinus hd)
  change ((2:ZMod r)^a)^k = (-1)^k at e
  rw [← pow_mul, Nat.mul_comm a k,pow_mul,per,one_pow,odd.neg_one_pow] at e
  exact diff e

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private lemma smallRoots {a r : ℕ} (ho : Odd a) (hr : r∈({11,43,109,131,197,257,263,439,523,571,593,653,659,773,787} : Finset ℕ)) (hd : r∣2^a+1)
    (sieve : (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) → a % (2*d) ≠ d)) :
    (r=11 ∧ a%10=5) ∨ (r=43 ∧ a%14=7) := by
  have odda := Nat.odd_iff.mp ho
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h5 : 5∣a := forceDivisor (k:=1) hd (by decide) (by decide) (by decide)
    exact Or.inl ⟨rfl,by omega⟩
  · have h7 : 7∣a := forceDivisor (k:=1) hd (by decide) (by decide) (by decide)
    exact Or.inr ⟨rfl,by omega⟩
  · have h2 : 2∣a := forceDivisor (k:=9) hd (by decide) (by decide) (by decide)
    omega
  · have h5 : 5∣a := forceDivisor (k:=13) hd (by decide) (by decide) (by decide)
    have h13 : 13∣a := forceDivisor (k:=5) hd (by decide) (by decide) (by decide)
    have h65 : 65∣a := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 5 13) h5 h13
    have avoid := sieve 65 (by decide) (by decide) (by decide)
    omega
  · have h2 : 2∣a := forceDivisor (k:=49) hd (by decide) (by decide) (by decide)
    omega
  · have h2 : 2∣a := forceDivisor (k:=4) hd (by decide) (by decide) (by decide)
    omega
  · exact (oddPeriod (k:=131) hd (by decide) (by decide) (by decide)).elim
  · exact (oddPeriod (k:=73) hd (by decide) (by decide) (by decide)).elim
  · have h29 : 29∣a := forceDivisor (k:=9) hd (by decide) (by decide) (by decide)
    have avoid := sieve 29 (by decide) (by decide) (by decide)
    omega
  · have h19 : 19∣a := forceDivisor (k:=3) hd (by decide) (by decide) (by decide)
    have avoid := sieve 19 (by decide) (by decide) (by decide)
    omega
  · have h2 : 2∣a := forceDivisor (k:=37) hd (by decide) (by decide) (by decide)
    omega
  · have h2 : 2∣a := forceDivisor (k:=163) hd (by decide) (by decide) (by decide)
    omega
  · have h47 : 47∣a := forceDivisor (k:=7) hd (by decide) (by decide) (by decide)
    have avoid := sieve 47 (by decide) (by decide) (by decide)
    omega
  · have h2 : 2∣a := forceDivisor (k:=193) hd (by decide) (by decide) (by decide)
    omega
  · have h131 : 131∣a := forceDivisor (k:=3) hd (by decide) (by decide) (by decide)
    have avoid := sieve 131 (by decide) (by decide) (by decide)
    omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private lemma smallPredecessor {p c : ℕ} (hp : p.Prime) (hs : p ≤ 800) (hc : c∈({11,43,109,131,197,257,263,439,523,571,593,653,659,773,787} : Finset ℕ))
    (he : c ∣ p+1) (notBan : ∀ b∈({7,17,67,83,331,661} : Finset ℕ), ¬b∣p+1) (once : ¬c*c∣p+1) :
    p ∈ ({11,43,109,131,197,257,263,439,523,571,593,653,659,773,787} : Finset ℕ) := by
  obtain ⟨k,hk⟩ := he
  have eqp : p=c*k-1 := by omega
  subst p
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have cert : ∀ i : Fin 73, (11*i.val-1).Prime →
        (∀ b∈({7,17,67,83,331,661} : Finset ℕ), ¬b∣(11*i.val-1)+1) → ¬11*11∣(11*i.val-1)+1 →
        11*i.val-1∈({11,43,109,131,197,257,263,439,523,571,593,653,659,773,787} : Finset ℕ) := by decide
    exact cert ⟨k,by omega⟩ hp notBan once
  · have cert : ∀ i : Fin 19, (43*i.val-1).Prime →
        (∀ b∈({7,17,67,83,331,661} : Finset ℕ), ¬b∣(43*i.val-1)+1) → ¬43*43∣(43*i.val-1)+1 →
        43*i.val-1∈({11,43,109,131,197,257,263,439,523,571,593,653,659,773,787} : Finset ℕ) := by decide
    exact cert ⟨k,by omega⟩ hp notBan once
  · have cert : ∀ i : Fin 8, (109*i.val-1).Prime →
        (∀ b∈({7,17,67,83,331,661} : Finset ℕ), ¬b∣(109*i.val-1)+1) → ¬109*109∣(109*i.val-1)+1 →
        109*i.val-1∈({11,43,109,131,197,257,263,439,523,571,593,653,659,773,787} : Finset ℕ) := by decide
    exact cert ⟨k,by omega⟩ hp notBan once
  · have cert : ∀ i : Fin 7, (131*i.val-1).Prime →
        (∀ b∈({7,17,67,83,331,661} : Finset ℕ), ¬b∣(131*i.val-1)+1) → ¬131*131∣(131*i.val-1)+1 →
        131*i.val-1∈({11,43,109,131,197,257,263,439,523,571,593,653,659,773,787} : Finset ℕ) := by decide
    exact cert ⟨k,by omega⟩ hp notBan once
  · have cert : ∀ i : Fin 5, (197*i.val-1).Prime →
        (∀ b∈({7,17,67,83,331,661} : Finset ℕ), ¬b∣(197*i.val-1)+1) → ¬197*197∣(197*i.val-1)+1 →
        197*i.val-1∈({11,43,109,131,197,257,263,439,523,571,593,653,659,773,787} : Finset ℕ) := by decide
    exact cert ⟨k,by omega⟩ hp notBan once
  · have cert : ∀ i : Fin 4, (257*i.val-1).Prime →
        (∀ b∈({7,17,67,83,331,661} : Finset ℕ), ¬b∣(257*i.val-1)+1) → ¬257*257∣(257*i.val-1)+1 →
        257*i.val-1∈({11,43,109,131,197,257,263,439,523,571,593,653,659,773,787} : Finset ℕ) := by decide
    exact cert ⟨k,by omega⟩ hp notBan once
  · have cert : ∀ i : Fin 4, (263*i.val-1).Prime →
        (∀ b∈({7,17,67,83,331,661} : Finset ℕ), ¬b∣(263*i.val-1)+1) → ¬263*263∣(263*i.val-1)+1 →
        263*i.val-1∈({11,43,109,131,197,257,263,439,523,571,593,653,659,773,787} : Finset ℕ) := by decide
    exact cert ⟨k,by omega⟩ hp notBan once
  · have cert : ∀ i : Fin 2, (439*i.val-1).Prime →
        (∀ b∈({7,17,67,83,331,661} : Finset ℕ), ¬b∣(439*i.val-1)+1) → ¬439*439∣(439*i.val-1)+1 →
        439*i.val-1∈({11,43,109,131,197,257,263,439,523,571,593,653,659,773,787} : Finset ℕ) := by decide
    exact cert ⟨k,by omega⟩ hp notBan once
  · have cert : ∀ i : Fin 2, (523*i.val-1).Prime →
        (∀ b∈({7,17,67,83,331,661} : Finset ℕ), ¬b∣(523*i.val-1)+1) → ¬523*523∣(523*i.val-1)+1 →
        523*i.val-1∈({11,43,109,131,197,257,263,439,523,571,593,653,659,773,787} : Finset ℕ) := by decide
    exact cert ⟨k,by omega⟩ hp notBan once
  · have cert : ∀ i : Fin 2, (571*i.val-1).Prime →
        (∀ b∈({7,17,67,83,331,661} : Finset ℕ), ¬b∣(571*i.val-1)+1) → ¬571*571∣(571*i.val-1)+1 →
        571*i.val-1∈({11,43,109,131,197,257,263,439,523,571,593,653,659,773,787} : Finset ℕ) := by decide
    exact cert ⟨k,by omega⟩ hp notBan once
  · have cert : ∀ i : Fin 2, (593*i.val-1).Prime →
        (∀ b∈({7,17,67,83,331,661} : Finset ℕ), ¬b∣(593*i.val-1)+1) → ¬593*593∣(593*i.val-1)+1 →
        593*i.val-1∈({11,43,109,131,197,257,263,439,523,571,593,653,659,773,787} : Finset ℕ) := by decide
    exact cert ⟨k,by omega⟩ hp notBan once
  · have cert : ∀ i : Fin 2, (653*i.val-1).Prime →
        (∀ b∈({7,17,67,83,331,661} : Finset ℕ), ¬b∣(653*i.val-1)+1) → ¬653*653∣(653*i.val-1)+1 →
        653*i.val-1∈({11,43,109,131,197,257,263,439,523,571,593,653,659,773,787} : Finset ℕ) := by decide
    exact cert ⟨k,by omega⟩ hp notBan once
  · have cert : ∀ i : Fin 2, (659*i.val-1).Prime →
        (∀ b∈({7,17,67,83,331,661} : Finset ℕ), ¬b∣(659*i.val-1)+1) → ¬659*659∣(659*i.val-1)+1 →
        659*i.val-1∈({11,43,109,131,197,257,263,439,523,571,593,653,659,773,787} : Finset ℕ) := by decide
    exact cert ⟨k,by omega⟩ hp notBan once
  · have cert : ∀ i : Fin 2, (773*i.val-1).Prime →
        (∀ b∈({7,17,67,83,331,661} : Finset ℕ), ¬b∣(773*i.val-1)+1) → ¬773*773∣(773*i.val-1)+1 →
        773*i.val-1∈({11,43,109,131,197,257,263,439,523,571,593,653,659,773,787} : Finset ℕ) := by decide
    exact cert ⟨k,by omega⟩ hp notBan once
  · have cert : ∀ i : Fin 2, (787*i.val-1).Prime →
        (∀ b∈({7,17,67,83,331,661} : Finset ℕ), ¬b∣(787*i.val-1)+1) → ¬787*787∣(787*i.val-1)+1 →
        787*i.val-1∈({11,43,109,131,197,257,263,439,523,571,593,653,659,773,787} : Finset ℕ) := by decide
    exact cert ⟨k,by omega⟩ hp notBan once

set_option maxRecDepth 8192 in
private lemma endpoint {a : ℕ} {Q : Finset ℕ} (ho : Odd a) (sieve : (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) → a % (2*d) ≠ d))
    (hQ : ∀ p ∈ Q, Nat.Prime p ∧ 3<p) (dis : Disjoint Q ({7,17,67,83,331,661} : Finset ℕ)) (eleven : 11∈Q)
    (bal : (2^a+1)*8192*(∏p∈Q,(p+1)) = 2^(a+1)*6561*(∏p∈Q,p)) :
    ∃ c∈Q, c∈({11,43,109,131,197,257,263,439,523,571,593,653,659,773,787} : Finset ℕ) ∧ (∀ y∈Q, y∈({11,43,109,131,197,257,263,439,523,571,593,653,659,773,787} : Finset ℕ) → y≤c) ∧
    (((c=11 ∧ a%10=5) ∨ (c=43 ∧ a%14=7)) ∧ c∣2^a+1 ∨
     ∃ p∈Q, 800<p ∧ c∣p+1 ∧ ¬c*c∣p+1 ∧ ∀ z∈Q, c∣z+1 → z=p) := by
  classical
  let S := ({11,43,109,131,197,257,263,439,523,571,593,653,659,773,787} : Finset ℕ)
  let T := Q ∩ S
  have h11 : 11∈T := mem_inter.mpr ⟨eleven,by decide⟩
  let c := T.max' ⟨11,h11⟩
  have memc : c∈T := max'_mem _ _
  obtain ⟨cq,cs⟩ := mem_inter.mp memc
  have biggest (y : ℕ) (yq : y∈Q) (ys : y∈S) : y≤c :=
    le_max' _ _ (mem_inter.mpr ⟨yq,ys⟩)
  refine ⟨c,cq,cs,biggest,?_⟩
  by_cases cseed : c∣2^a+1
  · exact Or.inl ⟨smallRoots ho cs cseed sieve,cseed⟩
  right
  have hp : ∀ p∈Q, Nat.Prime p ∧ p≠2 :=
    fun p h => ⟨(hQ p h).1,by have := (hQ p h).2; omega⟩
  obtain ⟨closed,_,unique,_,_,ns,_⟩ := facts hp (prime_dvd_prime_pow (e:=8) Nat.prime_three) bal
  have cpr := (hQ c cq).1
  have cl := (hQ c cq).2
  have cr : c ∣ 2^(a+1)*6561*(∏ p∈Q,p) :=
    (Finset.dvd_prod_of_mem (fun p : ℕ => p) cq).mul_left _
  rw [← bal] at cr
  have cp : c ∣ ∏ p∈Q,(p+1) := by
    rcases cpr.dvd_mul.mp cr with x | x
    · rcases cpr.dvd_mul.mp x with l | h
      · exact (cseed l).elim
      · have c2 := cpr.dvd_of_dvd_pow (n:=13) (show c∣2^13 from h)
        have := Nat.le_of_dvd (by decide : 0<2) c2
        omega
    · exact x
  obtain ⟨p,pq,edge⟩ := (Prime.dvd_finsetProd_iff cpr.prime _).mp cp
  have once := ns c cpr (by omega) (by simp; omega) p pq
  have large : 800<p := by
    by_contra! ple
    have avail (b : ℕ) (hb : b∈({7,17,67,83,331,661} : Finset ℕ)) : ¬ b∣p+1 := by
      intro he
      have bdata : ∀ t∈({7,17,67,83,331,661} : Finset ℕ), Nat.Prime t ∧ 3<t := by decide
      have ⟨bp,bl⟩ := bdata b hb
      exact (Finset.disjoint_left.mp dis) (closed b bp (by omega) (by simp;omega) p pq he) hb
    have ps := smallPredecessor (hp p pq).1 ple cs edge avail once
    have lim := biggest p pq ps
    have sep := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le cpr (by omega) (hp p pq).1 (hp p pq).2 edge
    omega
  exact ⟨p,pq,large,edge,once,fun z hz he => unique c cpr (by omega) (by simp;omega) z hz p pq he edge⟩

def H1 : Prop :=
  ∃ A : ℕ, ∀ a : ℕ, 262 ≤ a → Odd a →
    let roots := (2^a+1).primeFactors.filter (3 < ·)
    let Q := (fun s : Finset ℕ => s ∪ s.biUnion (fun p => (p+1).primeFactors.filter (3 < ·)))^[a+1] roots
    Disjoint Q {7,17,67,83,331,661} → 11 ∈ Q →
    (2^a+1)*8192*(∏ p ∈ Q, (p+1)) = 2^(a+1)*6561*(∏ p ∈ Q, p) →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) →
      a % (2*d) ≠ d) →
    padicValNat 3 a + (a.primeFactorsList.filter (fun p => p%3=2)).length ≤ 7 →
    3 ≤ roots.card →
    (Q ∩ ({11,43,109,131,197,257,263,439,523,571,593,653,659,773,787} : Finset ℕ) = {11} ∧
     ((a%10=5 ∧ 11∣2^a+1) ∨
       ∃ p∈Q, 800<p ∧ 11∣p+1 ∧ ¬121∣p+1 ∧ ∀ z∈Q, 11∣z+1 → z=p)) → a ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ a : ℕ, 262 ≤ a → Odd a →
    let roots := (2^a+1).primeFactors.filter (3 < ·)
    let Q := (fun s : Finset ℕ => s ∪ s.biUnion (fun p => (p+1).primeFactors.filter (3 < ·)))^[a+1] roots
    Disjoint Q {7,17,67,83,331,661} → 11 ∈ Q →
    (2^a+1)*8192*(∏ p ∈ Q, (p+1)) = 2^(a+1)*6561*(∏ p ∈ Q, p) →
    (∀ d, 1 ≤ d → d ≤ 400 → d ∉ ({1,2,3,5,7,8,9,11,13,269,271,311,313,347,353,383} : Finset ℕ) →
      a % (2*d) ≠ d) →
    padicValNat 3 a + (a.primeFactorsList.filter (fun p => p%3=2)).length ≤ 7 →
    3 ≤ roots.card →
    (∃ c∈Q, c∈({43,109,131,197,257,263,439,523,571,593,653,659,773,787} : Finset ℕ) ∧ (∀ y∈Q, y∈({11,43,109,131,197,257,263,439,523,571,593,653,659,773,787} : Finset ℕ) → y≤c) ∧
     ((c=43 ∧ a%14=7 ∧ 43∣2^a+1) ∨
       ∃ p∈Q, 800<p ∧ c∣p+1 ∧ ¬c*c∣p+1 ∧ ∀ z∈Q, c∣z+1 → z=p)) → a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3.H2 := by
  rintro ⟨A,directCase⟩ ⟨B,indirectCase⟩
  refine ⟨max A B,?_⟩
  intro a big ho seedSet supportSet dis eleven bal sieve count roots
  obtain ⟨c,cq,cs,maximum,exit⟩ := endpoint ho sieve (primes_in_support a) dis eleven bal
  by_cases h : c=11
  · subst c
    apply le_trans _ (le_max_left _ _)
    apply directCase a big ho dis eleven bal sieve count roots
    constructor
    · ext x
      rw [Finset.mem_inter,Finset.mem_singleton]
      constructor
      · rintro ⟨hq,hs⟩
        have lim := maximum x hq hs
        have lower : ∀ y∈({11,43,109,131,197,257,263,439,523,571,593,653,659,773,787} : Finset ℕ), 11≤y := by decide
        have := lower x hs
        omega
      · rintro rfl
        exact ⟨eleven, by decide⟩
    · rcases exit with ⟨ha,dv⟩ | incoming
      · left
        exact ⟨by rcases ha with h | h <;> omega,dv⟩
      · exact Or.inr incoming
  · apply le_trans _ (le_max_right _ _)
    apply indirectCase a big ho dis eleven bal sieve count roots
    refine ⟨c,cq,(Finset.mem_insert.mp cs).resolve_left h,maximum,?_⟩
    rcases exit with ⟨ha,dv⟩ | incoming
    · obtain ⟨rfl,hr⟩ := ha.resolve_left (fun hc => h hc.1)
      exact Or.inl ⟨rfl,hr,dv⟩
    · exact Or.inr incoming

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R3_H2_R2
