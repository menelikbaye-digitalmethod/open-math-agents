import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1

/-! # Ordinary dyadic successor counts in the 16381 branch

An ordinary prime has exponent one. After removing 2 and 3, two consecutive
ordinary primes x< y belong to the same dyadic successor run when the odd
part of y+1 equals x. H1 gives the uniform transfer from a bound on the
number of breaks, the common source constraints and the extra restrictions
for three repeated odd primes. H2 and H3 bound the ordinary breaks for
three and for four through 950 repeated odd primes, respectively. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1_H3_R1
open Finset

/-- Physical source constraints together with the uniform dyadic-run transfer. -/
def H1 : Prop :=
  let P := 59649589127497217
  let Q := 5704689200685129054721
  let v := padicValNat 2
  let F : Finset ℕ := {3,5,7,19,31,223,607,3967,8191}
  let R (n : ℕ) (S : Finset ℕ) :=
    let e := n.factorization
    let s := v (e Q)
    Erdos1052.IsUnitaryPerfect n ∧ (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣ n) ∧
    (∀p∈S,25000≤ p ∧ S.card+3≤ p) ∧ (∀p∈F,p∣ n) ∧ v n%256=128 ∧
    (∏p∈S,((p:ℚ)+1)/((p:ℚ)-2-S.card))≤2101/2097 ∧ P∈S ∧ Q∈S ∧
    (s=3 ∨ s=4 ∨ s=8 ∨ 10≤ s) ∧
    (∀p : ℕ,p.Prime → p≠2 → p∣ n → e p=1 → p<50000 → p∈insert 16381 F) ∧ 16381∣ n
  let C (n : ℕ) (S : Finset ℕ) :=
    3≤ S.card ∧ S.card≤950 ∧ (∃z∈S\{P,Q},z<500006*(S.card-2)) ∧
    (v (n.factorization P)∈({18,24}:Finset ℕ) → v (n.factorization Q)∈({11,20,28}:Finset ℕ) →
      7≤ S.card ∧ (55∣ v n/128 → 11≤ S.card))
  let T (n : ℕ) (S : Finset ℕ) :=
    let a := v n
    let e := n.factorization
    let J : Finset ℕ := {3,5,7,11,13,19,29,53,59,61,67,73,79,83,89,97,101,109,137,149,151,163,197,211,223,229}
    let E : Finset (ℕ×ℕ×ℕ) := {(114689,14,7),(147457,36,18),(163841,40,20),
      (188417,46,23),(286721,70,35),(319489,78,39),(417793,6,3)}
    (∑b∈S.filter (fun b => 16≤ v (e b)),((e b)/2^v (e b)).divisors.card)+46≤ a ∧
    (∀d∈J,¬d∣ a/128) ∧ (a=128 ∨ 2176≤ a) ∧ 4096∣ e Q ∧
    ∃z∈S,z.Prime ∧ 25000≤ z ∧ z≤500000 ∧ S=insert z {P,Q} ∧ (v (e P)=9 → z=166303) ∧
      (∀r∈S,r∣ Q^(e Q)+1 → r=z ∧ ∃t∈E,t.1=z ∧ e Q/4096%t.2.1=t.2.2)
  let count (n : ℕ) : ℕ :=
    let l := (((n.primeFactors.erase 2).erase 3).filter (fun p => n.factorization p=1)).sort (·≤·)
    ((l.zip l.tail).filter (fun t => decide (t.1≠(t.2+1)/2^(v (t.2+1))))).length
  (∀n S,R n S → C n S ∧ (S.card=3 → T n S)) ∧
    (∀m g : ℕ, ∃A : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
      Erdos1052.IsUnitaryPerfect n → 2∣ n → 3∣ n → n.factorization 3=1 →
      (∀p : ℕ,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣ n) → S.card≤ m →
      count n≤ g → v n≤ A)

/-- Bound ordinary successor breaks when exactly three odd primes repeat. -/
def H2 : Prop :=
  let P := 59649589127497217
  let Q := 5704689200685129054721
  let v := padicValNat 2
  let F : Finset ℕ := {3,5,7,19,31,223,607,3967,8191}
  let R (n : ℕ) (S : Finset ℕ) :=
    let e := n.factorization
    let s := v (e Q)
    Erdos1052.IsUnitaryPerfect n ∧ (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣ n) ∧
    (∀p∈S,25000≤ p ∧ S.card+3≤ p) ∧ (∀p∈F,p∣ n) ∧ v n%256=128 ∧
    (∏p∈S,((p:ℚ)+1)/((p:ℚ)-2-S.card))≤2101/2097 ∧ P∈S ∧ Q∈S ∧
    (s=3 ∨ s=4 ∨ s=8 ∨ 10≤ s) ∧
    (∀p : ℕ,p.Prime → p≠2 → p∣ n → e p=1 → p<50000 → p∈insert 16381 F) ∧ 16381∣ n
  let C (n : ℕ) (S : Finset ℕ) :=
    3≤ S.card ∧ S.card≤950 ∧ (∃z∈S\{P,Q},z<500006*(S.card-2)) ∧
    (v (n.factorization P)∈({18,24}:Finset ℕ) → v (n.factorization Q)∈({11,20,28}:Finset ℕ) →
      7≤ S.card ∧ (55∣ v n/128 → 11≤ S.card))
  let T (n : ℕ) (S : Finset ℕ) :=
    let a := v n
    let e := n.factorization
    let J : Finset ℕ := {3,5,7,11,13,19,29,53,59,61,67,73,79,83,89,97,101,109,137,149,151,163,197,211,223,229}
    let E : Finset (ℕ×ℕ×ℕ) := {(114689,14,7),(147457,36,18),(163841,40,20),
      (188417,46,23),(286721,70,35),(319489,78,39),(417793,6,3)}
    (∑b∈S.filter (fun b => 16≤ v (e b)),((e b)/2^v (e b)).divisors.card)+46≤ a ∧
    (∀d∈J,¬d∣ a/128) ∧ (a=128 ∨ 2176≤ a) ∧ 4096∣ e Q ∧
    ∃z∈S,z.Prime ∧ 25000≤ z ∧ z≤500000 ∧ S=insert z {P,Q} ∧ (v (e P)=9 → z=166303) ∧
      (∀r∈S,r∣ Q^(e Q)+1 → r=z ∧ ∃t∈E,t.1=z ∧ e Q/4096%t.2.1=t.2.2)
  let count (n : ℕ) : ℕ :=
    let l := (((n.primeFactors.erase 2).erase 3).filter (fun p => n.factorization p=1)).sort (·≤·)
    ((l.zip l.tail).filter (fun t => decide (t.1≠(t.2+1)/2^(v (t.2+1))))).length
  let M (n : ℕ) (S : Finset ℕ) :=
    let W := ∏p∈(n.primeFactors.erase 2\ S)\ F,(1+(p:ℚ))/p
    let e := n.factorization P
    1000075670/1000000000≤ W ∧ W≤4398379319617/4398046511104 ∧
    (∏p∈S,(1+5/(p:ℚ)))≤5001/5000 ∧ 16∣ e ∧ e%128≠64 ∧ e%256≠128 ∧ ¬19423∣ n
  ∃g : ℕ,∀n S,R n S → C n S → S.card=3 → T n S → M n S → count n≤ g

/-- Bound ordinary successor breaks when four through 950 odd primes repeat. -/
def H3 : Prop :=
  let R (n : ℕ) (S : Finset ℕ) : Prop :=
    let F : Finset ℕ := {3,5,7,19,31,223,607,3967,8191}
    let I : Finset ℕ := [7,9,15,19,561,1173,1479,1633,3009,3621,4539,5151,6319,7171,7599,8989,10579,120773,292721,305003,332189,346127,1507627,1896323,1958979,8606389,11923959,52115349,68068713,126968413,187224609,849711687,2515483113].toFinset
    let a := padicValNat 2 n
    let P := 59649589127497217
    let Q := 5704689200685129054721
    let e := n.factorization
    let s := padicValNat 2 (e Q)
    let W : ℚ := ∏ p ∈ (n.primeFactors.erase 2 \ S) \ F, (1 + (p : ℚ)) / p
    Erdos1052.IsUnitaryPerfect n ∧
    (∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣ n) ∧
    (∀z∈S, 25000≤ z ∧ S.card+3≤ z) ∧
    (∀p∈F, p∣ n) ∧
    a%256=128 ∧
    (∏z∈S, ((z:ℚ)+1)/((z:ℚ)-2-S.card)) ≤ 2101/2097 ∧
    (∀N : Finset ℕ, S⊆N → (∀z∈N, z.Prime ∧ 128≤ z ∧ N.card+3≤ z) →
      (∏z∈N, ((z:ℚ)+1)/((z:ℚ)-2-N.card)) ≤ 2101/2097 →
      (∃z∈N, z∣2^a+1 ∧ z%3=2) ∧ ∀z∈N, z%3=2 → Even (e z)) ∧
    (∏z∈S, (1+5/(z:ℚ))) ≤ 5001/5000 ∧
    P∈S ∧
    16∣ e P ∧
    e P%128≠64 ∧
    e P%256≠128 ∧
    Q∈S ∧
    8∣ e Q ∧
    (s = 3 ∨ s = 4 ∨ s = 8 ∨ 10 ≤ s) ∧
    (∀k∈I, ¬k∣ a/128) ∧
    1000075670/1000000000 ≤ W ∧
    W ≤ 4398379319617/4398046511104 ∧
    (∀r : ℕ, r.Prime → r≠2 → r∣ n → e r=1 → r<50000 → r∈insert 16381 F) ∧
    16381∣ n ∧
    ¬19423∣ n
  let C (n : ℕ) (S : Finset ℕ) : Prop :=
    let P := 59649589127497217
    let Q := 5704689200685129054721
    let p := padicValNat 2 (n.factorization P)
    let q := padicValNat 2 (n.factorization Q)
    3≤ S.card ∧ S.card≤950 ∧
    (∃z∈S\({P,Q}:Finset ℕ),z<500006*(S.card-2)) ∧
    (p∈({18,24}:Finset ℕ) → q∈({11,20,28}:Finset ℕ) →
      7≤ S.card ∧ (55∣ padicValNat 2 n/128 → 11≤ S.card))
  let count (n : ℕ) : ℕ :=
    let l := (((n.primeFactors.erase 2).erase 3).filter (fun p => n.factorization p=1)).sort (·≤·)
    ((l.zip l.tail).filter (fun t => decide (t.1≠(t.2+1)/2^(padicValNat 2 (t.2+1))))).length
  ∃g : ℕ,∀n S,R n S → C n S → 4≤ S.card → count n≤ g

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1.H3 := by
  intro one two three
  obtain ⟨normal,transfer⟩ := one
  obtain ⟨g,small⟩ := two
  obtain ⟨k,large⟩ := three
  obtain ⟨A,bound⟩ := transfer 950 (max g k)
  refine ⟨A,?_⟩
  intro n S
  dsimp only
  intro h hs size fd rem adm maximal thin pS p16 p64 p128 qS q8 phases inds wl wu loc hit missing
  let P := 59649589127497217
  let Q := 5704689200685129054721
  let v := padicValNat 2
  let F : Finset ℕ := {3,5,7,19,31,223,607,3967,8191}
  let R (n : ℕ) (S : Finset ℕ) :=
    let e := n.factorization
    let s := v (e Q)
    Erdos1052.IsUnitaryPerfect n ∧ (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣ n) ∧
    (∀p∈S,25000≤ p ∧ S.card+3≤ p) ∧ (∀p∈F,p∣ n) ∧ v n%256=128 ∧
    (∏p∈S,((p:ℚ)+1)/((p:ℚ)-2-S.card))≤2101/2097 ∧ P∈S ∧ Q∈S ∧
    (s=3 ∨ s=4 ∨ s=8 ∨ 10≤ s) ∧
    (∀p : ℕ,p.Prime → p≠2 → p∣ n → e p=1 → p<50000 → p∈insert 16381 F) ∧ 16381∣ n
  have candidate : R n S := ⟨h,hs,size,fd,rem,adm,pS,qS,phases,loc,hit⟩
  obtain ⟨common,specific⟩ := normal n S candidate
  have actual2 : 2∣ n := dvd_of_one_le_padicValNat (by
    clear * - rem
    omega : 1≤ padicValNat 2 n)
  have actual3 : 3∣ n := fd 3 (by decide)
  have positive := Nat.prime_three.factorization_pos_of_dvd h.2.ne' actual3
  have upper : ¬2≤ n.factorization 3 := by
    intro z
    have mem := (hs 3).mpr ⟨Nat.prime_three,by decide,(Nat.prime_three.pow_dvd_iff_le_factorization h.2.ne').mpr z⟩
    exact (by decide : ¬25000≤3) (size 3 mem).1
  have simple := Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge upper)) positive
  apply bound n S h actual2 actual3 simple hs common.2.1
  by_cases eq : S.card=3
  · exact (small n S candidate common eq (specific eq) ⟨wl,wu,thin,p16,p64,p128,missing⟩).trans (le_max_left _ _)
  · have lo : 3≤ S.card := common.1
    exact (large n S ⟨h,hs,size,fd,rem,adm,maximal,thin,pS,p16,p64,p128,qS,q8,phases,inds,wl,wu,loc,hit,missing⟩ common (by clear * - lo eq; omega)).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H3_R1_H3_R1
