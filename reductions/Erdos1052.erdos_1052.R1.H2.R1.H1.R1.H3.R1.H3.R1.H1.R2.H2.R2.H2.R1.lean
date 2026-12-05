import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2
-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R2.H2.R2.H2.R1
-- Credit: @RGerhardt-Pressmind

/-!
With 17 repeated, its own prime-power component and the binary component
supply independent restrictions. At repeated-support size two, the phase
of the exponent at 17 restricts the second prime. The first phase fixes
both that prime and the exceptional simple prime and forces divisibility
of the exponent of 29 by 1024. At larger support size the prime layers in
each component constrain the index by the size of the repeated support.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1
open Finset

/-- Track both source exponents and classify the second repeated odd prime. -/
def H1 : Prop :=
  ∀ (n q : ℕ) (S : Finset ℕ),
    let a:=padicValNat 2 n
    let s:=padicValNat 2 (n.factorization 17)
    Erdos1052.IsUnitaryPerfect n → (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → 17∈S → n.factorization 3=1 → a%8=4 → ¬5∣2^a+1 →
    q∈n.primeFactors → q%9=5 → n.factorization q=1 →
    (∀p∈n.primeFactors,p%3=2 → n.factorization p%2=1 → p=q) →
    (∀p,p.Prime → p%3=2 → p∣2^a+1 → p=q ∨ p∈S) → (q∣2^a+1 → ¬q∣a) →
    (∀k,17^k∣a → k≤S.card) ∧
    (∀c k : ℕ,c.Prime → c≠2 → c%3=2 → c∣17^(2^s)+1 → c^k∣n.factorization 17/2^s → k<S.card) ∧
    (∀u∈([(1,29),(4,1801601),(7,3329),(11,52556480513),(12,4169729),(13,65537),(24,167772161)]:List (ℕ×ℕ)),s=u.1 → u.2∈S) ∧
    (S.card=2 → ∃z : ℕ,z.Prime ∧ z≠17 ∧ S={17,z} ∧ s∉({3,4,5,6,7,8,11,13}:Finset ℕ) ∧
      (s=1 → z=29 ∧ q=5 ∧ 1024∣n.factorization 29 ∧ ¬5∣a ∧ (¬5∣n.factorization 17 ∧ ¬29∣n.factorization 17) ∧ (∀c∈({17,29}:Finset ℕ),∃r∈n.primeFactors,r∉({2,3,5,17,29}:Finset ℕ) ∧ r%3=1 ∧ n.factorization r=1 ∧ Odd ((r+1).factorization c))) ∧
      (s=2 → z∈({5,19,79,157,41761}:Finset ℕ)) ∧ (s=12 → z=4169729) ∧
      (s=17 → z=330301441) ∧ (s=24 → z=167772161) ∧
      (∀d∈([9,11,13,15,17,19,21,25,29,35,49,59,71,79,103,111,129,163,181,215,219,259,265,271]:List ℕ),¬d∣a) ∧
      (∀u∈([(3,[11,241]),(5,[29,2203,30841,61681]),(7,[15790321]),(23,[11,291280009243618888211558641]),(31,[290657]),(41,[13121]),(61,[41,163,977]),(67,[75041]),(83,[11,43,11953]),(97,[25507121]),(109,[598193]),(113,[9041]),(139,[6673]),(157,[29,3769,7537]),(159,[11]),(179,[11,43,94513]),(197,[72497]),(223,[133801,267601]),(227,[83537]),(233,[11,43,74561]),(277,[11,109,13297]),(293,[9377])]:List (ℕ×List ℕ)),u.1∣a → z∈u.2))

/-- Bound the dyadic index for the forced pair 17, 29 in the first phase. -/
def H2 : Prop :=
  ∃A : ℕ, ∀n : ℕ,
    let a:=padicValNat 2 n
    let s:=padicValNat 2 (n.factorization 17)
    Erdos1052.IsUnitaryPerfect n → (∀p,p∈({17,29}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n) →
    n.factorization 3=1 → a%8=4 → s=1 → 1024∣n.factorization 29 → n.factorization 5=1 →
    (∀p∈n.primeFactors,p%3=2 → n.factorization p%2=1 → p=5) → ¬5∣a → (¬5∣n.factorization 17 ∧ ¬29∣n.factorization 17) →
    (∀c∈({17,29}:Finset ℕ),∃r∈n.primeFactors,r∉({2,3,5,17,29}:Finset ℕ) ∧ r%3=1 ∧ n.factorization r=1 ∧ Odd ((r+1).factorization c)) → (∀d∈([9,11,13,15,17,19,21,25,29,35,49,59,71,79,103,111,129,163,181,215,219,259,265,271]:List ℕ),¬d∣a) → a≤A

/-- Bound the dyadic index for two repeated primes in the other possible phases. -/
def H3 : Prop :=
  ∃A : ℕ, ∀n z q : ℕ,
    let S : Finset ℕ:={17,z}
    let a:=padicValNat 2 n
    let s:=padicValNat 2 (n.factorization 17)
    Erdos1052.IsUnitaryPerfect n → (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → z.Prime → z≠17 → n.factorization 3=1 →
    a%8=4 → Even (n.factorization 17) → n.primeFactors.card%2=1 →
    q∈n.primeFactors → q%9=5 → n.factorization q=1 →
    (∀p∈n.primeFactors,p%3=2 → n.factorization p%2=1 → p=q) →
    (∀p,p.Prime → p%3=2 → p∣2^a+1 → p=q ∨ p∈S) → (q∣2^a+1 → ¬q∣a) → s≠1 → s∉({3,4,5,6,7,8,11,13}:Finset ℕ) →
    (s=2 → z∈({5,19,79,157,41761}:Finset ℕ)) → (s=12 → z=4169729) → (s=17 → z=330301441) → (s=24 → z=167772161) →
    (∀d∈([9,11,13,15,17,19,21,25,29,35,49,59,71,79,103,111,129,163,181,215,219,259,265,271]:List ℕ),¬d∣a) → (∀u∈([(3,[11,241]),(5,[29,2203,30841,61681]),(7,[15790321]),(23,[11,291280009243618888211558641]),(31,[290657]),(41,[13121]),(61,[41,163,977]),(67,[75041]),(83,[11,43,11953]),(97,[25507121]),(109,[598193]),(113,[9041]),(139,[6673]),(157,[29,3769,7537]),(159,[11]),(179,[11,43,94513]),(197,[72497]),(223,[133801,267601]),(227,[83537]),(233,[11,43,74561]),(277,[11,109,13297]),(293,[9377])]:List (ℕ×List ℕ)),u.1∣a → z∈u.2) → a≤A

/-- Bound the dyadic index when there are at least three repeated odd primes. -/
def H4 : Prop :=
  ∃A : ℕ, ∀ (n q : ℕ) (S : Finset ℕ),
    let a:=padicValNat 2 n
    let s:=padicValNat 2 (n.factorization 17)
    Erdos1052.IsUnitaryPerfect n → (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → 3≤S.card → 17∈S → n.factorization 3=1 →
    a%8=4 → Even (n.factorization 17) → n.primeFactors.card%2=1 →
    q∈n.primeFactors → q%9=5 → n.factorization q=1 →
    (∀p∈n.primeFactors,p%3=2 → n.factorization p%2=1 → p=q) →
    (∀p,p.Prime → p%3=2 → p∣2^a+1 → p=q ∨ p∈S) → (q∣2^a+1 → ¬q∣a) → (∀k,17^k∣a → k≤S.card) → (∀c k : ℕ,c.Prime → c≠2 → c%3=2 → c∣17^(2^s)+1 → c^k∣n.factorization 17/2^s → k<S.card) → (∀u∈([(1,29),(4,1801601),(7,3329),(11,52556480513),(12,4169729),(13,65537),(24,167772161)]:List (ℕ×ℕ)),s=u.1 → u.2∈S) →
    (∀u∈([(11,353),(19,1217),(41,13121),(59,1889),(85,1361)]:List (ℕ×ℕ)),u.1∣a → u.2∈S) → a≤A

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2.H2 := by
  rintro restrictions ⟨A,fixed⟩ ⟨B,other⟩ ⟨C,many⟩
  refine ⟨max A (max B C),?_⟩
  intro n hn S kernel floor _ e3 ha m17 even no5 parity witness _ h11 h19 h41 h59 h85
  obtain ⟨q,mq,q9,eq1,unique,cover,once⟩ := witness
  obtain ⟨layers,oddLayers,phases,two⟩ :=
    restrictions n q S hn kernel m17 e3 ha no5 mq q9 eq1 unique cover once
  by_cases pair : S.card=2
  · obtain ⟨z,zp,n17,sz,banned,first,second,twelve,seventeen,last,forbid,cases⟩ := two pair
    by_cases v : padicValNat 2 (n.factorization 17)=1
    · obtain ⟨rfl,rfl,high,off5,offExponent,suppliers⟩ := first v
      subst S
      exact (fixed n hn kernel e3 ha v high eq1 unique off5 offExponent suppliers forbid).trans (le_max_left _ _)
    · subst S
      exact (other n z q hn kernel zp n17 e3 ha even parity mq q9 eq1 unique cover once v
        banned second twelve seventeen last forbid cases).trans ((le_max_left _ _).trans (le_max_right _ _))
  · apply (le_trans · ((le_max_right _ _).trans (le_max_right _ _)))
    apply many n q S hn kernel (by omega) m17 e3 ha even parity mq q9 eq1 unique cover once layers oddLayers phases
    intro u mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl
    · exact h11
    · exact h19
    · exact h41
    · exact h59
    · exact h85

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H2_R2_H2_R1

