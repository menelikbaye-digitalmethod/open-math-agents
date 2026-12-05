import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1

/-! Higher dyadic components of the least repeated odd prime in the thick 991 branch.
H1 isolates exactly two repeated odd primes and excludes both b=2 and b=3. The remaining
fixed-phase bound splits between these rank-two data and three or more repeated odd primes.
The Fermat-divisor bound for rank two is due to BCtopics in PR #69530. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∀ z b : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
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
      M.factorization p+u.factorization p≤n.factorization p) → S.card=2 → 4≤b ∧ z≤12662 ∧
      (∃r∈S, S=({z,r}:Finset ℕ) ∧ 974849≤r ∧ r%3=2 ∧ r∣2^a+1 ∧
        (∀x∈S,x∣2^a+1 ↔ x=r)) ∧
      (∃q∈n.primeFactors, n.factorization q=1 ∧
        (q+1=2*z ∨ q+1=4*z ∨ (z<3200 ∧ q+1=8*z)) ∧
        (z%3=1 → q+1=2*z ∨ (z<3200 ∧ q+1=8*z)) ∧
        (z%3=2 → q+1=4*z))

def H2 : Prop :=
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
      M.factorization p+u.factorization p≤n.factorization p) → S.card=2 → (4≤b ∧ z≤12662 ∧
      (∃r∈S, S=({z,r}:Finset ℕ) ∧ 974849≤r ∧ r%3=2 ∧ r∣2^a+1 ∧
        (∀x∈S,x∣2^a+1 ↔ x=r)) ∧
      (∃q∈n.primeFactors, n.factorization q=1 ∧
        (q+1=2*z ∨ q+1=4*z ∨ (z<3200 ∧ q+1=8*z)) ∧
        (z%3=1 → q+1=2*z ∨ (z<3200 ∧ q+1=8*z)) ∧
        (z%3=2 → q+1=4*z))) → a≤A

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
      M.factorization p+u.factorization p≤n.factorization p) → 3≤S.card → a≤A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro two higher many z b
  obtain ⟨A,hA⟩ := higher z b
  obtain ⟨B,hB⟩ := many z b
  refine ⟨max A B,?_⟩
  intro n S
  dsimp only
  intro zp lo up good hs mz minz cap geo adm thick div allN small known rank lb ub u ou eu pos oddM md len vals
  by_cases card : S.card=2
  · exact (hA n S zp lo up good hs mz minz cap geo adm thick div allN small known rank lb ub u ou eu pos oddM md len vals card
      (two z b n S zp lo up good hs mz minz cap geo adm thick div allN small known rank lb ub u ou eu pos oddM md len vals card)).trans (Nat.le_max_left A B)
  · have more : 3≤S.card := by omega
    exact (hB n S zp lo up good hs mz minz cap geo adm thick div allN small known rank lb ub u ou eu pos oddM md len vals more).trans (Nat.le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
