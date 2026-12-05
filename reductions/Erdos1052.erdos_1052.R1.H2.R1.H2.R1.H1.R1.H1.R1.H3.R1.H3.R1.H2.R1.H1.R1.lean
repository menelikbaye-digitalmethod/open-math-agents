import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1

/-!
# A second repeated prime below the simple quadratic companion

H1 asserts that at least three odd primes repeat and locates an additional
one between max(z+1,19231) and (z²+3)/4. This prime fails one of the two
residue conditions of a binary carrier. Its proof uses a finite chain of
ordinary successor divisors starting at the simple quadratic companion.
H2 is the original exponent bound with both restrictions on the repeated
primes. The structural statement H1 is proved separately.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
def H1 : Prop :=
  ∀ z : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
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
    (S.card=2 → ∃r∈S,z<r ∧ r∣2^a+1 ∧ r%3=2 ∧ 256∣r-1 ∧ Even (n.factorization r)) → 3≤S.card ∧ (∃q∈S,z<q ∧ 19231≤q ∧ q≤(z^2+3)/4 ∧ (q%3≠2 ∨ q%256≠1))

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
    P.Prime → P∣n → 2≤S.card → n.factorization P=1 → ¬P∣u →
    (∀r∈n.primeFactors,r≠z → ¬P∣r^n.factorization r+1) →
    let m:=(z-1)/2
    let W:=m^2+m+1
    W∣n → (∀q : ℕ,q.Prime → q∣W → q%3=1) →
    (∀q : ℕ,q.Prime → q<1899 → q∣W → (q=19 ∨ q=991 ∨ q=1783) ∧ ¬q^2∣W) →
    (S.card=2 → ∃r∈S,z<r ∧ r∣2^a+1 ∧ r%3=2 ∧ 256∣r-1 ∧ Even (n.factorization r)) → 3≤S.card → (∃q∈S,z<q ∧ 19231≤q ∧ q≤(z^2+3)/4 ∧ (q%3≠2 ∨ q%256≠1)) → a≤A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro locate bounded z
  obtain ⟨A,cap⟩ := bounded z
  refine ⟨A,?_⟩
  intro n S
  dsimp only
  intro zp lo hi hu reps zm minz card geo adm thick binary ext small fixed u uo ze pp pd atLeastTwo pe noPu exclusive wdiv wprime hw other
  obtain ⟨three,q⟩ := locate z n S zp lo hi hu reps zm minz card geo adm thick binary ext small fixed u uo ze pp pd atLeastTwo pe noPu exclusive wdiv wprime hw other
  exact cap n S zp lo hi hu reps zm minz card geo adm thick binary ext small fixed u uo ze pp pd atLeastTwo pe noPu exclusive wdiv wprime hw other three q
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1
