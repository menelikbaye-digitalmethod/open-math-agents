import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2
-- Credit: @JacksonAHannan

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1

open Finset

/-- Every surviving binary source transfers the same explicit divisor to n. -/
def H1 : Prop :=
  ∀ (z n : ℕ) (S : Finset ℕ), z.Prime → 2622 ≤ z → z < 250100 →
    Erdos1052.IsUnitaryPerfect n →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) → (∀ p ∈ S, z ≤ p) →
    128 ∣ padicValNat 2 n →
    (∀ q ∈ ([3,5,7,19,31,223,991,1783] : List ℕ), q ∣ n) →
    ((z^2+1)/2).Prime → (z^2+1)/2 ∣ 2^(padicValNat 2 n)+1 →
    z = 40961 ∧ (2^52431360+1 : ℕ) ∣ n

/-- Nineteen distinct repeated prime divisors give this rational upper bound. -/
def H2 : Prop :=
  ∀ (n : ℕ) (S : Finset ℕ), Erdos1052.IsUnitaryPerfect n →
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    40961 ∈ S → 838901761 ∈ S → (∀ p ∈ S, 40961 ≤ p) → S.card ≤ 20 →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q ∈ ([2,3,5,7,19,31,223,991,1783] : List ℕ)) →
    (∀ q ∈ ([3,5,7,19,31,223,991,1783] : List ℕ), q ∣ n) →
    (2^52431360+1 : ℕ) ∣ n →
    (∏ p ∈ S, (1 + 5 / (p : ℚ))) ≤ 100033 / 100000

/-- Bound the exponent when every incoming factor of the companion is supplied by odd primes. -/
def H3 : Prop := ∀ z : ℕ, ∃ A : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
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
    1+u.factorization P≤n.factorization P → (¬ P ∣ 2^a + 1) → a≤A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro transfer smallMass oddSources
  dsimp only [H1, H2, H3, OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2] at *
  intro z
  obtain ⟨A, hA⟩ := oddSources z
  refine ⟨A, ?_⟩
  intro n S hz lo hi good hs hzS least card lower upper mass ha allN small seeds
  intro u hu expo hP divides mem three valuation supply
  apply hA n S hz lo hi good hs hzS least card lower upper mass ha allN small seeds
    u hu expo hP divides mem three valuation supply
  intro binary
  obtain ⟨rfl, fixed⟩ := transfer z n S hz lo hi good hs least ha seeds hP binary
  have companion : ((40961 : ℕ)^2 + 1)/2 = 838901761 := by norm_num
  rw [companion] at mem
  have bound := smallMass n S good hs hzS mem least card small seeds fixed
  have thresholds : (100033 / 100000 : ℚ) ≤ 2501 / 2500 := by norm_num
  exact (not_lt_of_ge (bound.trans thresholds)) mass

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
