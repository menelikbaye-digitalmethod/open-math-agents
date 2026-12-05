import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1_H2_R1_H3_R1

/-! The finite five-prime classification, split along the path-weight search.

The weighted forest search of the four-prime exclusion, rerun with five repeated
primes, refutes every branch except those containing 11, 17 and 19.  `H1` and `H2`
record what that search certifies; `H3` and `H4` are the branches it leaves open:
twenty explicit five-sets, and the three families through 41, 53 or 79. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1_H2_R1_H3_R1_H2_R1
open Finset

/-- The prime 7 is not repeated, and 13 divides `n` exactly once. -/
def H1 : Prop :=
  ∀ (n : ℕ) (S : Finset ℕ), Erdos1052.IsUnitaryPerfect n →
    n.factorization 3=1 → ¬5∣n → padicValNat 2 n%2=1 →
    (∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → S.card=5 →
    (∀ p∈S,p<1000000) → 7∉S ∧ 13∉S ∧ 13∣n

/-- The search forces 11, 17, 19 and leaves three families and twenty pairs. -/
def H2 : Prop :=
  ∀ (n : ℕ) (S : Finset ℕ), Erdos1052.IsUnitaryPerfect n →
    n.factorization 3=1 → ¬5∣n → padicValNat 2 n%2=1 →
    (∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → S.card=5 →
    (∀ p∈S,p<1000000) → 7∉S → 13∉S → 13∣n →
    11∈S ∧ 17∈S ∧ 19∈S ∧ ((41∈S ∨ 53∈S ∨ 79∈S) ∨
      (23∈S ∧ (29∈S ∨ 47∈S ∨ 71∈S ∨ 83∈S ∨ 97∈S ∨ 139∈S ∨ 181∈S ∨ 229∈S)) ∨
      (29∈S ∧ (47∈S ∨ 83∈S ∨ 97∈S ∨ 181∈S ∨ 229∈S)) ∨
      (47∈S ∧ (83∈S ∨ 97∈S ∨ 181∈S)) ∨
      (83∈S ∧ (97∈S ∨ 181∈S ∨ 229∈S)) ∨ (97∈S ∧ 181∈S))

/-- None of the twenty explicit five-sets avoiding 41, 53 and 79 occurs. -/
def H3 : Prop :=
  ∀ (n : ℕ) (S : Finset ℕ), Erdos1052.IsUnitaryPerfect n →
    n.factorization 3=1 → ¬5∣n → padicValNat 2 n%2=1 →
    (∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → S.card=5 → 13∣n →
    11∈S → 17∈S → 19∈S →
    ((23∈S ∧ (29∈S ∨ 47∈S ∨ 71∈S ∨ 83∈S ∨ 97∈S ∨ 139∈S ∨ 181∈S ∨ 229∈S)) ∨
      (29∈S ∧ (47∈S ∨ 83∈S ∨ 97∈S ∨ 181∈S ∨ 229∈S)) ∨
      (47∈S ∧ (83∈S ∨ 97∈S ∨ 181∈S)) ∨
      (83∈S ∧ (97∈S ∨ 181∈S ∨ 229∈S)) ∨ (97∈S ∧ 181∈S)) → False

/-- The families through 41, 53 or 79 reduce to the two candidate sets. -/
def H4 : Prop :=
  ∀ (n : ℕ) (S : Finset ℕ), Erdos1052.IsUnitaryPerfect n →
    n.factorization 3=1 → ¬5∣n → padicValNat 2 n%2=1 →
    (∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → S.card=5 →
    (∀ p∈S,p<1000000) → 7∉S → 13∉S → 13∣n →
    11∈S → 17∈S → 19∈S → (41∈S ∨ 53∈S ∨ 79∈S) →
    (S={11,17,19,41,79} ∨ S={11,17,19,53,79})

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 n S hn hv3 hn5 ha hS hc hlt
  obtain ⟨h7, h13, h13n⟩ := h1 n S hn hv3 hn5 ha hS hc hlt
  obtain ⟨h11, h17, h19, hfam | hpair⟩ := h2 n S hn hv3 hn5 ha hS hc hlt h7 h13 h13n
  · exact h4 n S hn hv3 hn5 ha hS hc hlt h7 h13 h13n h11 h17 h19 hfam
  · exact (h3 n S hn hv3 hn5 ha hS hc h13n h11 h17 h19 hpair).elim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R3_H2_R1_H2_R1_H3_R1_H2_R1
