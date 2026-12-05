import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H4_R1

/-! In the indirect 43 branch, only chains whose ordinary prime and all odd
prime divisors of its shift are one modulo three can contribute unbounded
support. The symmetric balance bounds all denominators once this count is fixed. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H4_R1_H3_R1

open Finset

/-- Primes outside the indicated class or with an exceptional shift can use
at most sixteen positions. Bounding the remaining count controls every factor. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
    (∀ p ∈ S, p.Prime ∧ p ≠ 3) →
    (S.filter (fun p => p % 3 = 1 ∧ ¬(∃ r ∈ (p + 1).primeFactors, r ≠ 2 ∧ r % 3 = 2))).card ≤ k →
    (2^a + 1) * 2^19 * (∏ p ∈ S, (p+1)) =
      2^(a+1) * (3^8 * 43) * (∏ p ∈ S, p) →
    2^a ≤ B ∧ ∀ p ∈ S, p ≤ B

/-- Bound the number of clean denominators in the indirect supplier branch. -/
def H2 : Prop :=
  ∃M:ℕ, ∀(a q:ℕ)(V:Finset ℕ),
    let K := (q+1)/43
    let P := (K.primeFactors.erase 2).erase 3
    let B (u:ℕ) (W:Finset ℕ) := (2^u+1)*2^19*K*(∏p∈W,(p+1))=2^(u+1)*(3^8*q)*(∏p∈W,p)
    q.Prime → (q=1031 ∨ 2063≤q) → 43∣q+1 → ¬43∣(q+1)/43 → ¬11∣q+1 →
    16≤a →
    (∀ d∈((({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ)∪({2,4,16} : Finset ℕ))∪({9,11,13,15,17,19,21,41,73,88,89,107,113,136,137,159,173,181,200,213,227,232,233,237,239,241,248,263,271,283,293,296,301,305,309,311,327,329,331,337,344,367,373,381,395,397} : Finset ℕ)), a%(2*d)≠d) →
    (Odd a ∨ 1048576∣a) →
    (∀p∈V,p.Prime ∧ p∉({2,3,5,7,11,13,17,19,43,103,257,617,773,398581}:Finset ℕ) ∧ p≠q) →
    (¬11∣2^a+1 ∧ ¬43∣2^a+1) →
    B a V →
    (∀p∈V,¬11∣p+1 ∧ ¬43∣p+1) → (23∈V ∨ 31∈V ∨ 47∈V) → 
    (q+1=43*2^(K.factorization 2)*3^(K.factorization 3)*(∏r∈P,r) ∧
      (∀r∈P,r∈V ∧ K.factorization r=1 ∧ ¬r∣2^a+1 ∧ ∀p∈V,¬r∣p+1) ∧
      (let m:=P.card-(8-K.factorization 3-(2^a+1).factorization 3); 2^(m*(m+3))≤∏r∈P,r) ∧
      (∀u t:ℕ,14≤u → u<a → a=u*t → Odd t → (∃W⊆V,B u W) ∧ (q∣2^a+1 ↔ q∣2^u+1))) →
    (¬q∣2^a+1 ∧ (∃g∈V,q∣g+1 ∧ 2*q≤g+1) ∧
      (q%840=191 → ∃x∈insert q V,∃y∈V,
        Relation.ReflTransGen (fun v w:ℕ=>w∈insert q V ∧ ∃h:ℕ,w+1=2^h*v) q x ∧
        (x=q ∨ x%120=103) ∧ x<y ∧ (3*x∣y+1 ∨ ∃p∈V,p≠x ∧ p*x∣y+1))) → ((insert q V).filter (fun p => p % 3 = 1 ∧ ¬(∃ r ∈ (p + 1).primeFactors, r ≠ 2 ∧ r % 3 = 2))).card ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H4_R1.H3 := by
  intro compact
  rintro ⟨K, count⟩
  obtain ⟨M, cap⟩ := compact K
  refine ⟨M, ?_⟩
  intro a q V
  dsimp only
  intro qp sizes edge no43 no11 floor sieve phase ordinary seed bal shifts present ledger indirect
  have cleanCount := count a q V qp sizes edge no43 no11 floor sieve phase ordinary seed
    bal shifts present ledger indirect
  have fresh : q ∉ V := fun h => (ordinary q h).2.2 rfl
  let S := insert q V
  have prime : ∀ p ∈ S, p.Prime ∧ p ≠ 3 := by
    intro p hp
    rcases mem_insert.mp hp with rfl | h
    · exact ⟨qp, by rcases sizes with eq | le <;> omega⟩
    · refine ⟨(ordinary _ h).1, ?_⟩
      rintro rfl
      exact (ordinary _ h).2.1 (by decide)
  have normal : (2^a+1)*2^19*(∏ p ∈ S,(p+1)) =
      2^(a+1)*(3^8*43)*(∏ p ∈ S,p) := by
    simp only [S, prod_insert fresh]
    calc
      _ = ((2^a+1)*2^19*(∏ p ∈ V,(p+1)))*(q+1) := by ring
      _ = ((2^a+1)*2^19*(∏ p ∈ V,(p+1)))*(((q+1)/43)*43) := by
        rw [Nat.div_mul_cancel edge]
      _ = 43*((2^a+1)*2^19*((q+1)/43)*(∏ p ∈ V,(p+1))) := by ring
      _ = _ := by rw [bal]; ring
  exact (Nat.le_of_lt (Nat.lt_two_pow_self (n := a))).trans (cap a S prime cleanCount normal).1

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H4_R1_H3_R1
