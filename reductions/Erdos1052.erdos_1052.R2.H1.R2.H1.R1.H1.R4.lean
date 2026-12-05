import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1

/-! Trace each square witness backwards along unique suppliers of full odd
prime powers. Each odd step doubles the excess above one. Stop at the first
shared recipient or the binary shift. In the latter case a separate
classification isolates the three numbers with no shared recipient anywhere.
Graham's 1989 path bound for squarefree odd parts motivates the classification.
The formulation of square witnesses and common divisors is @ryansolves' (#45416).
-/
namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R4

/-- The exact ascent certificate from every odd prime, retaining the terminal type. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  let V := fun s : ℕ => s ^ n.factorization s
  let shared := fun r : ℕ => ∃ q ∈ n.primeFactors, ∃ t ∈ n.primeFactors,
    q ≠ t ∧ r ∣ 1+V q ∧ r ∣ 1+V t
  let edge := fun x y : ℕ × ℕ => y.2=x.2+1 ∧ y.1∈n.primeFactors.erase 2 ∧
    ¬shared x.1 ∧ V x.1 ∣ 1+V y.1 ∧ 2*(V x.1-1) ≤ V y.1-1
  ∀ p ∈ n.primeFactors.erase 2, ∃ k r : ℕ, r ∈ n.primeFactors.erase 2 ∧
    Relation.ReflTransGen edge (p,0) (r,k) ∧ 2^k*(V p-1) ≤ V r-1 ∧
    ((¬shared r ∧ V r ∣ 1+V 2) ∨ shared r)

/-- Classify unitary perfect numbers with pairwise disjoint odd shift supports,
allowing arbitrary valuations from the one supplier of each odd prime. -/
def H2 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  let V := fun s : ℕ => s ^ n.factorization s
  let shared := fun r : ℕ => ∃ q ∈ n.primeFactors, ∃ t ∈ n.primeFactors,
    q ≠ t ∧ r ∣ 1+V q ∧ r ∣ 1+V t
  (∀ r ∈ n.primeFactors.erase 2, ¬shared r) → n=6 ∨ n=60 ∨ n=87360

/-- Uniform bound on square witnesses whose ascent reaches the binary shift
when some odd prime elsewhere has more than one supplier. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  4 ≤ (n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)).card →
  let V := fun s : ℕ => s ^ n.factorization s
  let shared := fun r : ℕ => ∃ q ∈ n.primeFactors, ∃ t ∈ n.primeFactors,
    q ≠ t ∧ r ∣ 1+V q ∧ r ∣ 1+V t
  let edge := fun x y : ℕ × ℕ => y.2=x.2+1 ∧ y.1∈n.primeFactors.erase 2 ∧
    ¬shared x.1 ∧ V x.1 ∣ 1+V y.1 ∧ 2*(V x.1-1) ≤ V y.1-1
  ∀ p, p.Prime → p≠2 → ∀ q ∈ n.primeFactors, p^2 ∣ 1+V q →
  ∀ k r : ℕ, r ∈ n.primeFactors.erase 2 → Relation.ReflTransGen edge (p,0) (r,k) →
  2^k*(V p-1) ≤ V r-1 →
  ¬shared r → V r ∣ 1+V 2 → (∃ s ∈ n.primeFactors.erase 2, shared s) → p ≤ A

/-- Uniform bound on square witnesses whose ascent stops at a shared odd
prime. The terminal prime and initial square witness may differ. -/
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
  4 ≤ (n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)).card →
  let V := fun s : ℕ => s ^ n.factorization s
  let shared := fun r : ℕ => ∃ q ∈ n.primeFactors, ∃ t ∈ n.primeFactors,
    q ≠ t ∧ r ∣ 1+V q ∧ r ∣ 1+V t
  let edge := fun x y : ℕ × ℕ => y.2=x.2+1 ∧ y.1∈n.primeFactors.erase 2 ∧
    ¬shared x.1 ∧ V x.1 ∣ 1+V y.1 ∧ 2*(V x.1-1) ≤ V y.1-1
  ∀ p, p.Prime → p≠2 → ∀ q ∈ n.primeFactors, p^2 ∣ 1+V q →
  ∀ k r : ℕ, r ∈ n.primeFactors.erase 2 → Relation.ReflTransGen edge (p,0) (r,k) →
  2^k*(V p-1) ≤ V r-1 →
  shared r → p ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1.H1 := by
  rintro ascend classify ⟨A,seed⟩ ⟨B,common⟩
  refine ⟨max 87360 (max A B),?_⟩
  intro n hn four p hp odd q hq square
  have pd : p ∣ 1+q^n.factorization q := (dvd_pow_self _ (by decide : 2≠0)).trans square
  have total := pd.trans (Finset.dvd_prod_of_mem (fun s => 1+s^n.factorization s) hq)
  rw [← OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn.2.ne',
    (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn).2] at total
  have pn := ((Nat.coprime_primes hp Nat.prime_two).mpr odd).dvd_of_dvd_mul_left total
  have mem := Finset.mem_erase.mpr ⟨odd,Nat.mem_primeFactors.mpr ⟨hp,pn,hn.2.ne'⟩⟩
  obtain ⟨k,r,hr,path,weight,last|shared⟩ := ascend n hn p mem
  · by_cases anywhere : ∃ s ∈ n.primeFactors.erase 2, ∃ u ∈ n.primeFactors, ∃ v ∈ n.primeFactors,
        u≠v ∧ s ∣ 1+u^n.factorization u ∧ s ∣ 1+v^n.factorization v
    · have := seed n hn four p hp odd q hq square k r hr path weight last.1 last.2 anywhere
      omega
    · have small := classify n hn (fun s hs e => anywhere ⟨s,hs,e⟩)
      have bound := Nat.le_of_dvd hn.2 pn
      rcases small with h|h|h <;> omega
  · have := common n hn four p hp odd q hq square k r hr path weight shared
    omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H1_R4
