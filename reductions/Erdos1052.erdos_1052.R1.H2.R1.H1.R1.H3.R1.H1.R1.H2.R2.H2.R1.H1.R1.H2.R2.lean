import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R1

/-! The binary shift and the odd halves of all even-power shifts consume only
prime powers congruent to one modulo four. The fixed suppliers at 3 and 19
consume two further factors, 61 and 5. Clearing that common budget leaves two
possible dominant quantities: the number of even-exponent 1 mod 4 components,
and the product of the repeated odd-exponent 1 mod 4 components. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R2

open Finset

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 24 ≤ padicValNat 2 n →
    n.factorization 3 = 5 → 61^2 ∣ n → 4 ∣ padicValNat 2 n →
    (∀ p : ℕ, (p.Prime ∧ 5 ≤ p ∧ n.factorization p = 1) ↔
      p ∈ ({5,7,11,13,17,19,23,31,37} : Finset ℕ)) →
    let k := (n.primeFactors.filter (fun p => p%4=1 ∧ Even (n.factorization p))).card
    let M := ∏ p ∈ n.primeFactors.filter (fun p => p%4=1 ∧ 3≤n.factorization p ∧ Odd (n.factorization p)), p^n.factorization p
    let D := ∏ p ∈ n.primeFactors.filter (fun p => p%4=3 ∧ Even (n.factorization p)), (1+p^n.factorization p)/2
    305 * (2^padicValNat 2 n+1) * D ≤ 40885 * 2^k * M

/-- Count-dominant branch. The even 3 mod 4 shifts offset the squared count cost. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 24 ≤ padicValNat 2 n →
    n.factorization 3 = 5 → 61^2 ∣ n → 4 ∣ padicValNat 2 n →
    (∀ p : ℕ, (p.Prime ∧ 5 ≤ p ∧ n.factorization p = 1) ↔
      p ∈ ({5,7,11,13,17,19,23,31,37} : Finset ℕ)) →
    ∀ q : ℕ, q.Prime → 37 < q → q % 8 = 1 → n.factorization q % 2 = 0 →
      (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)).factorization q % 2 = 1 →
    let k := (n.primeFactors.filter (fun p => p%4=1 ∧ Even (n.factorization p))).card
    let M := ∏ p ∈ n.primeFactors.filter (fun p => p%4=1 ∧ 3≤n.factorization p ∧ Odd (n.factorization p)), p^n.factorization p
    let D := ∏ p ∈ n.primeFactors.filter (fun p => p%4=3 ∧ Even (n.factorization p)), (1+p^n.factorization p)/2
    M ≤ 2^k → (2^k)^2 ≤ C*D

/-- Odd-power-dominant branch. Only the repeated odd 1 mod 4 prime powers
occur on the left; the denominator remains available at full strength. -/
def H3 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 24 ≤ padicValNat 2 n →
    n.factorization 3 = 5 → 61^2 ∣ n → 4 ∣ padicValNat 2 n →
    (∀ p : ℕ, (p.Prime ∧ 5 ≤ p ∧ n.factorization p = 1) ↔
      p ∈ ({5,7,11,13,17,19,23,31,37} : Finset ℕ)) →
    ∀ q : ℕ, q.Prime → 37 < q → q % 8 = 1 → n.factorization q % 2 = 0 →
      (∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p)).factorization q % 2 = 1 →
    let k := (n.primeFactors.filter (fun p => p%4=1 ∧ Even (n.factorization p))).card
    let M := ∏ p ∈ n.primeFactors.filter (fun p => p%4=1 ∧ 3≤n.factorization p ∧ Odd (n.factorization p)), p^n.factorization p
    let D := ∏ p ∈ n.primeFactors.filter (fun p => p%4=3 ∧ Even (n.factorization p)), (1+p^n.factorization p)/2
    2^k < M → M^2 ≤ C*D

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R1.H2 := by
  rintro geom ⟨C,evenBound⟩ ⟨L,oddBound⟩
  refine ⟨40885*max C L,?_⟩
  intro n h hi h3 h61 four simple q pq qlo q8 qe qo
  let k := (n.primeFactors.filter (fun p => p%4=1 ∧ Even (n.factorization p))).card
  let M := ∏ p ∈ n.primeFactors.filter (fun p => p%4=1 ∧ 3≤n.factorization p ∧ Odd (n.factorization p)), p^n.factorization p
  let E := n.primeFactors.filter (fun p => p%4=3 ∧ Even (n.factorization p))
  let D := ∏ p ∈ E, (1+p^n.factorization p)/2
  have hD : 0<D := by
    apply prod_pos
    intro p mp
    have := pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp mp).1).pos (n.factorization p)
    omega
  have geom' : 305*(2^padicValNat 2 n+1)*D ≤ 40885*2^k*M := geom n h hi h3 h61 four simple
  have product : 2^k*M ≤ max C L * D := by
    by_cases a : M ≤ 2^k
    · have e : (2^k)^2≤C*D := evenBound n h hi h3 h61 four simple q pq qlo q8 qe qo a
      rw [pow_two] at e
      exact (Nat.mul_le_mul_left _ a).trans (e.trans
        (Nat.mul_le_mul_right D (le_max_left C L)))
    · have e : M^2≤L*D := oddBound n h hi h3 h61 four simple q pq qlo q8 qe qo (by omega : 2^k<M)
      rw [pow_two] at e
      exact (Nat.mul_le_mul_right _ (by omega : 2^k≤M)).trans (e.trans
        (Nat.mul_le_mul_right D (le_max_right C L)))
  have ht : n.factorization 2 = padicValNat 2 n := Nat.factorization_def _ Nat.prime_two
  have m2 : 2∈n.primeFactors := Finsupp.mem_support_iff.mpr (by omega : n.factorization 2≠0)
  have eq := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h
  rw [←Finset.mul_prod_erase _ _ m2, ht,add_comm 1] at eq
  have nz : (∏ p∈n.primeFactors.erase 2, (1+p^n.factorization p))≠0 :=
    prod_ne_zero_iff.mpr fun _ _ => by positivity
  have val := congrArg (fun v : ℕ => v.factorization q) eq
  have ne : 2≠q := by omega
  simp only [Nat.factorization_mul (by positivity : 2^padicValNat 2 n+1≠0) nz,
    Nat.factorization_mul (by decide : (2:ℕ)≠0) h.2.ne',Finsupp.add_apply,
    Nat.Prime.factorization Nat.prime_two,Finsupp.single_apply,if_neg ne,zero_add] at val
  have qd : q ∣ 2^padicValNat 2 n+1 := by
    by_contra nd
    rw [Nat.factorization_eq_zero_of_not_dvd nd,zero_add] at val
    omega
  have le := Nat.le_of_dvd (by positivity) qd
  apply Nat.le_of_mul_le_mul_right _ hD
  calc
    q*D ≤ (305*(2^padicValNat 2 n+1))*D := Nat.mul_le_mul_right _ (by omega)
    _ ≤ 40885*2^k*M := geom'
    _ ≤ (40885*max C L)*D := by simpa only [mul_assoc] using Nat.mul_le_mul_left 40885 product

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R2
