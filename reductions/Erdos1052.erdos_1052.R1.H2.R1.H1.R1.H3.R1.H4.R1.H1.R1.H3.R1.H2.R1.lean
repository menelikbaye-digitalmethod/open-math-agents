import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1

/-!
In the branch with an odd-exponent supplier congruent to 19 modulo 30, count
prime divisors that are quadratic nonresidues modulo five. Distinct ternary
layers, the five component, and both Aurifeuillean halves of the binary
component draw on the same supply. Each prime contributes to at most three
components and its total contribution is bounded by its valuation in n.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1

/-- Arithmetic constraints on the primes supplied by the three components. -/
def H1 : Prop :=
  ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n → 5 ∈ n.primeFactors → q ∈ n.primeFactors →
    q%30=19 → Odd (n.factorization q) → n.factorization 2%4=2 →
    (∀ r ∈ n.primeFactors, r%3=2 → n.factorization r%2=0) →
    let e := n.factorization q
    let f := n.factorization 5
    let a := n.factorization 2
    let b : ℕ := if a%40=22 ∨ a%40=38 then 2 else if a%20=6 ∨ a%20=14 then 1 else 0
    (e.factorization 3 + 1 + b ≤
      ∑ r ∈ n.primeFactors.filter (fun r => r≠2 ∧ (r%5=2 ∨ r%5=3)), min 3 (n.factorization r)) ∧
    (∀ j : ℕ, 3^j ∣ e → j ≤ (n.primeFactors.filter fun r => (r%30=7 ∨ r%30=13) ∧
      Odd ((q^e+1).factorization r) ∧
      (Even (n.factorization r) → ∃ s ∈ n.primeFactors, s≠q ∧ r ∣ s^n.factorization s+1)).card) ∧
    (∃ r ∈ n.primeFactors, r≠2 ∧ (r%5=2 ∨ r%5=3) ∧ Odd ((5^f+1).factorization r) ∧
      (r-1).factorization 2 = f.factorization 2 + 1 ∧
      (Even (n.factorization r) → ∃ s ∈ n.primeFactors, s≠5 ∧ r ∣ s^n.factorization s+1)) ∧
    (f.factorization 2 ∈ ({3,7,9,11,15,19} : Finset ℕ) →
      ∃ r ∈ n.primeFactors, r≠2 ∧ r%3=2 ∧ (r%5=2 ∨ r%5=3) ∧ r^2 ∣ n)

/-- The remaining uniform valuation bound, with the shared capacity and
the five-component phase restrictions available to the supplier. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    ¬ 3 ∣ n → 126 ≤ padicValNat 2 n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → n.factorization p = 1 → p % 3 = 1) →
    (∀ q ∈ n.primeFactors, q % 3 = 2 → n.factorization q % 2 = 0) →
    (∃ z ∈ S, z % 3 = 2 ∧ z ∣ 2 ^ padicValNat 2 n + 1) →
    n.primeFactors.card % 2 = 1 →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    ¬ 5 ^ 2 ∣ 2 ^ padicValNat 2 n + 1 → 5 ∈ S →
    (∃ q ∈ S, q ≠ 5 ∧ 5 ∣ 1 + q ^ n.factorization q ∧
      q % 30 = 19 ∧ n.factorization q % 2 = 1 ∧ 3 ≤ n.factorization q ∧
      (∀ j : ℕ, 5^j ∣ n.factorization q →
        j+2 ≤ S.card ∧ ∃ U : Finset ℕ, U ⊆ S ∧ q ∉ U ∧ U.card = j+1 ∧
          ∀ r ∈ U, r % 3 = 2 ∧ r ∣ 1+q^n.factorization q) ∧
      (let e := n.factorization q
      let f := n.factorization 5
      let a := n.factorization 2
      let b : ℕ := if a%40=22 ∨ a%40=38 then 2 else if a%20=6 ∨ a%20=14 then 1 else 0
      (e.factorization 3 + 1 + b ≤
        ∑ r ∈ n.primeFactors.filter (fun r => r≠2 ∧ (r%5=2 ∨ r%5=3)), min 3 (n.factorization r)) ∧
      (∀ j : ℕ, 3^j ∣ e → j ≤ (n.primeFactors.filter fun r => (r%30=7 ∨ r%30=13) ∧
        Odd ((q^e+1).factorization r) ∧
        (Even (n.factorization r) → ∃ s ∈ n.primeFactors, s≠q ∧ r ∣ s^n.factorization s+1)).card) ∧
      (∃ r ∈ n.primeFactors, r≠2 ∧ (r%5=2 ∨ r%5=3) ∧ Odd ((5^f+1).factorization r) ∧
        (r-1).factorization 2 = f.factorization 2 + 1 ∧
        (Even (n.factorization r) → ∃ s ∈ n.primeFactors, s≠5 ∧ r ∣ s^n.factorization s+1)) ∧
      (f.factorization 2 ∈ ({3,7,9,11,15,19} : Finset ℕ) →
        ∃ r ∈ n.primeFactors, r≠2 ∧ r%3=2 ∧ (r%5=2 ∨ r%5=3) ∧ r^2 ∣ n))) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1.H2 := by
  rintro phase ⟨A,bound⟩
  refine ⟨A,?_⟩
  intro n perfect S desc hc bad n3 lower simple parity seed cards suppliers a4 a20 n25 h5
  rintro ⟨q,hq,ne5,feeds,res,odd,large,support⟩
  have mem (p : ℕ) (h : p∈S) : p∈n.primeFactors := by
    obtain ⟨pr,_,sq⟩ := (desc p).mp h
    exact Nat.mem_primeFactors.mpr ⟨pr,(dvd_pow_self p (by decide : (2:ℕ)≠0)).trans sq,perfect.2.ne'⟩
  have a4' : n.factorization 2%4=2 := by rwa [Nat.factorization_def n Nat.prime_two]
  exact bound n perfect S desc hc bad n3 lower simple parity seed cards suppliers a4 a20 n25 h5
    ⟨q,hq,ne5,feeds,res,odd,large,support,phase n q perfect (mem 5 h5) (mem q hq)
      res (Nat.odd_iff.mpr odd) a4' parity⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1

