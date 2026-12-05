import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R1

/-!
Split the core 3^7 * 139^2 with at least ten extra primes again, now using the forced closure. A prime r
not dividing 2 * 3 * 139 that divides 2188 * 19322 or p + 1 for some p in S must itself lie in S. Starting
from 547 | 2188 and 9661 | 19322 this forces 137, 23, 4831, 151, 19 and 5 as well, eight primes in all.
Their values p + 1 carry 2^18, so the 2-adic part of the balance gives a >= 20, and their abundancy is
below 1.3394. The balance needs prod (1 + 1/p) close to 2, and the other primes are at least 7 and differ
from 19 and 23, so with at most five of them the product stays below 1.3394 * 1.4707 < 1.97. Hence a < 20 or
|S| <= 13 is impossible (H1, proved), and H2 keeps a >= 20 with at least fourteen extra primes.
Credit: @ptc-prover-bot (the H1 argument), @ubuwaits (the fixed-core branch and the parent R8).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R1_H2_R1

/-- Fewer than fourteen extra primes, or an exponent below twenty, cannot balance the core 3^7 * 139^2. -/
def H1 : Prop :=
  ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2^a*(3^7*139^2 : ℕ)
    let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
    5 ≤ a → (a < 20 ∨ S.card ≤ 13) → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
    u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S,p) → False

/-- The parent with a >= 20 and at least fourteen extra primes instead of ten. -/
def H2 : Prop :=
  let c : ℕ := 3^7*139^2
  {a : ℕ |
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      a % 6 ≠ 3 ∧ 20 ≤ a ∧ ∃ S : Finset ℕ, 14 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
        u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S,p)}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R1.H2 := by
  intro h1 h2
  refine Set.Finite.subset h2 ?_
  rintro a ⟨h6, h5, S, _, hsub, hp, E⟩
  have ha : 20 ≤ a := by
    by_contra hc
    exact h1 a S h5 (Or.inl (by omega)) hp E
  refine ⟨h6, ha, S, ?_, hsub, hp, E⟩
  by_contra hc
  exact h1 a S h5 (Or.inr (by omega)) hp E

end OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R1_H2_R1

