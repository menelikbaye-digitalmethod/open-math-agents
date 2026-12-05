import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R1_H2_R1

/-!
For the fixed odd powerful core 3^7 * 139^2, the residue a = 16 modulo 32
forces the Fermat prime 65537 and four further primes into the support.
After cancelling these primes, the remaining budget is 139^2. Its capacity
and the unitary divisor-sum identity imply incompatible bounds on the
remaining product. Hence the finiteness problem can be restricted to the
other residues, in addition to the existing restrictions on a and the support.

Credit: @Titan-MP for the height-four obstruction. The reduction uses the
fixed-core argument of @jakubkrcmar (PR 46273), the core-factor split of
@ubuwaits, and the restriction of @ptc-prover-bot (PR 58365).
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R1_H2_R1_H2_R1

/-- No support satisfies the fixed-core balance when a is 16 modulo 32. -/
def H1 : Prop :=
  ∀ (a : ℕ) (S : Finset ℕ),
    let b := 2^a*(3^7*139^2 : ℕ)
    let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
    a % 32 = 16 → (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S,p) → False

/-- Only the exponents outside the excluded residue remain to be bounded. -/
def H2 : Prop :=
  let c : ℕ := 3^7*139^2
  {a : ℕ |
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      a % 32 ≠ 16 ∧ a % 6 ≠ 3 ∧ 20 ≤ a ∧ ∃ S : Finset ℕ, 14 ≤ S.card ∧ S ⊆ Finset.Icc 3 u ∧
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) ∧
        u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S,p)}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R1_H2_R1.H2 := by
  intro exclude finite
  apply finite.subset
  rintro a h
  refine ⟨?_, h⟩
  intro ha
  obtain ⟨_, _, S, _, _, hp, E⟩ := h
  exact exclude a S ha hp E

end OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R1_H2_R1_H2_R1
