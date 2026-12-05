import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R4

-- uses note #389829
-- @Denyven, joint residue potential, commit 80346d74c5352c7e2171fb557ff6a12c9a86cd01.
-- @ayutaz, note #224379. @AllInStride, general period observation, note #244602.
-- @Dolcruz, parent PR #73894 and prior support injection in PR #73901.

/-! A residue obstruction for long high-jump supplier chains. The unitary
product and exact dyadic ledger come from @Dolcruz, PR #73894. The modulo-31 obstruction is due to @ayutaz and was used by @sobrien032
(PR #40461). @zarnab222-dev
(PR #46821) identified the two stationary phases. Here we count the precise
non-increasing residue steps and use a local cost potential to bound their aggregate weight. @Denyven supplied the joint-modulus potential in the
desk collaboration recorded in note #389829. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R4_H2_R1

open Finset
open scoped BigOperators

/-- Thirty interior steps force an expensive residue descent. The second
inequality charges each descent two extra dyadic units, and the last
inequality telescopes the modulo-31 potential over any interior prefix. -/
def H1 : Prop :=
  ∀ (S : Finset ℕ) (L : ℕ) (f : ℕ→ℕ),
    (∀ p∈S, p.Prime) → (∀ i ≤ L, f i∈S) →
    (∀ i<L, 32 ∣ 1+f i ∧ ordCompl[2] (1+f i)=f (i+1)) →
    let E := ((Finset.range L).filter fun i =>
        Odd ((1+f i).factorization 2) ∧ 7 ≤ (1+f i).factorization 2 ∧
        ¬ 5 ∣ (1+f i).factorization 2 ∧ f (i+1)%31 ≤ f i%31).card
    (L-3)/30 ≤ E ∧ 5*L+2*E ≤ ∑ p ∈ S, (1+p).factorization 2 ∧
    107*L ≤ 21*(∑ p ∈ S, (1+p).factorization 2)+64 ∧
    (∀ m : ℕ, m+1<L →
        107*m+2*(f 0%31) ≤ 21*(∑ i ∈ Finset.range m, (1+f i).factorization 2)+2*(f m%31)) ∧
    (∀ m : ℕ, 2*m+3<L →
      ∃ s : ℕ, s+m ≤ L ∧ ∃ h : ℕ, (h=1 ∨ h=3) ∧
        (∀ i ≤ m, f (s+i)%5=h) ∧ ∀ i < m, (1+f (s+i)).factorization 2%4=h) ∧
    11*L ≤ 2*(∑ i ∈ Finset.range L, (1+f i).factorization 2)+32 ∧
    11*L ≤ 2*(∑ p ∈ S, (1+p).factorization 2)+32

/-- Uniform bound for costly descents in the phase with all prime residues
one modulo five and all dyadic exponents one modulo four. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ (L : ℕ) (f : ℕ → ℕ), (∀ i ≤ L, f i ∈ S) →
      (∀ i < L, 32 ∣ 1 + f i ∧ ordCompl[2] (1 + f i) = f (i + 1)) →
      (∀ i ≤ L, f i%5=1) →
      (∀ i<L, (1+f i).factorization 2%4=1) →
      u.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 →
      let E := ((Finset.range L).filter fun i =>
        Odd ((1+f i).factorization 2) ∧ 7 ≤ (1+f i).factorization 2 ∧
        ¬ 5 ∣ (1+f i).factorization 2 ∧ f (i+1)%31 ≤ f i%31).card
      5*L+2*E + u.factorization 2 ≤ a+1 →
      107*L + 21*u.factorization 2 ≤ 21*(a+1)+64 →
      11*L + 2*u.factorization 2 ≤ 2*(a+1)+32 →
      (∀ m : ℕ, m+1<L →
        107*m+2*(f 0%31) ≤ 21*(∑ i ∈ Finset.range m, (1+f i).factorization 2)+2*(f m%31)) → E ≤ K

/-- Uniform bound for costly descents in the phase with all prime residues
three modulo five and all dyadic exponents three modulo four. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ (L : ℕ) (f : ℕ → ℕ), (∀ i ≤ L, f i ∈ S) →
      (∀ i < L, 32 ∣ 1 + f i ∧ ordCompl[2] (1 + f i) = f (i + 1)) →
      (∀ i ≤ L, f i%5=3) →
      (∀ i<L, (1+f i).factorization 2%4=3) →
      u.factorization 2 + ∑ p ∈ S, (1 + p).factorization 2 = a + 1 →
      let E := ((Finset.range L).filter fun i =>
        Odd ((1+f i).factorization 2) ∧ 7 ≤ (1+f i).factorization 2 ∧
        ¬ 5 ∣ (1+f i).factorization 2 ∧ f (i+1)%31 ≤ f i%31).card
      5*L+2*E + u.factorization 2 ≤ a+1 →
      107*L + 21*u.factorization 2 ≤ 21*(a+1)+64 →
      11*L + 2*u.factorization 2 ≤ 2*(a+1)+32 →
      (∀ m : ℕ, m+1<L →
        107*m+2*(f 0%31) ≤ 21*(∑ i ∈ Finset.range m, (1+f i).factorization 2)+2*(f m%31)) → E ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R4.H2 := by
  intro control one three c odd powerful
  obtain ⟨B,oneBound⟩ := one c odd powerful
  obtain ⟨C,threeBound⟩ := three c odd powerful
  let m := 30*(max B C+1)+3
  let L := 2*m+4
  refine ⟨L,?_⟩
  intro a S b u ha hS sub primes eqn f mem jump ledger _
  have whole := control S L f (fun p hp=>(primes p hp).1) mem jump
  obtain ⟨s,ds,h,either,flat,expo⟩ := whole.2.2.2.2.1 m (by dsimp [L]; omega)
  let g := fun i => f (s+i)
  have localMem (i : ℕ) (hi : i ≤ m) : g i∈S := mem _ (by omega)
  have localJump (i : ℕ) (hi : i < m) :
      32 ∣ 1+g i ∧ ordCompl[2] (1+g i)=g (i+1) := by
    simpa only [g,Nat.add_assoc] using jump (s+i) (by omega)
  let E := ((Finset.range m).filter fun i =>
        Odd ((1+g i).factorization 2) ∧ 7 ≤ (1+g i).factorization 2 ∧
        ¬ 5 ∣ (1+g i).factorization 2 ∧ g (i+1)%31 ≤ g i%31).card
  obtain ⟨dense,cost,totalCost,windowBound,_,_,setJoint⟩ := control S m g (fun p hp=>(primes p hp).1) localMem localJump
  change (m-3)/30 ≤ E at dense
  change 5*m+2*E ≤ _ at cost
  have costG : 5*m+2*E+u.factorization 2 ≤ a+1 := by omega
  have totalG : 107*m+21*u.factorization 2 ≤ 21*(a+1)+64 := by omega
  have jointG : 11*m+2*u.factorization 2 ≤ 2*(a+1)+32 := by omega
  have upper : E ≤ max B C := by
    rcases either with rfl | rfl
    · exact (oneBound a S ha hS sub primes eqn m g localMem localJump flat expo ledger costG totalG jointG windowBound).trans (le_max_left _ _)
    · exact (threeBound a S ha hS sub primes eqn m g localMem localJump flat expo ledger costG totalG jointG windowBound).trans (le_max_right _ _)
  dsimp [m] at dense
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R4_H2_R1
