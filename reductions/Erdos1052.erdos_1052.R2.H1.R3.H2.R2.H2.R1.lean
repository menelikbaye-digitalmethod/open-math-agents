import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2
import Mathlib

/-!
# Count exceptional shifted primes by their valuation mass

H1 is a general incidence bound: the number of rows q whose successor q+1
has a prime divisor in a finite column set is at most the sum of the prime
valuations over those rows and columns. Each counted row contributes at
least one unit of valuation.

H2 asks for a bound on that valuation sum for the simple primes which avoid
the retained repeated primes and have at most one simple factor. This is
stronger than bounding the number of rows which meet an omitted prime.
Applying H1 to that row set proves the parent counting statement.
-/

-- Credit: @weed1231
namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H2_R1

def H1 : Prop :=
  ∀ S T : Finset ℕ, (∀ r ∈ T, r.Prime) →
    (S.filter (fun q => ∃ r ∈ T, r ∣ q + 1)).card ≤
      ∑ r ∈ T, ∑ q ∈ S, (q + 1).factorization r

def H2 : Prop :=
  ∀ c A : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let P := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)
    let R := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1)
    4 ≤ P.card → ∀ U : Finset ℕ, U ⊆ R → (∏ r ∈ U, r ^ n.factorization r) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (R \ U).Nonempty → (∀ r ∈ R \ U, B < r ^ n.factorization r) →
      (P.filter (fun q => 4 ∣ q + 1 ∧
        (ordCompl[2] (q + 1) = 1 ∨ ordCompl[2] (q + 1) ∈ P))).card ≤ A →
      let E := P.filter (fun q => (∑ r ∈ P, (q + 1).factorization r) ≤ 1 ∧
        ∀ r ∈ U, ¬ r ∣ q + 1)
      (∑ r ∈ R \ U, ∑ q ∈ E, (q + 1).factorization r) ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2.H2 := by
  classical
  intro count weighted c A
  obtain ⟨B, hB⟩ := weighted c A
  refine ⟨B, ?_⟩
  intro n hn P R hcard U hU hprod horder hne hlarge hdyadic
  let E := P.filter (fun q => (∑ r ∈ P, (q + 1).factorization r) ≤ 1 ∧
    ∀ r ∈ U, ¬ r ∣ q + 1)
  have hrows :
      P.filter (fun q => (∑ r ∈ P, (q + 1).factorization r) ≤ 1 ∧
        (∀ r ∈ U, ¬ r ∣ q + 1) ∧ ∃ r ∈ R \ U, r ∣ q + 1) =
      E.filter (fun q => ∃ r ∈ R \ U, r ∣ q + 1) := by
    ext q
    simp only [E, Finset.mem_filter, and_assoc]
  rw [hrows]
  have hprime : ∀ r ∈ R \ U, r.Prime := by
    intro r hr
    exact Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_sdiff.mp hr).1).1
  exact (count E (R \ U) hprime).trans
    (hB n hn hcard U hU hprod horder hne hlarge hdyadic)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H2_R1
