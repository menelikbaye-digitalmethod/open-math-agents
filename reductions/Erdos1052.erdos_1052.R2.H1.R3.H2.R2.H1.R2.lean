import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2
import Mathlib

/-!
# Dyadic simple-prime rows form a matching

H1 says that a simple odd prime r cannot divide the successors of two
distinct simple odd primes q and s of a unitary perfect number. Each such
occurrence spends one unit of the r-adic valuation budget, whose total is
one. The companion proof derives this from the parent valuation_budget.

H2 bounds the sum of the Mersenne rows and any matching of the remaining
dyadic rows into the simple odd primes via q -> ordCompl[2] (q+1).
For the full set of eligible non-Mersenne rows, H1 gives the matching
condition. Splitting off the Mersenne rows then recovers the parent count.
-/

-- Credit: @weed1231
namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R2

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let P := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)
    ∀ q ∈ P, ∀ s ∈ P, ∀ r ∈ P, r ∣ q + 1 → r ∣ s + 1 → q = s

def H2 : Prop :=
  ∀ c : ℕ, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let P := n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)
    let R := n.primeFactors.filter (fun r => r ≠ 2 ∧ n.factorization r ≠ 1)
    4 ≤ P.card → ∀ U : Finset ℕ, U ⊆ R → (∏ r ∈ U, r ^ n.factorization r) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (R \ U).Nonempty → (∀ r ∈ R \ U, A < r ^ n.factorization r) →
      ∀ D : Finset ℕ, D ⊆ P →
        (∀ q ∈ D, 4 ∣ q + 1 ∧ ordCompl[2] (q + 1) ∈ P) →
        (D : Set ℕ).InjOn (fun q => ordCompl[2] (q + 1)) →
        (P.filter (fun q => 4 ∣ q + 1 ∧ ordCompl[2] (q + 1) = 1)).card + D.card ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2.H1 := by
  classical
  intro unique matching c
  obtain ⟨A, hA⟩ := matching c
  refine ⟨A, ?_⟩
  intro n hn P R hcard U hU hprod horder hne hlarge
  let M := P.filter (fun q => 4 ∣ q + 1 ∧ ordCompl[2] (q + 1) = 1)
  let D := P.filter (fun q => 4 ∣ q + 1 ∧ ordCompl[2] (q + 1) ∈ P)
  have hDP : D ⊆ P := Finset.filter_subset _ _
  have hedge : ∀ q ∈ D, 4 ∣ q + 1 ∧ ordCompl[2] (q + 1) ∈ P :=
    fun q hq => (Finset.mem_filter.mp hq).2
  have hinj : (D : Set ℕ).InjOn (fun q => ordCompl[2] (q + 1)) := by
    intro q hq s hs heq
    change ordCompl[2] (q + 1) = ordCompl[2] (s + 1) at heq
    exact unique n hn q (hDP hq) s (hDP hs) (ordCompl[2] (q + 1))
      (hedge q hq).2 (Nat.ordCompl_dvd _ _) (by rw [heq]; exact Nat.ordCompl_dvd _ _)
  have hdisjoint : Disjoint M D := by
    apply Finset.disjoint_left.mpr
    intro q hqM hqD
    have heq := (Finset.mem_filter.mp hqM).2.2
    have hrP := (Finset.mem_filter.mp hqD).2.2
    rw [heq] at hrP
    have hprime : Nat.Prime 1 := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hrP).1
    norm_num at hprime
  have hunion : P.filter (fun q => 4 ∣ q + 1 ∧
      (ordCompl[2] (q + 1) = 1 ∨ ordCompl[2] (q + 1) ∈ P)) = M ∪ D := by
    ext q
    simp only [M, D, Finset.mem_filter, Finset.mem_union]
    tauto
  rw [hunion, Finset.card_union_of_disjoint hdisjoint]
  exact hA n hn hcard U hU hprod horder hne hlarge D hDP hedge hinj

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R2
