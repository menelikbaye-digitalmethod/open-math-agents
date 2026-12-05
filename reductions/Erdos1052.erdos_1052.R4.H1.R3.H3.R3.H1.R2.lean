import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R3

/-! Count the contributing components and the primes contributed per component. -/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R3_H1_R2

open scoped Classical

/-- Bound the number of source components that supply a qualifying prime. -/

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun q =>
      ∃ p ∈ (q ^ (ordCompl[3] (n.factorization q)) + 1).primeFactors,
        n.factorization p = 1 ∧ p % 3 = 1)).card ≤ A

/-- Bound the number of qualifying primes supplied by one source component. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ q ∈ n.primeFactors,
    ((q ^ (ordCompl[3] (n.factorization q)) + 1).primeFactors.filter
      (fun p => n.factorization p = 1 ∧ p % 3 = 1)).card ≤ D

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R3.H1 := by
  rintro ⟨A, hA⟩ ⟨D, hD⟩
  refine ⟨A * D, fun n hn => ?_⟩
  let f := fun q : ℕ => q ^ (ordCompl[3] (n.factorization q)) + 1
  let S := fun q : ℕ => (f q).primeFactors.filter
    (fun p => n.factorization p = 1 ∧ p % 3 = 1)
  let active := n.primeFactors.filter (fun q => ∃ p ∈ (f q).primeFactors,
    n.factorization p = 1 ∧ p % 3 = 1)
  apply le_trans (b := (active.biUnion S).card)
  · apply Finset.card_le_card
    intro p hp
    obtain ⟨hm, he⟩ := Finset.mem_filter.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hm
    have hd : p ∣ ∏ q ∈ n.primeFactors, f q := Nat.dvd_of_mem_primeFactors hm
    obtain ⟨q, hq, hdiv⟩ := (Prime.dvd_finsetProd_iff hprime.prime f).mp hd
    have hmem : p ∈ (f q).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hprime, hdiv, Nat.succ_ne_zero _⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨q, Finset.mem_filter.mpr ⟨hq, ?_⟩, Finset.mem_filter.mpr ⟨hmem, he⟩⟩
    exact ⟨p, hmem, he⟩
  · calc
      _ ≤ ∑ q ∈ active, (S q).card := Finset.card_biUnion_le
      _ ≤ ∑ _q ∈ active, D := Finset.sum_le_sum fun q hq =>
        hD n hn q (Finset.mem_filter.mp hq).1
      _ = active.card * D := by simp
      _ ≤ A * D := Nat.mul_le_mul_right D ((by simpa [active, f] using hA n hn) : active.card ≤ A)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R3_H1_R2
