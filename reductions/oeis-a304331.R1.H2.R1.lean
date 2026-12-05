import OMAReductions.R_oeis_a304331_R1

-- Reduction oeis-a304331.R1.H2.R1 of step oeis-a304331.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a304331_R1_H2_R1

private def candidates (n m : ℕ) : Finset ℕ :=
  (Finset.Icc 2 m).filter fun k => Nat.fib k % 4 ≠ n % 4

private def smallSieve (n m : ℕ) : Finset ℕ :=
  (candidates n m).filter fun k => Nat.fib k % 9 ≠ n % 9 ∧ Nat.fib k % 25 ≠ n % 25

private def largePrimeObstructions (n m : ℕ) : Finset ℕ :=
  (candidates n m).filter fun k =>
    ∃ p ∈ Finset.Icc 7 (Nat.sqrt (n - Nat.fib k)),
      p.Prime ∧ p * p ∣ n - Nat.fib k

private def cutoff (n m : ℕ) : ℕ :=
  if n % 4 = 1 then (m - 4) / 3 else (m - 6) / 2

/-- A lower bound from the Fibonacci residues modulo 4, 9 and 25. -/
def H1 : Prop :=
  ∀ n m : ℕ, 13 ≤ m → cutoff n m < (smallSieve n m).card

/-- An upper bound on losses to prime squares of primes at least 7. -/
def H2 : Prop :=
  ∀ n : ℕ, 300 < n →
    let m := Nat.greatestFib (n - 1)
    (largePrimeObstructions n m).card ≤ cutoff n m

theorem main : H1 → H2 → OMA.R_oeis_a304331_R1.H2 := by
  intro h₁ h₂ n hn _
  let m := Nat.greatestFib (n - 1)
  have hm : 13 ≤ m := Nat.le_greatestFib.mpr (by
    have hf : Nat.fib 13 = 233 := by decide
    omega)
  have hcard : (largePrimeObstructions n m).card < (smallSieve n m).card :=
    lt_of_le_of_lt (h₂ n hn) (h₁ n m hm)
  have hsub : ¬ smallSieve n m ⊆ largePrimeObstructions n m :=
    fun h => (not_le_of_gt hcard) (Finset.card_le_card h)
  obtain ⟨k, hkSmall, hkLarge⟩ := Finset.not_subset.mp hsub
  have ⟨hkBase, hk9, hk25⟩ := Finset.mem_filter.mp hkSmall
  have ⟨hkIcc, hk4⟩ := Finset.mem_filter.mp hkBase
  have ⟨hk₂, hkₘ⟩ := Finset.mem_Icc.mp hkIcc
  have hf : Nat.fib k ≤ n - 1 := Nat.le_greatestFib.mp hkₘ
  have hs : 0 < n - Nat.fib k := by omega
  refine ⟨k, n - Nat.fib k, by omega, hs, ?_, by omega⟩
  refine Nat.squarefree_iff_prime_squarefree.mpr fun p hp hd => ?_
  have hmod (d : ℕ) (h : d ∣ n - Nat.fib k) : Nat.fib k % d = n % d :=
    (Nat.modEq_iff_dvd' (by omega : Nat.fib k ≤ n)).mpr h
  by_cases hsmall : p < 7
  · interval_cases p <;> norm_num at hp
    · exact hk4 (hmod 4 hd)
    · exact hk9 (hmod 9 hd)
    · exact hk25 (hmod 25 hd)
  · apply hkLarge
    exact Finset.mem_filter.mpr ⟨hkBase, p,
      Finset.mem_Icc.mpr ⟨by omega, Nat.le_sqrt.mpr (Nat.le_of_dvd hs hd)⟩, hp, hd⟩

end OMA.R_oeis_a304331_R1_H2_R1
