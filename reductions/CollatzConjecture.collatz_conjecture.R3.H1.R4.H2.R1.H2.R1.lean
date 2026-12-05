import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R1

-- Reduction CollatzConjecture.collatz_conjecture.R3.H1.R4.H2.R1.H2.R1 of step CollatzConjecture.collatz_conjecture.R3.H1.R4.H2.R1.H2
-- Credit: @aaddbda

/-!
# Dyadic Shell Cesaro Harmonic Reduction

The shell comparison bounds a truncated harmonic sum by the sum of dyadic shell
counts weighted by their lower endpoints. A Cesaro bound for these shell counts
then yields the parent reduction.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R1_H2_R1

open CollatzConjecture
open Classical

def H1 : Prop :=
  ∀ (S : ℕ → Prop),
    (∀ m : ℕ, S m → 1 ≤ m) →
    ∀ k : ℕ,
      ∑ m ∈ (Finset.range (2 ^ k)).filter S, (1 : ℚ) / m ≤
        ∑ j ∈ Finset.range k,
          (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter S).card : ℚ) / (2 ^ j : ℚ)

def H2 : Prop :=
  ∀ d M : ℕ, 0 < d → ∃ k : ℕ, M ≤ k ∧
    (d : ℚ) * ∑ j ∈ Finset.range k,
      (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter
        (fun m => Odd m ∧ 5 ≤ m ∧ ¬ ∃ t : ℕ, collatzStep^[t] m = 1)).card : ℚ) / (2 ^ j : ℚ) ≤
      (k : ℚ)

theorem main :
    H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R1.H2 := by
  intro h1 h2 d M hd
  obtain ⟨k, hk, hbound⟩ := h2 d M hd
  let S : ℕ → Prop := fun m => Odd m ∧ 5 ≤ m ∧ ¬ ∃ t : ℕ, collatzStep^[t] m = 1
  have hge1 : ∀ m : ℕ, S m → 1 ≤ m := by
    intro m hm
    omega
  have hcompare := h1 S hge1 k
  have hnonneg : (0 : ℚ) ≤ (d : ℚ) := Nat.cast_nonneg d
  have hmul := mul_le_mul_of_nonneg_left hcompare hnonneg
  refine ⟨k, hk, ?_⟩
  change (d : ℚ) * ∑ m ∈ @Finset.filter ℕ S (fun _ => Classical.propDecidable _) (Finset.range (2 ^ k)),
      (1 : ℚ) / m ≤ (k : ℚ)
  calc
    (d : ℚ) * ∑ m ∈ @Finset.filter ℕ S (fun _ => Classical.propDecidable _) (Finset.range (2 ^ k)),
        (1 : ℚ) / m
        ≤ (d : ℚ) * ∑ j ∈ Finset.range k,
          (((Finset.Ico (2 ^ j) (2 ^ (j + 1))).filter S).card : ℚ) / (2 ^ j : ℚ) := by
            simpa [S] using hmul
    _ ≤ (k : ℚ) := by simpa [S] using hbound

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R1_H2_R1
