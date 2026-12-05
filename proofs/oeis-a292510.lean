import OMAStatements.S_oeis_a292510

-- Seiichi Manyama’s A292510. The seven-term split is in the OEIS entry.
-- First formal proof in PR #15450, earlier shortening in PR #32372.
open Finset OMA.S_oeis_a292510

private def polygonalSlope (S : Finset ℕ) := ∑ i ∈ S, i.choose 2
private def total (n : ℕ) (S : Finset ℕ) := ∑ i ∈ S, p n i

-- The side ahead at n = 6 also has the greater or equal slope.
private theorem ordered : ∀ k ∈ Icc 1 6, ∀ A ∈ (Icc 1 k).powerset,
    let B := Icc 1 k \ A
    (total 6 A < total 6 B ∧ polygonalSlope A ≤ polygonalSlope B) ∨
    (total 6 B < total 6 A ∧ polygonalSlope B ≤ polygonalSlope A) := by decide

private theorem grow (n : ℕ) (hn : 6 ≤ n) (S : Finset ℕ) :
    total n S = total 6 S + (n-6) * polygonalSlope S := by
  simp only [total, polygonalSlope, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [p, show n-2 = 4 + (n-6) by omega, add_mul]
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a292510.main := by
  intro n hn
  have h7 : 7 ∈ {k : ℕ | 1 ≤ k ∧ Splits n k} := by
    refine ⟨by decide, {1,2,4,7}, by decide, ?_⟩
    rw [show Icc 1 7 \ {1,2,4,7} = ({3,5,6} : Finset ℕ) by decide]
    simp [p, Nat.choose]
    ring
  apply le_antisymm (Nat.sInf_le h7) (le_csInf ⟨7,h7⟩ ?_)
  rintro k ⟨hk,A,hA,eq⟩
  by_contra! h
  have lift {S T : Finset ℕ} (e : total 6 S < total 6 T ∧ polygonalSlope S ≤ polygonalSlope T) :
      total n S < total n T := by
    rw [grow n hn S, grow n hn T]
    exact Nat.add_lt_add_of_lt_of_le e.1 (Nat.mul_le_mul_left _ e.2)
  change total n A = total n (Icc 1 k \ A) at eq
  rcases ordered k (mem_Icc.mpr ⟨hk, by omega⟩) A (mem_powerset.mpr hA) with e | e
  · exact (lift e).ne eq
  · exact (lift e).ne eq.symm
