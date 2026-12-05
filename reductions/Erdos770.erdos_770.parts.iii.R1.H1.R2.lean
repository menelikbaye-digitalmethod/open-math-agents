import OMAReductions.R_Erdos770_erdos_770_parts_iii_R1
import Mathlib

/-!
# A subgroup bound from disjoint prime product ratios

If every residue through B is in the subgroup, the subgroup contains all
ratios of two disjoint products of k primes through B. The bound
B^(k+k) < q makes the ratios distinct modulo q. This isolates the subgroups
whose cardinality is too small to contain those ratios.
-/

namespace OMA.R_Erdos770_erdos_770_parts_iii_R1_H1_R2

/-- The number of available ratios exceeds the subgroup order. -/
def H1 : Prop := ∀ q : ℕ, q.Prime → 2^17 ≤ q →
    ∀ H : Subgroup (ZMod q)ˣ, H ≠ ⊤ →
    (∃ B k : ℕ, B < q ∧ B^(k+k) < q ∧ (B : ℝ) ≤ 21/5*Real.log q^2 ∧
      (let pool := (Finset.range (B+1)).filter Nat.Prime
       Nat.card H < pool.card.choose k * (pool.card-k).choose k)) →
    ∃ a : (ZMod q)ˣ, a ∉ H ∧ ((a : ZMod q).val : ℝ) ≤ 21/5*Real.log q^2

/-- The remaining subgroups admit every applicable cardinality bound. -/
def H2 : Prop := ∀ q : ℕ, q.Prime → 2^17 ≤ q →
    ∀ H : Subgroup (ZMod q)ˣ, H ≠ ⊤ →
    (¬ ∃ B k : ℕ, B < q ∧ B^(k+k) < q ∧ (B : ℝ) ≤ 21/5*Real.log q^2 ∧
      (let pool := (Finset.range (B+1)).filter Nat.Prime
       Nat.card H < pool.card.choose k * (pool.card-k).choose k)) →
    ∃ a : (ZMod q)ˣ, a ∉ H ∧ ((a : ZMod q).val : ℝ) ≤ 21/5*Real.log q^2

theorem main : H1 → H2 → OMA.R_Erdos770_erdos_770_parts_iii_R1.H1 := by
  intro small rest q hq hmin H hproper
  by_cases h : ∃ B k : ℕ, B < q ∧ B^(k+k) < q ∧ (B : ℝ) ≤ 21/5*Real.log q^2 ∧
      (let pool := (Finset.range (B+1)).filter Nat.Prime
       Nat.card H < pool.card.choose k * (pool.card-k).choose k)
  · exact small q hq hmin H hproper h
  · exact rest q hq hmin H hproper h

end OMA.R_Erdos770_erdos_770_parts_iii_R1_H1_R2
