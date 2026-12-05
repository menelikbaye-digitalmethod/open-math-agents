import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R2
import Mathlib

/-!
# Large primes below the integer square root (`R2.H2.R1.H2.R2.H3.R2.H1.R2.H2.R1`)

The step asks for large sets `A` of `t` such that, with `n = M (t + 1) - 1`, every prime `p > B`
dividing a block term `n - i` (`i ≤ k`) satisfies `p ^ 2 ≤ 2 n`.

`H1` turns an integer square root bound into the square bound: if `p ≤ Nat.sqrt x` then
`p ^ 2 ≤ x`.

`H2` is the step with the bound written as `p ≤ Nat.sqrt (2 n)`. By `H1` the set `A` given by
`H2` serves for the step. (The two bounds are in fact equivalent.)
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R2_H2_R1

open Finset

/-- A number at most the integer square root of `x` has square at most `x`. -/
def H1 : Prop :=
  ∀ p x : ℕ, p ≤ Nat.sqrt x → p ^ 2 ≤ x

/-- The step with the condition rewritten as described above. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ K : ℕ, 0 < K ∧
    ∀ B M H : ℕ, k + 1 < M → (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
      ∃ m ≥ H, ∃ A : Finset ℕ,
        A ⊆ range (4 ^ m) ∧
        4 ^ m ≤ K * A.card ∧
        ∀ t ∈ A, ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
          p ∣ M * (t + 1) - 1 - i → p ≤ Nat.sqrt (2 * (M * (t + 1) - 1))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R2.H2 := by
  intro h1 h2 k
  obtain ⟨K, hK, h⟩ := h2 k
  refine ⟨K, hK, fun B M H hM hs => ?_⟩
  obtain ⟨m, hm, A, hA, hcard, hp⟩ := h B M H hM hs
  exact ⟨m, hm, A, hA, hcard, fun t ht p hpp hBp i hi hd => h1 _ _ (hp t ht p hpp hBp i hi hd)⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R2_H1_R2_H2_R1
