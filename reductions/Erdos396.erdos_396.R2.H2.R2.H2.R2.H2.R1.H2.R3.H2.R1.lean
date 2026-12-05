import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3
import Mathlib

/-!
# The large-prime Kummer test as a carry test (`R2.H2.R2.H2.R2.H2.R1.H2.R3.H2.R1`)

The step asks, with `n = M (t + 1) - 1`, for a large set of `t` such that medium primes divide `C(2n, n)` and every prime `p > 2 k` dividing `n - i` (`i ≤ k`) divides the central binomial coefficient of the cofactor `(n - i) / p`.

`H1` is the carry direction of Kummer theorem: if `v + v` has a carry at base-`p` place
`j ≥ 1`, that is `p ^ j ≤ 2 (v % p ^ j)`, then `p` divides `v.centralBinom`.

`H2` is the step with the large-prime clause written as a carry of the cofactor `(n - i) / p` at some place `j ≥ 1` (the medium-prime clause is unchanged). By `H1` `H2` gives the step. (By Kummer theorem the two conditions are in fact equivalent.)
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R1



/-- A carry in `v + v` at a base-`p` place `j ≥ 1` makes `p` divide `v.centralBinom`. -/
def H1 : Prop :=
  ∀ p v j : ℕ, p.Prime → 1 ≤ j → p ^ j ≤ 2 * (v % p ^ j) → p ∣ v.centralBinom

/-- The step with the condition rewritten as described above. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ E : Finset ℕ, E ⊆ Finset.range T ∧
      E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p →
        (p ≤ 2 * k → ∀ i : ℕ, i ≤ k → p ∣ M * (t + 1) - 1 - i →
          p ∣ (M * (t + 1) - 1).centralBinom) ∧
        (2 * k < p → ∀ i : ℕ, i ≤ k → p ∣ M * (t + 1) - 1 - i →
          ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (((M * (t + 1) - 1 - i) / p) % p ^ j))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3.H2 := by
  intro h1 h2 k
  obtain ⟨B, hB2, hkB, h⟩ := h2 k
  refine ⟨B, hB2, hkB, fun M hM hs => ?_⟩
  obtain ⟨T, E, hE, hc, hg⟩ := h M hM hs
  refine ⟨T, E, hE, hc, fun t ht htE p hp hBp => ?_⟩
  obtain ⟨hmed, hlarge⟩ := hg t ht htE p hp hBp
  refine ⟨hmed, fun hkp i hi hres => ?_⟩
  obtain ⟨j, hj, hc'⟩ := hlarge hkp i hi hres
  exact h1 p _ j hp hj hc'

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R1_H2_R3_H2_R1
