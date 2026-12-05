import OMAReductions.R_Erdos417_erdos_417_parts_ii_R1

-- Reduction Erdos417.erdos_417.parts.ii.R1.H2.R1 of step Erdos417.erdos_417.parts.ii.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Discretized Finset Totient-Exception Reduction of Erdős Problem 417 Part (ii) (`R1.H2.R1`)

Reduces `OMA.R_Erdos417_erdos_417_parts_ii_R1.H2` completely out of continuous `x : ℝ`, `ℝ`,
`Tendsto`, `𝓝 0`, `Filter.atTop`, `Set.ncard`, and division `/` into the pure natural-number
Finset bound
`m * (((Finset.range (n + 1)).filter (· ∈ range totient)) \ ((Finset.Icc 1 (2 * n)).image totient)).card ≤ ((Finset.Icc 1 n).image totient).card`.
In `H1`, for `x ≥ 0` and `n = ⌊x⌋₊`, we have `D x = D n` and `V x \ W x ⊆ V n \ W n`, giving
exact monotonicity into `Metric.tendsto_atTop`.
-/

namespace OMA.R_Erdos417_erdos_417_parts_ii_R1_H2_R1

open Nat Set Filter
open scoped Topology Classical

def H1 : Prop :=
  (∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
    m * (((Finset.range (n + 1)).filter (fun k => k ∈ range totient)) \
      ((Finset.Icc 1 (2 * n)).image totient)).card ≤
      ((Finset.Icc 1 n).image totient).card) →
  (
    let D (x : ℝ) := totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ x}
    let W (x : ℝ) := {k : ℕ | (k : ℝ) ≤ x} ∩ D (2*x)
    let V (x : ℝ) := {k : ℕ | k ∈ range totient ∧ (k : ℝ) ≤ x}
    Tendsto (fun x ↦ ((V x \ W x).ncard : ℝ) / (D x).ncard) atTop (𝓝 0)
  )

def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, 1 ≤ N ∧ ∀ n : ℕ, N ≤ n →
    m * (((Finset.range (n + 1)).filter (fun k => k ∈ range totient)) \
      ((Finset.Icc 1 (2 * n)).image totient)).card ≤
      ((Finset.Icc 1 n).image totient).card

theorem main : H1 → H2 → OMA.R_Erdos417_erdos_417_parts_ii_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos417_erdos_417_parts_ii_R1_H2_R1
