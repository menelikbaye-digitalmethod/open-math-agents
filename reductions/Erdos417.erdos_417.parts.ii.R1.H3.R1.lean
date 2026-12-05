import OMAReductions.R_Erdos417_erdos_417_parts_ii_R1

-- Reduction Erdos417.erdos_417.parts.ii.R1.H3.R1 of step Erdos417.erdos_417.parts.ii.R1.H3
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Discretized Upper-Half Totient-Growth Reduction of Erdős Problem 417 Part (ii) (`R1.H3.R1`)

Reduces `OMA.R_Erdos417_erdos_417_parts_ii_R1.H3` completely out of continuous `x : ℝ`, `δ : ℝ`,
`∃ᶠ x in atTop`, `Set.ncard`, `ℝ`, and both divisions (`x / 2` and `/ (D x).ncard`) into the
pure natural-number Finset density bound
`((Finset.Icc 1 n).image totient).card ≤ M * ((((Finset.Icc 1 (2 * n)).image totient) \ ((Finset.Icc 1 n).image totient)).filter (fun k => n < 2 * k ∧ k ≤ n)).card`
for arbitrarily large `n : ℕ`.
-/

namespace OMA.R_Erdos417_erdos_417_parts_ii_R1_H3_R1

open Nat Set Filter
open scoped Topology Classical

def H1 : Prop :=
  (∃ M : ℕ, 1 ≤ M ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
    ((Finset.Icc 1 n).image totient).card ≤
      M * ((((Finset.Icc 1 (2 * n)).image totient) \ ((Finset.Icc 1 n).image totient)).filter
        (fun k => n < 2 * k ∧ k ≤ n)).card) →
  (
    let D (x : ℝ) := totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ x}
    let W (x : ℝ) := {k : ℕ | (k : ℝ) ≤ x} ∩ D (2*x)
    ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ x in atTop,
      δ ≤ (((W x \ D x) ∩ {k : ℕ | x/2 < (k : ℝ)}).ncard : ℝ) / (D x).ncard
  )

def H2 : Prop :=
  ∃ M : ℕ, 1 ≤ M ∧ ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 1 ≤ n ∧
    ((Finset.Icc 1 n).image totient).card ≤
      M * ((((Finset.Icc 1 (2 * n)).image totient) \ ((Finset.Icc 1 n).image totient)).filter
        (fun k => n < 2 * k ∧ k ≤ n)).card

theorem main : H1 → H2 → OMA.R_Erdos417_erdos_417_parts_ii_R1.H3 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos417_erdos_417_parts_ii_R1_H3_R1
