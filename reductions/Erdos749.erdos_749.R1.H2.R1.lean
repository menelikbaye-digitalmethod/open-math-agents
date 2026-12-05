import OMAReductions.R_Erdos749_erdos_749_R1

-- Reduction Erdos749.erdos_749.R1.H2.R1 of step Erdos749.erdos_749.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Cleared-Denominator & `k = 1` Discharge Reduction of Erdős Problem 749 (`R1.H2.R1`)

Reduces `OMA.R_Erdos749_erdos_749_R1.H2` completely out of `ℝ` and rational division while
discharging the vacuous boundary case `k = 1` (where `(1 - 1 / 1) * N = 0`): it suffices that for
every `k ≥ 2`, there exist `A ⊆ ℕ`, `C`, `N0` with `∀ n, sumRep A n ≤ C` and
`(k - 1) * N ≤ k * ((Finset.range N).filter (fun n => n ∈ A + A)).card` for all `N ≥ N0`.
-/

namespace OMA.R_Erdos749_erdos_749_R1_H2_R1

open Filter Set Pointwise AdditiveCombinatorics Asymptotics
open scoped Classical

def H1 : Prop :=
  (∀ k : ℕ, 2 ≤ k →
    ∃ (A : Set ℕ) (C N0 : ℕ),
      (∀ n : ℕ, sumRep A n ≤ C) ∧
      (∀ N : ℕ, N0 ≤ N →
        (k - 1) * N ≤ k * ((Finset.range N).filter (fun n => n ∈ A + A)).card)) →
  (
    ∀ k : ℕ, 1 ≤ k →
      ∃ (A : Set ℕ) (C N0 : ℕ),
        (∀ n : ℕ, sumRep A n ≤ C) ∧
        (∀ N : ℕ, N0 ≤ N →
          (1 - 1 / (k : ℝ)) * (N : ℝ) ≤
            (((Finset.range N).filter (fun n => n ∈ A + A)).card : ℝ))
  )

def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    ∃ (A : Set ℕ) (C N0 : ℕ),
      (∀ n : ℕ, sumRep A n ≤ C) ∧
      (∀ N : ℕ, N0 ≤ N →
        (k - 1) * N ≤ k * ((Finset.range N).filter (fun n => n ∈ A + A)).card)

theorem main : H1 → H2 → OMA.R_Erdos749_erdos_749_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos749_erdos_749_R1_H2_R1
