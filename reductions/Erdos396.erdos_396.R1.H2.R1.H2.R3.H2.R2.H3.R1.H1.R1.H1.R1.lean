import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1_H1_R1
import Mathlib

/-!
# Large primes through the integer square root (`R1.H2.R1.H2.R3.H2.R2.H3.R1.H1.R1.H1.R1`)

The step is a Bonferroni-type bound for the weight `w n`, the number of block terms `n - i`
(`i < 18`) with a prime factor `p` such that `N < p ^ 2`.

`H1` rewrites the size condition through the integer square root: `N < p ^ 2` holds exactly
when `Nat.sqrt N < p`.

`H2` is the step with the weight defined through `Nat.sqrt N < p`. By `H1` the two weights are
the same function, so `H2` is the step.
-/

-- Credit: @weed1231

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1_H1_R1_H1_R1

open Finset
open scoped Classical

/-- `N < p ^ 2` exactly when the integer square root of `N` is below `p`. -/
def H1 : Prop :=
  ∀ N p : ℕ, N < p ^ 2 ↔ Nat.sqrt N < p

/-- The step with the large-prime condition written as `Nat.sqrt N < p`. -/
def H2 : Prop :=
  ∃ L : ℕ, ∀ N ≥ L,
    let U := (range N).filter (fun n => 18 ≤ n)
    let w := fun n : ℕ => ((range 18).filter (fun i =>
      ∃ p : ℕ, p.Prime ∧ p ∣ n - i ∧ Nat.sqrt N < p)).card
    6538450134949600 * N ≤ 1000000000000 *
      ∑ n ∈ U, ∑ j ∈ range 19, if j % 2 = 0 then (w n).choose j else 0

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1_H1_R1.H1 := by
  intro h1 h2
  obtain ⟨L, h⟩ := h2
  refine ⟨L, fun N hN => ?_⟩
  have h' := h N hN
  have e : ∀ N p : ℕ, N < p ^ 2 ↔ Nat.sqrt N < p := h1
  have hw : (fun n : ℕ => ((range 18).filter (fun i =>
      ∃ p : ℕ, p.Prime ∧ p ∣ n - i ∧ Nat.sqrt N < p)).card) =
      (fun n : ℕ => ((range 18).filter (fun i =>
      ∃ p : ℕ, p.Prime ∧ p ∣ n - i ∧ N < p ^ 2)).card) := by
    funext n
    apply congrArg
    apply Finset.filter_congr
    intro i _
    simp only [e N]
  rw [hw] at h'
  exact h'

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R1_H1_R1_H1_R1
