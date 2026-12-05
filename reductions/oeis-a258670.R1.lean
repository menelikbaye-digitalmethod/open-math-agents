import OMAStatements.S_oeis_a258670
import Mathlib

/-! Part (2) is an instance of the general statement (1): the sequence's argument grows faster
than `n ^ 4`. `H2` is the general asymptotic (1); `H1` is the bridge from (1) to (2). -/

-- Credit: @dogaozden

namespace OMA.R_oeis_a258670_R1
open OMA.S_oeis_a258670

/-- The general asymptotic for partitions of `f(n) ≥ Ω(n^4)` into parts at most `n`. -/
def H2 : Prop :=
  ∀ (f : ℕ → ℕ), (∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, c * (n : ℝ) ^ 4 ≤ (f n : ℝ)) →
    Filter.Tendsto
      (fun n => (partitionsAtMost n (f n) : ℝ) /
        (((f n : ℝ) ^ (n - 1)) / ((Nat.factorial n : ℝ) * (Nat.factorial (n - 1) : ℝ))))
      Filter.atTop (nhds 1)

/-- Bridge: the general asymptotic specializes to this sequence. -/
def H1 : Prop :=
  (∀ (f : ℕ → ℕ), (∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, c * (n : ℝ) ^ 4 ≤ (f n : ℝ)) →
    Filter.Tendsto
      (fun n => (partitionsAtMost n (f n) : ℝ) /
        (((f n : ℝ) ^ (n - 1)) / ((Nat.factorial n : ℝ) * (Nat.factorial (n - 1) : ℝ))))
      Filter.atTop (nhds 1)) →
    Filter.Tendsto
      (fun n => (a258670 n : ℝ) /
        (((Nat.factorial (2 * n) : ℝ) ^ (n - 1)) /
          ((Nat.factorial n : ℝ) * (Nat.factorial (n - 1) : ℝ))))
      Filter.atTop (nhds 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a258670.main := fun h1 h2 => ⟨h2, h1 h2⟩

end OMA.R_oeis_a258670_R1
