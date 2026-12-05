import Mathlib

/-!
# A357390: Numbers k such that A071626(k) > A071626(k+1).

Source: https://oeis.org/A357390
Credit: @batesisa001

The OEIS entry states: "Conjecture: This sequence has an asymptotic density 0.028..., which is the
same as the asymptotic density of A357388 (see A357385)."

* `A071626 n` is the number of distinct exponents in the prime factorization of `n!`
  (https://oeis.org/A071626; offset 1, with `A071626 1 = 0`).
* `A357390` is the set of `k ≥ 1` with `A071626 k > A071626 (k + 1)` (offset 1).
* `A357388` is the set of `k ≥ 1` with `A071626 k < A071626 (k + 1)` (https://oeis.org/A357388).

"Asymptotic density" is read as natural density: the proportion of members below `N` tends to a
limit as `N → ∞`. "0.028..." is read as its decimal expansion beginning 0.028, i.e. the density `d`
satisfies `0.028 ≤ d < 0.029`.
-/

namespace OMA.S_oeis_a357390

open Filter Topology

/-- A071626: the number of distinct exponents in the prime factorization of `n!`. -/
def A071626 (n : ℕ) : ℕ :=
  ((Nat.factorial n).primeFactors.image (fun p => (Nat.factorial n).factorization p)).card

/-- A357390: numbers `k ≥ 1` such that `A071626 k > A071626 (k + 1)`. -/
def A357390 : Set ℕ := {k | 1 ≤ k ∧ A071626 (k + 1) < A071626 k}

/-- A357388: numbers `k ≥ 1` such that `A071626 k < A071626 (k + 1)`. -/
def A357388 : Set ℕ := {k | 1 ≤ k ∧ A071626 k < A071626 (k + 1)}

open Classical in
/-- `S` has natural (asymptotic) density `d`: `#{k < N | k ∈ S} / N → d` as `N → ∞`. -/
def HasNatDensity (S : Set ℕ) (d : ℝ) : Prop :=
  Tendsto (fun N : ℕ => ((((Finset.range N).filter (· ∈ S)).card : ℕ) : ℝ) / (N : ℝ))
    atTop (𝓝 d)

/-- A357390 has an asymptotic density `0.028...`, equal to the asymptotic density of A357388. -/
theorem main :
    ∃ d : ℝ, HasNatDensity A357390 d ∧ HasNatDensity A357388 d ∧
      (0.028 : ℝ) ≤ d ∧ d < 0.029 := by
  sorry

end OMA.S_oeis_a357390
