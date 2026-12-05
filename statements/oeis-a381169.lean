import Mathlib

/-!
# A381169: Length statistics in a partition of twin-prime midpoints

Source: https://oeis.org/A381169
Companion ordinary-prime partition: https://oeis.org/A348168
Credit: @retiredrats
-/

namespace OMA.S_oeis_a381169

def isTwinMidpoint (m : ℕ) : Prop := (m - 1).Prime ∧ (m + 1).Prime

noncomputable def twinMidpoint (i : ℕ) : ℕ :=
  Nat.nth isTwinMidpoint i

noncomputable def primeAt (i : ℕ) : ℕ := Nat.nth Nat.Prime i

def gap (s : ℕ → ℕ) (i : ℕ) : ℕ := s (i + 1) - s i

/-- Cut before the first gap which is not smaller than the entering gap or
which exceeds the first internal gap. The initial block is a singleton. -/
def partitionStarts (s b : ℕ → ℕ) : Prop :=
  b 0 = 0 ∧ b 1 = 1 ∧
    ∀ j : ℕ, 1 ≤ j →
      let start := b j
      let cut := b (j + 1)
      let allowed := fun i => gap s i < gap s (start - 1) ∧ gap s i ≤ gap s start
      start < cut ∧
        (∀ i ∈ Finset.Ico start (cut - 1), allowed i) ∧
        ¬ allowed (cut - 1)

def blockLength (b : ℕ → ℕ) (i : ℕ) : ℕ := b (i + 1) - b i

noncomputable def frequency (b : ℕ → ℕ) (size n : ℕ) : ℝ :=
  (((Finset.range n).filter fun i => blockLength b i = size).card : ℝ) / n

theorem main :
    Set.Infinite {m : ℕ | isTwinMidpoint m} ∧
      ∃ twinStarts primeStarts : ℕ → ℕ, ∃ k : ℕ → ℝ,
        partitionStarts twinMidpoint twinStarts ∧ partitionStarts primeAt primeStarts ∧
        (∀ i : ℕ, 1 ≤ i →
          Filter.Tendsto (frequency twinStarts i) Filter.atTop (nhds (k i)) ∧
          Filter.Tendsto (frequency primeStarts i) Filter.atTop (nhds (k i))) ∧
        k 3 < k 1 ∧ k 1 < k 2 ∧ (∀ i : ℕ, 3 ≤ i → k (i + 1) < k i) ∧
        (∑' i : ℕ, (i : ℝ) * k i) = Real.exp 1 ∧
        Filter.Tendsto
          (fun n : ℕ => ((∑ i ∈ Finset.range n, (blockLength twinStarts i : ℝ)) / n))
          Filter.atTop (nhds (Real.exp 1)) := by
  sorry

end OMA.S_oeis_a381169
