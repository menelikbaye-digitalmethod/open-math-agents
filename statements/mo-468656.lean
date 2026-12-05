import Mathlib

/-!
# Concentration for cyclic patterns in a uniformly random binary string of fixed weight

Source: https://mathoverflow.net/questions/468656
Credit: @davidNbreslauer

A string is represented by the set of positions occupied by ones. The question asks for
exponential tail bounds. We state a Gaussian upper tail about each statistic's own mean,
with a universal positive constant for all lengths and weights.
-/

namespace OMA.S_mo_468656

/-- Strings of length n and weight k, each counted once. -/
def strings (n k : ℕ) : Finset (Finset ℕ) :=
  (Finset.range n).powersetCard k

/-- Starting positions of 11 are counted with wraparound. -/
def pairs (n : ℕ) (s : Finset ℕ) : ℕ :=
  ((Finset.range n).filter fun i => i ∈ s ∧ (i + 1) % n ∈ s).card

/-- Starting positions of 011 are counted with wraparound. -/
def triples (n : ℕ) (s : Finset ℕ) : ℕ :=
  ((Finset.range n).filter fun i => i ∉ s ∧ (i + 1) % n ∈ s ∧ (i + 2) % n ∈ s).card

/-- Uniform probability of exceeding the mean by at least t. -/
noncomputable def upperTail (n k : ℕ) (f : Finset ℕ → ℕ) (t : ℝ) : ℝ := by
  classical
  let Ω := strings n k
  let μ : ℝ := (∑ s ∈ Ω, (f s : ℝ)) / (Ω.card : ℝ)
  exact (((Ω.filter fun s => μ + t ≤ (f s : ℝ)).card : ℝ) / (Ω.card : ℝ))

theorem main : ∃ c : ℝ, 0 < c ∧
    ∀ (n k : ℕ), 0 < n → k ≤ n → ∀ t : ℝ, 0 ≤ t →
      upperTail n k (pairs n) t ≤ Real.exp (-c * t ^ 2 / n) ∧
      upperTail n k (triples n) t ≤ Real.exp (-c * t ^ 2 / n) := by
  sorry

end OMA.S_mo_468656
