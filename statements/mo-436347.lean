import Mathlib

namespace OMA.S_mo_436347

/-- The cylinder fixing the first k bits to the low bits of a. -/
def cylinder (k a : ℕ) : Set (ℕ → Bool) :=
  {x | ∀ i < k, x i = a.testBit i}

/-- Uniformly enumerable cylinder covers with Kraft budget at level n. -/
def IsTest (T : ℕ → ℕ × ℕ → Prop) : Prop :=
  REPred (fun p : ℕ × (ℕ × ℕ) => T p.1 p.2) ∧
  ∀ n (s : Finset (ℕ × ℕ)), (∀ w ∈ s, T n w) →
    ∑ w ∈ s, (1 / 2 : ℝ) ^ w.1 ≤ (1 / 2 : ℝ) ^ n

def MLRandom (x : ℕ → Bool) : Prop :=
  ∀ T, IsTest T → ∃ n, ∀ w, T n w → x ∉ cylinder w.1 w.2

/-- Every nonempty basic open set contains a nonrandom sequence. -/
theorem main : ∀ k a : ℕ, ∃ x ∈ cylinder k a, ¬ MLRandom x := by
  sorry

end OMA.S_mo_436347
