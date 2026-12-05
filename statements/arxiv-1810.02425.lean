import Mathlib

open scoped BigOperators

namespace OMA.S_arxiv_1810_02425

/-- Distinct three-term progressions as unordered subsets of the cyclic group. -/
def progressions (p : ℕ) [NeZero p] : Finset (Finset (ZMod p)) :=
  (Finset.univ.product (Finset.univ.erase (0 : ZMod p))).image
    (fun pair : ZMod p × ZMod p =>
      ({pair.1, pair.1 + pair.2, pair.1 + 2 * pair.2} : Finset (ZMod p)))

def count (p : ℕ) [NeZero p] (S : Finset (ZMod p)) : ℕ :=
  ((progressions p).filter (fun T => T ⊆ S)).card

def samples (p : ℕ) [NeZero p] : Finset (Finset (ZMod p)) :=
  (Finset.univ : Finset (ZMod p)).powerset

noncomputable def mean (p : ℕ) [NeZero p] : ℝ :=
  (∑ S ∈ samples p, (count p S : ℝ)) / (2 : ℝ) ^ p

noncomputable def deviation (p : ℕ) [NeZero p] : ℝ :=
  Real.sqrt ((∑ S ∈ samples p, ((count p S : ℝ) - mean p) ^ 2) / (2 : ℝ) ^ p)

noncomputable def pointMass (p : ℕ) [NeZero p] (x : ℤ) : ℝ :=
  (((samples p).filter (fun S => (count p S : ℤ) = x)).card : ℝ) / (2 : ℝ) ^ p

noncomputable def normalDensity (t : ℝ) : ℝ :=
  Real.exp (-(t ^ 2) / 2) / Real.sqrt (2 * Real.pi)

/-- Conjecture 1.3 of https://arxiv.org/abs/1810.02425. -/
theorem main :
    ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ,
      ∃ (p : ℕ) (hp : Nat.Prime p) (x : ℤ), 5 ≤ p ∧ N ≤ p ∧
        letI : NeZero p := ⟨hp.ne_zero⟩
        ε ≤ |deviation p * pointMass p x - normalDensity (((x : ℝ) - mean p) / deviation p)| := by
  sorry

end OMA.S_arxiv_1810_02425
