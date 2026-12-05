import Mathlib

/-!
# Size-biased coupling for pairwise collisions

Source: https://mathoverflow.net/questions/392038
Credit: @harryxo

The updated question asks whether size-biased couplings give concentration bounds
for the number of colliding pairs among independent balls thrown into bins, with
the same possibly nonuniform bin distribution for every ball.

Formalization notes
* The pair type contains exactly one ordered representative i < j of each unordered
  pair of distinct balls. Its collision indicator tests whether both balls are in
  the same bin. Every bin containing k balls therefore contributes k choose 2.
* An assignment has mass equal to the product of its bin probabilities. The coupling
  chooses a pair uniformly, independently of the assignment, and overwrites both
  bins with a new bin chosen with probability proportional to its squared mass.
* The size-bias identity uses every real test function on the collision count.
  The coupling assertion applies when the mean is positive. The concentration
  inequality includes configurations with fewer than two balls.
* The absolute displacement bound and the resulting two-sided probability bound
  use the fact that at most four choices of a fixed endpoint can be affected.
-/

namespace OMA.S_mo_392038

abbrev Assignment (b n : ℕ) := Fin b → Fin n

abbrev BallPair (b : ℕ) := {ij : Fin b × Fin b // ij.1 < ij.2}

noncomputable def mass {b n : ℕ} (p : Fin n → ℝ) (x : Assignment b n) : ℝ :=
  ∏ i, p (x i)

noncomputable def count {b n : ℕ} (x : Assignment b n) : ℝ :=
  ∑ e : BallPair b, if x e.1.1 = x e.1.2 then 1 else 0

noncomputable def mean {b n : ℕ} (p : Fin n → ℝ) : ℝ :=
  ∑ x : Assignment b n, mass p x * count x

def forcePair {b n : ℕ} (x : Assignment b n) (e : BallPair b) (j : Fin n) :
    Assignment b n :=
  Function.update (Function.update x e.1.1 j) e.1.2 j

noncomputable def couplingMass {b n : ℕ} (p : Fin n → ℝ) (x : Assignment b n)
    (e : BallPair b) (j : Fin n) : ℝ :=
  mass p x * p j ^ 2 / mean (b := b) p

noncomputable def deviationMass {b n : ℕ} (p : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ x : Assignment b n, if t ≤ |count x - mean (b := b) p| then mass p x else 0

theorem main : ∀ (b n : ℕ) (p : Fin n → ℝ), (∀ j, 0 ≤ p j) → (∑ j, p j) = 1 →
    (0 < mean (b := b) p →
      (∀ x : Assignment b n, (∑ e : BallPair b, ∑ j, couplingMass p x e j) = mass p x) ∧
      (∀ f : ℝ → ℝ,
        (∑ x : Assignment b n, mass p x * count x * f (count x)) =
          mean (b := b) p *
            ∑ x : Assignment b n, ∑ e : BallPair b, ∑ j,
              couplingMass p x e j * f (count (forcePair x e j))) ∧
      (∀ (x : Assignment b n) (e : BallPair b) (j : Fin n),
        |count (forcePair x e j) - count x| ≤ 4 * b)) ∧
    (∀ t : ℝ, 0 < t → deviationMass (b := b) p t ≤ 4 * b * mean (b := b) p / t ^ 2) := by
  sorry

end OMA.S_mo_392038
