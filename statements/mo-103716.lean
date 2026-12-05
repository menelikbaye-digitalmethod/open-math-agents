import Mathlib

/-!
# Necklaces and the generating function for inversions

Source: https://mathoverflow.net/questions/103716
Credit: @jaredwilder

READING CHOICES (say every choice you made turning the source into Lean, one per line):
- N(p,a) is the number of fixed necklaces of length p over a beads, by the MathWorld formula
  (1/p) * sum over d dividing p of totient(d) * a^(p/d), taken as a real number.
- The number of bead types a is a natural number with a >= 2 (for a = 1 the right side is 0/0).
- The asker's approximation for n to infinity is read as asymptotic equivalence: the ratio of
  the left side to the right side tends to 1.
- The claim is asserted for every a >= 2, as the asker writes it for a general a.
-/

open Filter Topology

namespace OMA.S_mo_103716

/-- The number of fixed necklaces of length `p` with `a` types of beads. -/
noncomputable def N (p a : ℕ) : ℝ :=
  (1 / (p : ℝ)) * ∑ d ∈ p.divisors, (Nat.totient d : ℝ) * (a : ℝ) ^ (p / d)

/-- The asker's claim: `∏_{p=1}^n N(p,a) ≈ a^n / n! * ∏_{p=1}^n (1 - a^p) / (1 - a)` as `n → ∞`. -/
theorem main :
    ∀ a : ℕ, 2 ≤ a →
      Tendsto (fun n : ℕ => (∏ p ∈ Finset.Icc 1 n, N p a) /
        ((a : ℝ) ^ n / (n.factorial : ℝ) *
          ∏ p ∈ Finset.Icc 1 n, (1 - (a : ℝ) ^ p) / (1 - (a : ℝ)))) atTop (𝓝 1) := by
  sorry

end OMA.S_mo_103716
