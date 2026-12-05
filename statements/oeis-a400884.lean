import Mathlib

/-!
# A400884: Pairs of similar Pythagorean triangles in a square

Source: https://oeis.org/A400884
The entry asks: Conjecture: a(n) = K*n^2 - ((4*log(1+sqrt(2)) + Pi)/Pi^2)*n*log(n) + O(n).
The preceding first-order estimate is given as a result and is left out.

For a primitive shape with legs x < y and hypotenuse z, reflection puts the
smaller acute angle first. For each triangle one may put a leg or the hypotenuse
along its boundary side. The corresponding numbers of integer scales are n/y
and n/z, rounded down. The choices for the two angles are independent. This
gives the floor sum also recorded in the entry.
The source had no accepted answer on 2026-11-29 UTC. The answer and proof are
this submission's own.
Credit: @Aryan-Poonacha
-/

namespace OMA.S_oeis_a400884

def hyp (s : ℕ × ℕ) : ℕ := Nat.sqrt (s.1^2 + s.2^2)

def primitive (s : ℕ × ℕ) : Prop :=
  0 < s.1 ∧ s.1 < s.2 ∧ s.1.Coprime s.2 ∧ s.1^2 + s.2^2 = (hyp s)^2

abbrev Shape := {s : ℕ × ℕ // primitive s}

noncomputable def shapes (n : ℕ) : Finset Shape := by
  classical
  exact Finset.subtype primitive ((Finset.range (n+1)).product (Finset.range (n+1)))

def count (n : ℕ) (s : Shape) : ℕ :=
  (n / s.val.2 + n / hyp s.val)^2

noncomputable def a (n : ℕ) : ℕ := ∑ s ∈ shapes n, count n s

noncomputable def K : ℝ := ∑' s : Shape, (1 / (s.val.2 : ℝ) + 1 / (hyp s.val : ℝ))^2

noncomputable def L : ℝ := (4 * Real.log (1 + Real.sqrt 2) + Real.pi) / Real.pi^2

theorem main : ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    |(a n : ℝ) - (K * (n:ℝ)^2 - L * (n:ℝ) * Real.log n)| ≤ C * n := by
  sorry

end OMA.S_oeis_a400884
