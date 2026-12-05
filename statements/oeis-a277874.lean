import Mathlib

/-!
# A277874: endpoints of maximal alternating Collatz segments

Source: https://oeis.org/A277874
-- Credit: @julianibarz

Statement:
Conjecture: this sequence is infinite.

Conventions:
- The offset is 0. A277215 chooses the smallest even start not congruent
  to 1 modulo 3 of a maximal alternating segment of 2*n+1 elements whose
  last element is the maximum of the entire Collatz trajectory.
- A trajectory stops at 1, represented by keeping 1 fixed thereafter;
  0 is fixed as required by the explicit a(0) = 0 example.
- The segment makes n successive pairs of a halving and a 3*x+1 step.
  Its odd intermediate values exceed 1, and its endpoint is divisible by 4;
  thus it does not cross the stopping point or admit another alternating pair.
- A missing term is none. Infinitude means that a term exists for every
  natural index, as made explicit in the conjecture in A277215:
  https://oeis.org/A277215 . No termination conjecture is assumed.
  The A277215 restriction on the start is inherited from the title and code;
  the shorter A277874 comment about the smallest odd multiplier omits it.
-/

namespace OMA.S_oeis_a277874

def collatzStep (x : ℕ) : ℕ :=
  if x ≤ 1 then x else if x % 2 = 0 then x / 2 else 3 * x + 1

def trajectory (k x : ℕ) : ℕ := collatzStep^[k] x

def isStart (n x : ℕ) : Prop :=
  x % 2 = 0 ∧ x % 3 ≠ 1 ∧
  (∀ j < n, trajectory (2 * j) x % 2 = 0 ∧
    trajectory (2 * j + 1) x % 2 = 1 ∧
    1 < trajectory (2 * j + 1) x) ∧
  trajectory (2 * n) x % 4 = 0 ∧
  ∀ k : ℕ, trajectory k x ≤ trajectory (2 * n) x

noncomputable def a277215 (n : ℕ) : Option ℕ := by
  classical
  exact if ∃ x, isStart n x then some (sInf {x | isStart n x}) else none

noncomputable def a277874 (n : ℕ) : Option ℕ :=
  (a277215 n).map (trajectory (2 * n))

theorem main : ∀ n : ℕ, ∃ a : ℕ, a277874 n = some a := by
  sorry

end OMA.S_oeis_a277874
