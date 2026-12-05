import Mathlib

/-!
# Scripts for higher descents on the fruit problem (the cases n = 616, 644, 2656)

Source: https://mathoverflow.net/questions/507364
Credit: @isaiahadams7

The post asks:
'Find integers $x,y,z$ such that $\frac x{y+z}+\frac y{z+x}+\frac z{x+y}=n$.'
and then: 'But I want to focus on the following cases: $n=616,644,2656$.'

`main` states that for each of n = 616, 644, 2656 there are integers x, y, z with
y + z, z + x, x + y all nonzero and x/(y+z) + y/(z+x) + z/(x+y) = n in the rationals.
The post's methodological questions (how to run higher descents, which scripts exist) are
not mathematical statements and are NOT covered.

Reading choices:
* Integers, as the post writes ('Find integers $x,y,z$'); no positivity is imposed, since the
  post does not ask for positive integers.
* The three denominators are required to be nonzero, so the fractions are genuine; the sum is
  computed in the rationals.
* The answer is read as yes: `main` is the existence of such integers for all three values of n.

Disclosure: no answers on the page. In the comments Maksym Voznyy posted rational points of
large height on curves attached to n = 644, 2656 and 616, and Richard Guo reports having found
generators for these cases. Our witnesses are obtained from those comment points via the
Bremner-Macleod map from the curve back to (x, y, z).
-/

namespace OMA.S_mo_507364

/-- For each n in the set of the three values 616, 644, 2656 the post focuses on, there are
integers x, y, z with nonzero pairwise sums y + z, z + x, x + y such that
x/(y+z) + y/(z+x) + z/(x+y) = n. -/
theorem main : ∀ n : ℤ, n ∈ ({616, 644, 2656} : Set ℤ) →
    ∃ x y z : ℤ, y + z ≠ 0 ∧ z + x ≠ 0 ∧ x + y ≠ 0 ∧
      (x : ℚ) / (y + z) + (y : ℚ) / (z + x) + (z : ℚ) / (x + y) = n := by
  sorry

end OMA.S_mo_507364
