import Mathlib

/-!
# About Kummer Theory

Source: https://mathoverflow.net/questions/88242
Credit: @pankajarm

What is stated: the example of the question, whether p is a p-th power in K = Q(mu_{p^infinity}),
the field obtained from Q by adjoining all roots of unity of p-power order. First part: for every
odd prime p there is no x in K with x^p = p, so the Kummer hypothesis holds. Second part: for
p = 2 it fails, there is x in Q(mu_{2^infinity}) with x^2 = 2.
Reading choices: K is realized inside the complex numbers as the subfield generated over Q by all
complex z with z^(p^k) = 1 for some natural k (any model of Q(mu_{p^infinity}) is isomorphic to
this one). The assertion that p is not in the p-th powers of the unit group of K is written as: no
x in K has x^p = p.
Asks left out: the general question of how to check that a is not an n-th power in an arbitrary
field K (a request for a method, not a single claim).
How it is settled: proved in the proof file. Odd p: K is abelian over Q, so Q(p^(1/p)) with the real
root would be normal over Q and contain a non-real conjugate, which is absurd. p = 2: sqrt 2 is
z - z^3 for a primitive 8th root of unity z.
-/

namespace OMA.S_mo_88242

/-- The field `ℚ(μ_{p^∞})` inside `ℂ`. -/
noncomputable def K (p : ℕ) : IntermediateField ℚ ℂ :=
  IntermediateField.adjoin ℚ {z : ℂ | ∃ k : ℕ, z ^ (p ^ k) = 1}

theorem main : (∀ p : ℕ, p.Prime → p ≠ 2 → ¬ ∃ x ∈ K p, x ^ p = (p : ℂ)) ∧
    (∃ x ∈ K 2, x ^ 2 = (2 : ℂ)) := by sorry

end OMA.S_mo_88242
