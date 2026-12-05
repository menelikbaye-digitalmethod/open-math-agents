import Mathlib

/-!
# Locally finite groups with finite exponent

Source: https://mathoverflow.net/questions/355990
Credit: @pankajarm

What is stated: Question 2 of the post, answered yes. There is a group G that is infinite,
locally finite (every finitely generated subgroup is finite), of finite exponent (some m > 0
with g ^ m = 1 for all g), and that is not a direct product in the strongest sense: whenever
G is isomorphic to a product A × B of two groups, one of A and B is trivial.
Reading choices: the asker's only known examples are products of infinitely many finite groups,
and Question 2 asks for examples that are not direct products. This is read as direct
indecomposability, which is stronger than not being a product of a family of finite groups:
an infinite group that were such a product could split off one nontrivial finite factor, with an
infinite (so nontrivial) complementary factor. Locally finite is stated exactly as in the post,
through Subgroup.FG. The exponent m is required positive.
Asks left out: Question 1 (other construction methods, open-ended; the example here is one) and
Question 3 (simple examples).
How it is settled: proved, with G the generalized dihedral group of the group of all sequences in
Z/3, realised inside the countable power of the dihedral group of order 6; it has exponent 6.
-/

namespace OMA.S_mo_355990

theorem main :
    ∃ (G : Type) (_ : Group G), Infinite G ∧
      (∀ H : Subgroup G, H.FG → Finite H) ∧
      (∃ m : ℕ, 0 < m ∧ ∀ g : G, g ^ m = 1) ∧
      (∀ (A B : Type) [Group A] [Group B],
        Nonempty (G ≃* A × B) → Subsingleton A ∨ Subsingleton B) := by sorry

end OMA.S_mo_355990
