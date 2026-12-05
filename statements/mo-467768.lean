import Mathlib

/-!
# The permutohedron is a least-distortion embedding of the Cayley graph of S_4

Source: https://mathoverflow.net/questions/467768
Credit: @t1c1

Question 1 asks whether the permutohedron is a minimal-distortion Euclidean embedding of the
Cayley graph of S_n for the adjacent transpositions (i, i+1). main states the case n = 4:
the permutohedron satisfies (sqrt 5 / 3) d(x, y) <= |perm x - perm y| <= sqrt 2 d(x, y), so its
distortion is at most sqrt 2 * (3 / sqrt 5), and every map f of S_4 into a Euclidean space R^m
with a d(x, y) <= |f x - f y| <= b d(x, y) and a > 0 has b / a >= sqrt 2 * (3 / sqrt 5).
Here d is the graph distance SimpleGraph.dist of the Cayley graph, permutations act on Fin 4.
-/

namespace OMA.S_mo_467768

/-- The symmetric group S_4, acting on Fin 4. -/
abbrev G := Equiv.Perm (Fin 4)

/-- The adjacent transposition s_i = (i, i+1), for i = 0, 1, 2. -/
def s (i : Fin 3) : G := Equiv.swap i.castSucc i.succ

/-- The Cayley graph of S_4 for the generators s_0, s_1, s_2: x and y are adjacent
iff y = x * s_i for some i (a symmetric relation, since s_i * s_i = 1). -/
def cay : SimpleGraph G := SimpleGraph.fromRel (fun x y => ∃ i, y = x * s i)

/-- The permutohedron embedding x ↦ (x⁻¹ 0, x⁻¹ 1, x⁻¹ 2, x⁻¹ 3) in Euclidean R^4 (the usual
vertex (x⁻¹ j + 1)_j shifted by a constant vector); its edges are the edges of cay. -/
noncomputable def perm (x : G) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (fun j => ((x⁻¹ j : ℕ) : ℝ))

theorem main :
    (∀ x y : G, ‖perm x - perm y‖ ≤ Real.sqrt 2 * cay.dist x y) ∧
    (∀ x y : G, (cay.dist x y : ℝ) ≤ 3 / Real.sqrt 5 * ‖perm x - perm y‖) ∧
    ∀ (m : ℕ) (f : G → EuclideanSpace ℝ (Fin m)) (a b : ℝ), 0 < a →
      (∀ x y : G, a * cay.dist x y ≤ ‖f x - f y‖ ∧ ‖f x - f y‖ ≤ b * cay.dist x y) →
      Real.sqrt 2 * (3 / Real.sqrt 5) ≤ b / a := by
  sorry

end OMA.S_mo_467768
