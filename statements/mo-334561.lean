import Mathlib

/-! # Does Dijkgraaf-Witten theory have a time-reversal symmetry?
https://mathoverflow.net/questions/334561

Use the oriented lens space L(3,1): triangulate its cover S³ as the join of two
oriented triangle boundaries and divide by simultaneous cyclic translation.
There are two quotient vertices, two horizontal loops A,B, and three cross
edges C j (second index minus first index). Order the ends of each polygon
edge in the cyclic direction and the first polygon before the second. The
three positive tetrahedron orbits have consecutive edges A,C (j-1),B.
The two families of face equations determine C j = c+j*A and B=A: hence
(a,c) below are the holonomies on the first loop and the index-zero bridge.
We sum the additive tetrahedron exponents before mapping to the circle.
-/
namespace OMA.S_mo_334561
abbrev G := Fin 3

def twist (a b c : G) : G := if 3 ≤ b.val + c.val then a else 0

noncomputable def phase (a : G) : ℂ :=
  (⟨-1 / 2, Real.sqrt 3 / 2⟩ : ℂ) ^ a.val

noncomputable def lensDW : ℂ := (9 : ℂ)⁻¹ *
  ∑ a : G, ∑ c : G, phase (∑ j : G, twist a (c + (j-1)*a) a)

theorem main :
    (∀ a b c d : G, twist b c d + twist a (b+c) d + twist a b c =
      twist (a+b) c d + twist a b (c+d)) ∧
    (¬ ∃ f : G → G → G, ∀ a b c, twist a b c =
      f b c - f (a+b) c + f a (b+c) - f a b) ∧
    lensDW.im ≠ 0 := by sorry
end OMA.S_mo_334561
