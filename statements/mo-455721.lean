import Mathlib

/-!
# The radius-one ball for the dyadic affine group

The question states the bound |B_S(n)| ≤ 3ⁿ for the group
Z[1/2] ⋊ Z with the two given generators. With the usual symmetric word
metric, that bound fails at n = 1: the identity, each generator, and its
inverse give five distinct elements. The dyadic group is represented inside
Q ⋊ Z by pairs (x,n), with (x,n)(y,m) = (x + 2ⁿy,n+m).

Source: https://mathoverflow.net/questions/455721
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_455721

def mul (a b : ℚ × ℤ) : ℚ × ℤ := (a.1 + (2 : ℚ)^a.2 * b.1, a.2 + b.2)
def inverse (a : ℚ × ℤ) : ℚ × ℤ := (-(2 : ℚ)^(-a.2) * a.1, -a.2)
def generators : Finset (ℚ × ℤ) := {(1,0), (0,1)}
def ballOne : Finset (ℚ × ℤ) := insert (0,0) (generators ∪ generators.image inverse)

theorem main :
    (∀ s ∈ generators, mul s (inverse s) = (0,0) ∧ mul (inverse s) s = (0,0)) ∧
    ballOne.card = 5 ∧ ¬ballOne.card ≤ 3^1 := by sorry

end OMA.S_mo_455721