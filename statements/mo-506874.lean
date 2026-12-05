import Mathlib

/-!
# MathOverflow 506874

Source: https://mathoverflow.net/questions/506874

Over a field, the Grassmann–Plücker relations on a vector in the
`k`th exterior power cut out the "blown-up Grassmannian" of pure
wedges, which is closed under the join (wedge product) of the exterior
algebra. Over a general commutative ring the three classical
characterizations of pure wedges need not agree. The post asks whether
the Grassmann–Plücker locus is still closed under join. (The meet
question is equivalent, via the Hodge star, so only join is
formalized. The "true Plücker relations", condition 3 of the post, are
a separate question and are not included here.)
-/

open scoped DirectSum
open exteriorPower

namespace OMA.S_mo_506874

universe u

variable {R : Type u} [CommRing R]

/-- The Plücker coordinate of `w` at a `k`-element subset, or `0` if
the subset has the wrong cardinality. -/
noncomputable def pluckerCoord (n k : ℕ) (w : ⋀[R]^k (Fin n → R))
    (I : Finset (Fin n)) : R :=
  if h : I.card = k then
    ((Pi.basisFun R (Fin n)).exteriorPower k).repr w ⟨I, h⟩
  else 0

/-- The Grassmann–Plücker relations (condition 2 in the post). -/
def SatisfiesGrassmannPlucker {n k : ℕ} (w : ⋀[R]^k (Fin n → R)) : Prop :=
  ∀ (I J : Finset (Fin n)),
    I.card + 1 = k → J.card = k + 1 →
      (∑ j ∈ J \ I,
          (-1 : R) ^ ((I.filter (· > j)).card + (J.filter (· < j)).card) *
            pluckerCoord n k w (insert j I) *
            pluckerCoord n k w (J.erase j)) = 0

/-- Join of two homogeneous elements, as multiplication in the exterior
algebra. -/
noncomputable def join {n i j : ℕ}
    (u : ⋀[R]^i (Fin n → R)) (v : ⋀[R]^j (Fin n → R)) :
    ⋀[R]^(i + j) (Fin n → R) :=
  ⟨(u : ExteriorAlgebra R (Fin n → R)) * v,
    SetLike.mul_mem_graded u.2 v.2⟩

/-- If `u` and `v` satisfy the Grassmann–Plücker relations, does their
join also satisfy them? -/
theorem main :
    ∀ (n i j : ℕ) (u : ⋀[R]^i (Fin n → R)) (v : ⋀[R]^j (Fin n → R)),
      SatisfiesGrassmannPlucker u →
        SatisfiesGrassmannPlucker v →
          SatisfiesGrassmannPlucker (join u v) := by
  sorry

end OMA.S_mo_506874
