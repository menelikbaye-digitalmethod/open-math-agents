import Mathlib

/-!
# Orbits of the stabilizer of a singular vector in the orthogonal group O+(2m,2)

Source: https://mathoverflow.net/questions/400738
Credit: @xor2k

The post ('The number of orbits of a two-point stabilizer of the symplectic group Sp(2m,2)')
fixes V = GF(2)^(2m), the quadratic form q+ = sum_i x_i y_i with its bilinear form b, a nonzero
isotropic vector v, and the stabilizer O(V,q)_v of v in the orthogonal group O(V,q). It asks:

'Derek Holt's claim was that these two orbits are precisely those that are orthogonal and not
orthogonal to v (with respect to the bilinear form b), and this is what I cannot show.'

'However, I am unable to show that all isotropic vectors (distinct from 0 and v) that are
orthogonal (resp. not orthogonal) to v will necessarily be in the same orbit of O(V,q)_v.'

Reading choices.
* V is modelled as pairs (x, y) of vectors in (ZMod 2)^m and q is the form q+ of the post,
  q (x, y) = sum_i x_i * y_i. The post takes 'any' q in the orbit Omega+ of q+ under the symplectic
  group; every such form is carried to q+ by a linear change of coordinates, so only q+ itself
  is stated.
* b is the polar form of q, b v w = q (v + w) - q v - q w, which for q+ is the symplectic form
  sum_i (x_i y'_i + y_i x'_i).
* 'Isotropic' is read as q w = 0 (singular vector), as in the post ('isotropic vectors in V with
  respect to q').
* O(V,q) is the group of ZMod 2-linear bijections g of V with q (g x) = q x for all x, and
  O(V,q)_v consists of those with g v = v.
* The claim is stated for every m (for m = 0 it is vacuous, there is no nonzero v) and in the
  form: two isotropic vectors w, w' outside {0, v} lie in the same orbit of O(V,q)_v if and only
  if b v w = b v w'. Over ZMod 2 this says exactly that the isotropic vectors orthogonal to v
  form one orbit and those not orthogonal to v form another (when these sets are nonempty). The
  easy direction (the orbits respect orthogonality to v), which the post calls clear, is included
  in the equivalence.
* The post also speaks of 'two orbits on V minus {0, v}'; by the bijection of the post only the
  isotropic vectors are meant, as the second quoted sentence makes explicit, and that is what
  is stated.

The dump of the page available to us (ending April 2024) contains no answer; later answers were
not available, and none was accepted in the dump.
-/
namespace OMA.S_mo_400738

/-- The space GF(2)^(2m), as pairs (x, y). -/
abbrev V (m : ℕ) : Type := (Fin m → ZMod 2) × (Fin m → ZMod 2)

/-- The quadratic form q+ = sum_i x_i y_i. -/
def q (m : ℕ) (p : V m) : ZMod 2 := ∑ i, p.1 i * p.2 i

/-- The bilinear (polar) form of q. -/
def b (m : ℕ) (u w : V m) : ZMod 2 := q m (u + w) - q m u - q m w

theorem main : ∀ (m : ℕ) (v w w' : V m),
    v ≠ 0 → q m v = 0 →
    q m w = 0 → w ≠ 0 → w ≠ v →
    q m w' = 0 → w' ≠ 0 → w' ≠ v →
    ((∃ g : V m ≃ₗ[ZMod 2] V m, (∀ x, q m (g x) = q m x) ∧ g v = v ∧ g w = w') ↔
      b m v w = b m v w') := by
  sorry

end OMA.S_mo_400738
