import Mathlib
/-! # How to deduce (8.1) in Lusztig's “Equivariant K-theory and representations of Hecke Algebras”
https://mathoverflow.net/questions/108131

We work in the character presentation of equivariant K-theory stipulated in the
question. Every minimal parabolic fibre `P_s/B` is a projective line. In the
trivialization at the identity fixed point its coordinate has character `t`, the
inverse simple root. For a line bundle of degree `n`, the two chart section
spaces have monomial indices `i ≥ 0` and `i ≤ n`, and the overlap allows every
integer index. Thus the Euler character is the contribution from `0 ≤ i ≤ n`
minus that from `n < i < 0`. The fibrewise cotangent has initial character `q*t`
and degree `-2`. This calculation applies to the fibre over the identity coset
for any simple reflection, not just to a rank-one ambient group.
-/
namespace OMA.S_mo_108131

def fibreChi {R : Type*} [CommRing R] (t : Rˣ) : ℤ → R
  | .ofNat n => ∑ i ∈ Finset.range (n+1), (t : R)^i
  | .negSucc n => - ∑ i ∈ Finset.range n, ((t⁻¹ : Rˣ) : R)^(i+1)

/-- In the character description, `L` has degree `n` on `P_s/B`, hence its reflected
weight is `L * t^n`. The two push-pulls are the corresponding Euler characters.
We clear the root denominator to stay in the group ring. -/
theorem main : ∀ {R : Type*} [CommRing R] (t : Rˣ) (L q : R) (n : ℤ),
  let sL := L * ((t ^ n : Rˣ) : R)
  let TsL := L * fibreChi t n - q * L * (t : R) * fibreChi t (n-2) - L
  (((t⁻¹ : Rˣ) : R) - 1) * TsL = (L - sL) - q * (L - sL * ((t⁻¹ : Rˣ) : R)) := by sorry
end OMA.S_mo_108131
