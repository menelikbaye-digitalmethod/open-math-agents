import Mathlib

/-!
# Are general surface of high degree in P^3 dominated by subvarieties of abelian varieties
Source: https://mathoverflow.net/questions/449350

We use the dense affine chart of the target, and a fixed abelian variety
`E × E × E`, where `E` is the elliptic curve with projective Weierstrass
equation `Y²Z = X³ - XZ²` and origin `[0:1:0]`. On its product affine
chart the three defining equations are `weierstrass i` below. A prime
ideal `J` containing these equations describes a closed irreducible
subvariety of that chart; its closure is a subvariety of `E × E × E`.
The contraction equality states that the projection to the three
`X`-coordinates defines a dominant morphism on the affine charts, hence
a dominant rational map of the projective varieties. In fact we allow
any integral closed target in the affine chart of `P³`, not just the
chart of a general surface of sufficiently high degree.
-/
namespace OMA.S_mo_449350

abbrev TargetCoordinates := MvPolynomial (Fin 3) ℂ
abbrev ProductCoordinates := MvPolynomial (Fin 3 ⊕ Fin 3) ℂ

noncomputable def xPullback : TargetCoordinates →ₐ[ℂ] ProductCoordinates :=
  MvPolynomial.rename Sum.inl

noncomputable def weierstrass (i : Fin 3) : ProductCoordinates :=
  MvPolynomial.X (Sum.inr i) ^ 2 -
    (MvPolynomial.X (Sum.inl i) ^ 3 - MvPolynomial.X (Sum.inl i))

theorem main :
    ∀ I : Ideal TargetCoordinates, I.IsPrime →
      ∃ J : Ideal ProductCoordinates, J.IsPrime ∧
        (∀ i, weierstrass i ∈ J) ∧ J.comap xPullback.toRingHom = I := by sorry

end OMA.S_mo_449350
