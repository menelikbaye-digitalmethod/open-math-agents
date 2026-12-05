import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Adjoin.FG

/-!
# Descent of codimension of a closed subscheme

Source: https://mathoverflow.net/questions/411951
Credit: @yhay81

Let `X = Spec A` be an affine integral normal scheme (`A` an integrally closed domain) and
`Z ⊂ X` a constructible closed subscheme of codimension `≥ 2` (given by a finitely generated
ideal `I ⊂ A` of height `≥ 2`). Writing `A` as the directed union of its finitely generated
`ℤ`-subalgebras, `Z` descends to a constructible closed subscheme `Z₀ = V(I₀) ⊂ Spec A₀` over
some finitely generated `ℤ`-subalgebra `A₀ ⊆ A` (with `I₀` finitely generated and
`I₀ A = I`). The question asks whether there exists a finitely generated `ℤ`-subalgebra
`S` with `A₀ ⊆ S ⊆ A` such that the pullback `Z_S = V(I₀ S) ⊂ Spec S` already has
codimension `≥ 2` (height `≥ 2`).

Stated here directly in terms of integrally closed domains `A`, finitely generated
`ℤ`-subalgebras `A₀ ⊆ S ⊆ A`, and finitely generated ideals `I₀ ⊆ A₀` whose extension to `A`
is proper of height `≥ 2`.

Not stated here: the remark about localizing at a fixed point `x ∈ Z` (note that the same
principal-ideal obstruction via Krull's principal ideal theorem also persists after
localization).
-/

namespace OMA.S_mo_411951

theorem main :
    ∀ (A : Type) [CommRing A] [IsDomain A] [IsIntegrallyClosed A]
      (A₀ : Subalgebra ℤ A), A₀.FG →
      ∀ (I₀ : Ideal A₀), I₀.FG →
        I₀.map A₀.val.toRingHom ≠ ⊤ →
        2 ≤ (I₀.map A₀.val.toRingHom).height →
        ∃ (S : Subalgebra ℤ A) (h : A₀ ≤ S), S.FG ∧
          2 ≤ (I₀.map (Subalgebra.inclusion h).toRingHom).height := by
  sorry

end OMA.S_mo_411951
