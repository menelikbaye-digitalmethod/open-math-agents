import Mathlib
/-! # Moduli stack of cubic surfaces
Source: https://mathoverflow.net/questions/500133
We express the obstruction to an embedding on geometric point groupoids of
the quotient presentations: smooth cubic forms modulo projective linear
changes of coordinates, and nonzero weighted vectors modulo scaling.
An embedding would give the injective, composition-preserving arrow maps below.
-/
namespace OMA.S_mo_500133
abbrev V (K : Type*) := Fin 4 → K
abbrev P (K : Type*) [CommSemiring K] := MvPolynomial (Fin 4) K
def SmoothCubic (K : Type*) [Field K] :=
  {f : P K // f.IsHomogeneous 3 ∧ ∀ v : V K, v ≠ 0 →
    MvPolynomial.eval v f = 0 → ∃ i, MvPolynomial.eval v (MvPolynomial.pderiv i f) ≠ 0}
def CubicArrow {K : Type*} [Field K] (f g : SmoothCubic K) :=
  {T : V K ≃ₗ[K] V K // ∃ c : Kˣ, ∀ v : V K,
      MvPolynomial.eval (T v) g.val = (c : K) * MvPolynomial.eval v f.val}
def SameProjectivity {K : Type*} [Field K] {f g : SmoothCubic K}
    (T U : CubicArrow f g) : Prop :=
  ∃ c : Kˣ, ∀ v : V K, T.val v = (c : K) • U.val v
def WeightedPoint (K : Type*) [Field K] := {x : Fin 5 → K // x ≠ 0}
def WeightedArrow {K : Type*} [Field K] (x y : WeightedPoint K) :=
  {a : Kˣ // ∀ i : Fin 5, y.val i = (a : K) ^ (i.val + 1) * x.val i}
theorem main : ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K],
  ¬ ∃ (F : SmoothCubic K → WeightedPoint K)
    (A : ∀ f g, CubicArrow f g → WeightedArrow (F f) (F g)),
    (∀ f g (T U : CubicArrow f g), A f g T = A f g U → SameProjectivity T U) ∧
    (∀ f (T U W : CubicArrow f f), W.val = T.val.trans U.val →
      (A f f W).val = (A f f U).val * (A f f T).val) := by sorry
end OMA.S_mo_500133
