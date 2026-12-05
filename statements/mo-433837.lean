import Mathlib

/-! # Can you determine the least degree of a morphism between algebraic curves?
https://mathoverflow.net/questions/433837

A lower bound by degrees of pencils, in the function-field description of smooth
projective geometrically integral curves. The degree of a map is the full
extension degree, including inseparable degree. A pencil is represented by a
finite embedding of the rational function field. Thus this bound applies to
elliptic targets and modular sources as well, without a separability hypothesis.
-/

namespace OMA.S_mo_433837

noncomputable def mapDegree {k K L : Type*} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] (f : K →ₐ[k] L) : ℕ :=
  letI := f.toRingHom.toAlgebra
  Module.finrank K L

def FunctionField (k K : Type*) [Field k] [Field K] [Algebra k K] : Prop :=
  ∃ t : RatFunc k →ₐ[k] K, 0 < mapDegree t

def IsGonality (k K : Type*) [Field k] [Field K] [Algebra k K] (g : ℕ) : Prop :=
  (∃ t : RatFunc k →ₐ[k] K, mapDegree t = g ∧ 0 < g) ∧
    ∀ t : RatFunc k →ₐ[k] K, 0 < mapDegree t → g ≤ mapDegree t

theorem main :
    ∀ (k KX KY : Type) [Field k] [Field KX] [Field KY]
      [Algebra k KX] [Algebra k KY],
      FunctionField k KX → FunctionField k KY →
      ∃ gx gy : ℕ, IsGonality k KX gx ∧ IsGonality k KY gy ∧
        ∀ f : KY →ₐ[k] KX, 0 < mapDegree f → gx ≤ mapDegree f * gy := by sorry

end OMA.S_mo_433837
