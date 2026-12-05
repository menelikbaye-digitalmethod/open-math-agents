import Mathlib

/-! # Are the morphisms of a star-autonomous category superfluous?
https://mathoverflow.net/questions/427293 -/

namespace OMA.S_mo_427293

/-- A symmetric star-autonomous poset, regarded as a thin category.
The residual encodes the closed adjunction and the dualizing object makes
negation involutive. -/
structure StarPoset (P : Type) [PartialOrder P] where
  tensor : P → P → P
  unit : P
  internalHom : P → P → P
  dualizing : P
  tensor_assoc : ∀ a b c, tensor (tensor a b) c = tensor a (tensor b c)
  tensor_comm : ∀ a b, tensor a b = tensor b a
  unit_tensor : ∀ a, tensor unit a = a
  tensor_mono : ∀ {a b c d}, a ≤ b → c ≤ d → tensor a c ≤ tensor b d
  closed : ∀ a b c, tensor a b ≤ c ↔ a ≤ internalHom b c
  double_dual : ∀ a, internalHom (internalHom a dualizing) dualizing = a

/-- In a poset the core has only identity isomorphisms. Thus the unit and
product comparisons of a strong monoidal duality on the reverse core would
require these equalities. Their failure obstructs the proposed forgetful
functor, before any question about its faithfulness or reconstruction. -/
theorem main : ∃ (P : Type) (_ : PartialOrder P) (C : StarPoset P),
    C.internalHom C.unit C.dualizing ≠ C.unit ∧
    ∃ x y, C.internalHom (C.tensor y x) C.dualizing ≠
      C.tensor (C.internalHom x C.dualizing) (C.internalHom y C.dualizing) := by sorry

end OMA.S_mo_427293
