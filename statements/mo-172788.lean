import Mathlib

namespace OMA.S_mo_172788

structure SymplecticManifold where
  M : Type
  SmoothFunctions : Type
  VectorFields : Type
  eval : SmoothFunctions → M → ℝ
  ω : M → VectorFields → VectorFields → ℝ
  X : SmoothFunctions → VectorFields
  d : SmoothFunctions → M → VectorFields → ℝ
  hamiltonian : ∀ (f : SmoothFunctions) (x : M) (v : VectorFields),
    ω x (X f) v = d f x v
  poissonBracket : SmoothFunctions → SmoothFunctions → SmoothFunctions
  poissonBracket_def : ∀ (f g : SmoothFunctions) (x : M),
    eval (poissonBracket f g) x = ω x (X f) (X g)
  pullback : (M → M) → SmoothFunctions → SmoothFunctions
  pullback_eval : ∀ (φ : M → M) (f : SmoothFunctions) (x : M),
    eval (pullback φ f) x = eval f (φ x)
  pullback_vector : (M → M) → VectorFields → VectorFields
  pullback_d : ∀ (φ : M → M) (f : SmoothFunctions) (x : M) (v : VectorFields),
    d (pullback φ f) x v = d f (φ x) (pullback_vector φ v)
  symplectomorphism : (M → M) → Prop
  symplectomorphism_def : ∀ (φ : M → M),
    symplectomorphism φ ↔
      ∀ (x : M) (v w : VectorFields),
        ω (φ x) (pullback_vector φ v) (pullback_vector φ w) = ω x v w
  pullback_vector_inv : (M → M) → VectorFields → VectorFields
  pullback_vector_inv_spec : ∀ (φ : M → M), symplectomorphism φ →
    ∀ (v : VectorFields), pullback_vector φ (pullback_vector_inv φ v) = v
  ω_separating : ∀ (x : M) (u w : VectorFields),
    (∀ (v : VectorFields), ω x u v = ω x w v) → u = w
  eval_ext : ∀ (f g : SmoothFunctions),
    (∀ (x : M), eval f x = eval g x) → f = g

theorem main :
    ∀ (M : SymplecticManifold) (φ : M.M → M.M), M.symplectomorphism φ →
      ∀ (f g : M.SmoothFunctions),
        M.poissonBracket (M.pullback φ f) (M.pullback φ g)
          = M.pullback φ (M.poissonBracket f g) := by
  sorry

end OMA.S_mo_172788
