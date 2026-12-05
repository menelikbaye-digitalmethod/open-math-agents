import Mathlib
/-! # Maps between minimal algebras
https://mathoverflow.net/questions/485994

We work in the underlying graded algebras: neither the differentials nor
commutation signs are needed. The degree-k part of the Hirsch splitting
is the direct sum of the lower-stage terms and the new generators.
-/
namespace OMA.S_mo_485994
open Set
variable {A : Type*} [Ring A] [Algebra ℚ A]
def stage (H : ℕ → Submodule ℚ A) (k : ℕ) : Subalgebra ℚ A :=
  Algebra.adjoin ℚ {x | ∃ i ≤ k, x ∈ H i}
def lower (H : ℕ → Submodule ℚ A) (k : ℕ) : Subalgebra ℚ A :=
  Algebra.adjoin ℚ {x | ∃ i < k, x ∈ H i}
/-- The projection to the chosen generators in the degree-k Hirsch splitting. -/
structure Split (H : ℕ → Submodule ℚ A) (k : ℕ) where
  gen : Submodule ℚ (H k)
  proj : H k →ₗ[ℚ] gen
  fixGen : ∀ x : gen, proj x = x
  kerLower : ∀ x : H k, proj x = 0 ↔ (x : A) ∈ lower H k

theorem main : ∀ {A B : Type*} [Ring A] [Ring B] [Algebra ℚ A] [Algebra ℚ B]
    (H : ℕ → Submodule ℚ A) (J : ℕ → Submodule ℚ B)
    (p : ∀ i, A →ₗ[ℚ] H i) (q : ∀ i, B →ₗ[ℚ] J i)
    (_hq : ∀ i (y : J i), q i y = y)
    (f : A →ₐ[ℚ] B) (g : ∀ i, H i →ₗ[ℚ] J i)
    (_hg : ∀ i (x : H i), (g i x : B) = f x)
    (_graded : ∀ i x, g i (p i x) = q i (f x))
    (k : ℕ) (V : Split H k) (W : Split J k),
    ∃ t : V.gen →ₗ[ℚ] W.gen, (∀ x, t (V.proj x) = W.proj (g k x)) ∧
      (Function.Surjective f → (stage H k).map f = stage J k ∧ Function.Surjective t) := by sorry
end OMA.S_mo_485994
