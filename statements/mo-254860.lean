import Mathlib

/-! # Basic question on p-adic Hodge theory
Source: https://mathoverflow.net/questions/254860

The formal statement captures the elementary descent calculation behind the
answer: an eigenvector in the scalar extension trivializes a quadratic finite
character, so the resulting one-dimensional representation has Hodge--Tate
weight zero.
-/
namespace OMA.S_mo_254860

structure GAction (G K : Type*) [Group G] [Field K] where
  act : G → K → K
  act_one : ∀ x, act 1 x = x
  act_mul : ∀ g h x, act (g * h) x = act g (act h x)
  act_zero : ∀ g, act g 0 = 0
  act_add : ∀ g x y, act g (x + y) = act g x + act g y
  act_oneK : ∀ g, act g 1 = 1
  act_mulK : ∀ g x y, act g (x * y) = act g x * act g y

theorem main :
    ∀ (G K : Type*) [Group G] [Field K] (A : GAction G K)
      (χ : G →* Kˣ),
      (∀ g : G, (χ g : K) * (χ g : K) = 1) →
      ∀ b : K, b ≠ 0 →
      (∀ g : G, A.act g b = (χ g : K) * b) →
      ∃ f : K →ₗ[K] K, Function.Bijective f ∧
        ∀ g x, A.act g (f x) = f ((χ g : K) * A.act g x) := by sorry
end OMA.S_mo_254860
