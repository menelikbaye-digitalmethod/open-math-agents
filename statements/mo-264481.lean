import Mathlib
/-!
# Do involutions always stabilize some transverse lagrangians?
Source: https://mathoverflow.net/questions/264481
Credit: @Aryan-Poonacha
Is it true that given two symplectic involutions $\sigma_1, \sigma_2$ there are two lagrangians $L_1,L_2$ such that $V=L_1\oplus L_2$ and $\sigma_1(L_i)=L_i$, $\sigma_2(L_i)=L_i$ for $i=1,2$? This is its only question. It had no accepted
answer on 2026-11-29. The answer and proof here are this submission's own.
An involution may be the identity. Each of the two automorphisms must preserve each lagrangian.
-/
namespace OMA.S_mo_264481

universe u v

theorem main : ∀ {F : Type u} [Field F] (hF : (2 : F) ≠ 0)
    {V : Type v} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (n : ℕ) (hn : 4 ≤ 2 * n) (hdim : Module.finrank F V = 2 * n)
    (b : V →ₗ[F] V →ₗ[F] F) (halt : ∀ x : V, b x x = 0)
    (hnd : ∀ x : V, (∀ y : V, b x y = 0) → x = 0)
    (s₁ s₂ : V ≃ₗ[F] V) (hi₁ : s₁ ^ 2 = 1) (hi₂ : s₂ ^ 2 = 1)
    (hb₁ : ∀ x y : V, b (s₁ x) (s₁ y) = b x y)
    (hb₂ : ∀ x y : V, b (s₂ x) (s₂ y) = b x y),
    ∃ L₁ L₂ : Submodule F V, IsCompl L₁ L₂ ∧
      ∀ L : Submodule F V, (L = L₁ ∨ L = L₂) →
        Module.finrank F L = n ∧ (∀ x ∈ L, ∀ y ∈ L, b x y = 0) ∧
        L.map s₁.toLinearMap = L ∧ L.map s₂.toLinearMap = L := by
  sorry

end OMA.S_mo_264481
