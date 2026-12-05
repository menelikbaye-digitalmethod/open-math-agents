import Mathlib

/-! # Constructing δ for the augmented Chevalley–Eilenberg complex
Source: https://mathoverflow.net/questions/339004

The augmentation is placed in degree zero, and exterior degree n in degree n+1.
We use the exactness stated in the question. The conclusion includes the
augmentation homotopy. The differential is specified on decomposable tensors,
with right multiplication in the enveloping algebra. -/

open scoped TensorProduct

namespace OMA.S_mo_339004

universe u
abbrev CE (K G : Type u) [Field K] [LieRing G] [LieAlgebra K G] : ℕ → Type u
  | 0 => K
  | n + 1 => (⋀[K]^n G) ⊗[K] UniversalEnvelopingAlgebra K G

instance (K G : Type u) [Field K] [LieRing G] [LieAlgebra K G]
    (n : ℕ) : AddCommGroup (CE K G n) := by
  cases n <;> infer_instance

instance (K G : Type u) [Field K] [LieRing G] [LieAlgebra K G]
    (n : ℕ) : Module K (CE K G n) := by
  cases n <;> infer_instance

theorem main : ∀ (K G : Type u) [Field K] [LieRing G] [LieAlgebra K G]
    [FiniteDimensional K G]
    (d : ∀ n, CE K G (n+1) →ₗ[K] CE K G n)
    (ε : UniversalEnvelopingAlgebra K G →ₐ[K] K),
    (∀ x : G, ε (UniversalEnvelopingAlgebra.ι K x) = 0) →
    (∀ u : UniversalEnvelopingAlgebra K G,
      d 0 (exteriorPower.ιMulti K 0 (Fin.elim0 : Fin 0 → G) ⊗ₜ[K] u) = ε u) →
    (∀ (n : ℕ) (x : Fin (n+2) → G) (u : UniversalEnvelopingAlgebra K G),
      d (n+2) (exteriorPower.ιMulti K (n+2) x ⊗ₜ[K] u) =
        (∑ i : Fin (n+2), (-1 : K)^i.val •
          (exteriorPower.ιMulti K (n+1) (x ∘ i.succAbove) ⊗ₜ[K]
            (u * UniversalEnvelopingAlgebra.ι K (x i)))) +
        ∑ i : Fin (n+2), ∑ j : Fin (n+1),
          if i < i.succAbove j then
            (-1 : K)^(i.val + (i.succAbove j).val) •
              (exteriorPower.ιMulti K (n+1)
                (Fin.cons ⁅x i, x (i.succAbove j)⁆ (x ∘ i.succAbove ∘ j.succAbove)) ⊗ₜ[K] u)
          else 0) →
    (∀ (x : G) (u : UniversalEnvelopingAlgebra K G),
      d 1 (exteriorPower.ιMulti K 1 (fun _ => x) ⊗ₜ[K] u) =
        exteriorPower.ιMulti K 0 (Fin.elim0 : Fin 0 → G) ⊗ₜ[K]
          (u * UniversalEnvelopingAlgebra.ι K x)) →
    (∀ n, LinearMap.range (d (n+1)) = LinearMap.ker (d n)) →
    ∃ δ : ∀ n, CE K G n →ₗ[K] CE K G (n+1),
      d 0 ∘ₗ δ 0 = LinearMap.id ∧
      ∀ n, d (n+1) ∘ₗ δ (n+1) + δ n ∘ₗ d n = LinearMap.id := by
  sorry

end OMA.S_mo_339004
