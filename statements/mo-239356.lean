import Mathlib
/-! Finite dimensionality of Ext(M,N) — https://mathoverflow.net/questions/239356

Additional ring condition: module-finiteness over the center. The finite-free resolution model computes all positive degrees; such resolutions exist by left Noetherianity. Use the stated degree-zero result also for N paired with itself.
-/
namespace OMA.S_mo_239356
open scoped TensorProduct
abbrev F (R : Type) (r : ℕ → ℕ) (n : ℕ) := Fin (r n) → R
noncomputable def pre {K R A B N : Type} [Field K] [Ring R] [Algebra K R] [AddCommGroup A] [AddCommGroup B] [AddCommGroup N] [Module R A] [Module R B] [Module R N] [Module K N] [IsScalarTower K R N] (d : A →ₗ[R] B) : (B →ₗ[R] N) →ₗ[K] (A →ₗ[R] N) where
 toFun f := f.comp d
 map_add' _ _ := rfl
 map_smul' _ _ := rfl
 theorem main : ∀ (K R : Type) [Field K] [CharZero K] [Ring R] [Algebra K R] [IsNoetherianRing R],
 (∀ (L : Type) [Field L] [Algebra K L], IsNoetherianRing (R ⊗[K] L)) →
 (∀ (P : ModuleCat.{0} R) [IsSimpleModule R P] (f : Module.End R P), ∃ p : Polynomial K, p ≠ 0 ∧ ∀ x : P, p.sum (fun i a => (algebraMap K R a) • ((f ^ i) x)) = 0) →
 (∃ (t : ℕ) (b : Fin t → R), ∀ r : R, ∃ c : Fin t → R, (∀ i s, c i * s = s * c i) ∧ r = ∑ i, c i * b i) →
 ∀ (M N : Type) [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] [IsSimpleModule R M] [IsSimpleModule R N] [Module K N] [IsScalarTower K R N] [FiniteDimensional K (Module.End R N)],
 ∀ (r : ℕ → ℕ) (d : ∀ n, F R r (n+1) →ₗ[R] F R r n) (a : F R r 0 →ₗ[R] M), Function.Surjective a → LinearMap.range (d 0) = LinearMap.ker a → (∀ n, LinearMap.range (d (n+1)) = LinearMap.ker (d n)) →
 FiniteDimensional K (M →ₗ[R] N) ∧ ∀ n, let u := pre (K := K) (N := N) (d n); let v := pre (K := K) (N := N) (d (n+1)); FiniteDimensional K (v.ker ⧸ u.range.comap v.ker.subtype) := by sorry
end OMA.S_mo_239356
