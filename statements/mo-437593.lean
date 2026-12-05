import Mathlib

/-!
# Flatness of tensor products of analytic germs

Source: https://mathoverflow.net/questions/437593 (Pelle Steffens, 2022-12-31; CC BY-SA).
Credit: @Toolbloxindex

The source asks “Is it known whether or not this is a flat map of commutive $\mathbb{C}$-algebras?” The claim is that the canonical map from the tensor product of the two local rings of holomorphic germs at the origins to the local ring of holomorphic germs in the combined variables is flat.

Conventions: The dimensions `n` and `m` range over all natural numbers, including zero, and complex coordinate space is `Fin n → ℂ` with origin zero. Mathlib's `Filter.Germ` at the neighborhood filter of zero identifies representatives that agree near zero. The holomorphic germ ring is the `Subalgebra` of germs admitting a representative that is `AnalyticAt ℂ` at zero, with pointwise operations and scalars given by constant germs. The tensor product is Mathlib's algebraic tensor product over ℂ. The canonical algebra map uses `Algebra.TensorProduct.lift` to send a pure tensor to the product of the pullbacks along the first `n` and last `m` coordinate projections. Flatness is `RingHom.Flat` for the underlying ring homomorphism.

Not stated here: The comments' discussion of locality, Noetherianity, localization, completions, and Weierstrass preparation.
-/

namespace OMA.S_mo_437593

open Filter Topology
open scoped TensorProduct

noncomputable section

/-- The complex algebra of all germs at the origin, with scalars given by constant germs. -/
local instance germAlgebra (n : ℕ) : Algebra ℂ ((𝓝 (0 : Fin n → ℂ)).Germ ℂ) :=
  ((Germ.coeRingHom _).comp (Pi.constRingHom (Fin n → ℂ) ℂ)).toAlgebra

/-- The subalgebra of germs at the origin represented by functions analytic there. -/
def holomorphicGerms (n : ℕ) : Subalgebra ℂ ((𝓝 (0 : Fin n → ℂ)).Germ ℂ) where
  carrier := {g | ∃ f : (Fin n → ℂ) → ℂ, AnalyticAt ℂ f 0 ∧ Germ.ofFun f = g}
  zero_mem' := ⟨fun _ => 0, analyticAt_const, rfl⟩
  one_mem' := ⟨fun _ => 1, analyticAt_const, rfl⟩
  add_mem' := fun ⟨f, hf, he⟩ ⟨g, hg, he'⟩ =>
    ⟨f + g, hf.add hg, congrArg₂ (· + ·) he he'⟩
  mul_mem' := fun ⟨f, hf, he⟩ ⟨g, hg, he'⟩ =>
    ⟨f * g, hf.mul hg, congrArg₂ (· * ·) he he'⟩
  algebraMap_mem' c := ⟨fun _ => c, analyticAt_const, rfl⟩

/-- Pulls back holomorphic germs by precomposing their representatives with a complex
continuous linear map. -/
def pullback {a b : ℕ} (p : (Fin a → ℂ) →L[ℂ] (Fin b → ℂ)) :
    ↥(holomorphicGerms b) →ₐ[ℂ] ↥(holomorphicGerms a) :=
  let hp : Tendsto p (𝓝 0) (𝓝 0) := p.map_zero ▸ p.continuous.tendsto 0
  let ambient : ((𝓝 (0 : Fin b → ℂ)).Germ ℂ) →ₐ[ℂ]
      ((𝓝 (0 : Fin a → ℂ)).Germ ℂ) :=
    { toFun := fun g => g.compTendsto p hp
      map_zero' := rfl
      map_one' := rfl
      map_add' := fun x y => Germ.inductionOn x fun _ => Germ.inductionOn y fun _ => rfl
      map_mul' := fun x y => Germ.inductionOn x fun _ => Germ.inductionOn y fun _ => rfl
      commutes' := fun _ => rfl }
  (ambient.comp (holomorphicGerms b).val).codRestrict (holomorphicGerms a)
    (fun ⟨_, f, hf, rfl⟩ => ⟨f ∘ p, hf.comp_of_eq (p.analyticAt 0) p.map_zero, rfl⟩)

/-- The tensor product map given on pure tensors by multiplying the pullbacks along the
first and second coordinate projections. -/
def tensorToGerms (n m : ℕ) :
    (↥(holomorphicGerms n) ⊗[ℂ] ↥(holomorphicGerms m)) →ₐ[ℂ] ↥(holomorphicGerms (n + m)) :=
  let left : (Fin (n + m) → ℂ) →L[ℂ] (Fin n → ℂ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castAdd m i)
  let right : (Fin (n + m) → ℂ) →L[ℂ] (Fin m → ℂ) :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (Fin.natAdd n j)
  Algebra.TensorProduct.lift (pullback left) (pullback right) fun _ _ => Commute.all _ _

theorem main :
    ∀ (n m : ℕ),
      RingHom.Flat (R := ↥(holomorphicGerms n) ⊗[ℂ] ↥(holomorphicGerms m))
        (S := ↥(holomorphicGerms (n + m))) (tensorToGerms n m).toRingHom := by sorry

end

end OMA.S_mo_437593
