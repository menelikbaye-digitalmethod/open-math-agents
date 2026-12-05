import Mathlib

/-!
# Free vector space on a filtered limit

Source: https://mathoverflow.net/questions/393711
Credit: @Aryan-Poonacha

Does the functor $\bar{F}: \Set \to \Coalg_K$ preserve filtered limits?
Yes. I read the question and all comments on 2026-11-29 UTC. It had
no answers. Hadrian Heine (2021-05-25, edited 2021-05-31) proves
injectivity by separating a finite set of points at one stage. The
remaining argument for existence is this submission's own. The
statement expresses preservation by the universal property of the
limit cone against all cocommutative coalgebras. The pro-vector-space
description in the question reformulates the same ask.
-/

namespace OMA.S_mo_393711

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

universe u v w s t

noncomputable def push {K : Type u} [Field K] {S : Type v} {T : Type w} (f : S → T) :
    (S →₀ K) →ₗ[K] (T →₀ K) :=
  Finsupp.linearCombination K (fun x : S => Finsupp.single (f x) (1 : K))

noncomputable def diagonal (K : Type u) [Field K] (S : Type v) :
    (S →₀ K) →ₗ[K] ((S →₀ K) ⊗[K] (S →₀ K)) :=
  Finsupp.linearCombination K (fun x : S =>
    Finsupp.single x (1 : K) ⊗ₜ[K] Finsupp.single x (1 : K))

noncomputable def augmentation (K : Type u) [Field K] (S : Type v) :
    (S →₀ K) →ₗ[K] K :=
  Finsupp.linearCombination K (fun _ : S => (1 : K))

def IsMapToFree {K : Type u} [Field K] {A : Type v} [AddCommGroup A] [Module K A]
    [Coalgebra K A] {S : Type w} (f : A →ₗ[K] (S →₀ K)) : Prop :=
  (∀ a : A, diagonal K S (f a) =
    TensorProduct.map f f ((Coalgebra.comul : A →ₗ[K] A ⊗[K] A) a)) ∧
  ∀ a : A, augmentation K S (f a) = (Coalgebra.counit : A →ₗ[K] K) a

theorem main :
    ∀ (K : Type u) [Field K] (I : Type v) [Category.{s} I] [IsFiltered I]
    (X : Iᵒᵖ ⥤ Type w) (c : Cone X) (hc : IsLimit c)
    (A : Type t) [AddCommGroup A] [Module K A] [Coalgebra K A]
    (hcomm : ∀ a : A, (TensorProduct.comm K A A) ((Coalgebra.comul : A →ₗ[K] A ⊗[K] A) a) =
      (Coalgebra.comul : A →ₗ[K] A ⊗[K] A) a)
    (p : (i : Iᵒᵖ) → A →ₗ[K] (X.obj i →₀ K))
    (hp : ∀ i, IsMapToFree (p i))
    (hnat : ∀ {i j : Iᵒᵖ} (f : i ⟶ j),
      (push (K := K) (fun x : X.obj i => X.map f x)).comp (p i) = p j),
    ∃! q : A →ₗ[K] (c.pt →₀ K), IsMapToFree q ∧
      ∀ i : Iᵒᵖ, (push (K := K) (fun x : c.pt => c.π.app i x)).comp q = p i := by
  sorry
end OMA.S_mo_393711
