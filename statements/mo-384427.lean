import Mathlib
/-! # How can we generalize the finite type property so that global sections still have the same property?
https://mathoverflow.net/questions/384427 -/
namespace OMA.S_mo_384427
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
noncomputable abbrev B (k : Type u) [Field k] := Spec (CommRingCat.of k)
variable {k : Type u} [Field k]
inductive Generated : {X : Scheme.{u}} → (X ⟶ B k) → Prop
| space (n : ℕ) : Generated (Spec.map (CommRingCat.ofHom (MvPolynomial.C (σ := Fin n) (R := k))))
| prod {X Y : Scheme} {f : X ⟶ B k} {g : Y ⟶ B k} : Generated f → Generated g → Generated (pullback.fst f g ≫ f)
| closed {X Z : Scheme} {f : X ⟶ B k} (i : Z ⟶ X) [IsClosedImmersion i] : Generated f → Generated (i ≫ f)
| opened {X Z : Scheme} {f : X ⟶ B k} (i : Z ⟶ X) [IsOpenImmersion i] : Generated f → Generated (i ≫ f)
| glue {X : Scheme} {f : X ⟶ B k} (s : Finset X.Opens) : (∀ x : X, ∃ U ∈ s, x ∈ U) → (∀ U ∈ s, Generated (U.ι ≫ f)) → Generated f
| affinize {X : Scheme} {f : X ⟶ B k} : Generated f → Generated (Spec.map f.appTop ≫ Spec.map (Scheme.ΓSpecIso (CommRingCat.of k)).inv)
def FiniteExtensions {X : Scheme.{u}} (f : X ⟶ B k) : Prop := ∀ {D T : Scheme.{u}} (j : D ⟶ T), (∃ t : T, ∀ U : T.Opens, t ∈ U → U = ⊤) → (∀ R : CommRingCat.{u}, Function.Injective (fun a : T ⟶ Spec R => j ≫ a)) → ∀ (d : D ⟶ X) (b : T ⟶ B k), {a : T ⟶ X | j ≫ a = d ∧ a ≫ f = b}.Finite
theorem main : ∀ {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ B k), Generated f → FiniteExtensions f := by sorry
end OMA.S_mo_384427
