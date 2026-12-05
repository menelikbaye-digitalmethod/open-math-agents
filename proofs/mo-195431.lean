import OMAStatements.S_mo_195431
import Mathlib
open CategoryTheory OMA.S_mo_195431
namespace OMA.S_mo_195431
variable {K : Type} [Field K]
private theorem pullScalar {a b : SimplexCategory} (f : a ⟶ b) {g} (h : Scalar K b g) : Scalar K a (g ∘ push K f) := by
  induction h with
  | const c => exact Scalar.const c
  | coord v => exact Scalar.coord (v ∘ f.toOrderHom)
  | add _ _ ih jh => exact Scalar.add ih jh
  | mul _ _ ih jh => exact Scalar.mul ih jh
private theorem evalScalar {a : SimplexCategory} {n} (x : Delta K a → Fin n → K) (hx : ∀ i, Scalar K a (fun t => x t i)) (p : MvPolynomial (Fin n) K) : Scalar K a (fun t => MvPolynomial.eval (x t) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa using (Scalar.const (a := a) c)
  | add p q hp hq => simpa [Pi.add_def] using Scalar.add hp hq
  | mul_X p i hp => simpa [Pi.mul_def] using Scalar.mul hp (hx i)
private theorem build {X Y : Type} (P : ∀ a, (Delta K a → X) → Prop) (Q : ∀ a, (Delta K a → Y) → Prop) (hp : Stable P) (hq : Stable Q) (φ : X → Y) (hφ : ∀ a s, P a s → Q a (φ ∘ s)) : ChainTheory P Q φ := by
  let η : plots P hp ⟶ plots Q hq := { app := fun a => TypeCat.ofHom (fun s => ⟨φ ∘ s.val, hφ _ _ s.property⟩), naturality := by intros; rfl }
  exact ⟨hp, hq, η, fun _ _ => rfl, _, rfl⟩
private theorem ast {m r} (F : Fin r → MvPolynomial (Fin m) K) : Stable (APlot K F) := by
  intro a b f s h i
  exact pullScalar f (h i)
private theorem pst {m r} (F : Fin r → MvPolynomial (Fin (m+1)) K) : Stable (PPlot K F) := by
  intro a b f s h
  obtain ⟨v,hv,hw⟩ := h
  exact ⟨v ∘ push K f, fun t => hv _, fun i => pullScalar f (hw i)⟩
end OMA.S_mo_195431
theorem OMA.solution : type_of% @OMA.S_mo_195431.main := by
  intro K _
  constructor
  · intro m n r l F G φ p hp
    apply build _ _ (ast F) (ast G)
    intro a s hs i
    simpa only [Function.comp_apply, hp] using evalScalar (fun t => (s t).val) hs (p i)
  · intro m n r l F G _ _ φ p _ hp
    apply build _ _ (pst F) (pst G)
    intro a s hs
    obtain ⟨v,hv,hw⟩ := hs
    choose y hy he using hp
    refine ⟨y ∘ v, fun t => ?_, fun i => ?_⟩
    · simpa only [Function.comp_apply, hv] using hy (v t)
    · simpa only [Function.comp_apply, he] using evalScalar (fun t => (v t).val) hw (p i)
