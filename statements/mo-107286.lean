import Mathlib
/-! # Characterization of zero higher extensions
https://mathoverflow.net/questions/107286 -/
namespace OMA.S_mo_107286
open CategoryTheory Abelian
universe w v u
/-- An exact extension, recorded as a splice of short exact sequences. -/
inductive Chain {C : Type u} [Category.{v} C] [Abelian C] : ℕ → C → C → Type (max u v) where
  | one (S : ShortComplex C) (h : S.ShortExact) : Chain 1 S.X₃ S.X₁
  | step {n : ℕ} {V : C} (S : ShortComplex C) (h : S.ShortExact) (t : Chain n S.X₁ V) : Chain (n+1) S.X₃ V
noncomputable def Chain.cls {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {n : ℕ} {U V : C} (t : Chain n U V) : Ext.{w} U V n :=
  match t with
  | .one _ h => h.extClass
  | .step _ h s => h.extClass.comp s.cls (by omega)
theorem main : ∀ {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {n : ℕ} (_ : 0 < n) {V : C} (S : ShortComplex C) (h : S.ShortExact) (t : Chain n S.X₁ V),
    (Chain.step S h t).cls = (0 : Ext.{w} S.X₃ V (n+1)) ↔ ∃ e : Ext.{w} S.X₂ V n, (Ext.mk₀ S.f).comp e (by omega) = t.cls := by sorry
end OMA.S_mo_107286
