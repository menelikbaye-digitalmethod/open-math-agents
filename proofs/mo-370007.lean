import OMAStatements.S_mo_370007
import Mathlib
namespace OMA.S_mo_370007
noncomputable def raw {A B} (f : Map A B) : Free A →ₗ[ℝ] Tangent B := Finsupp.linearCombination ℝ (fun t : Gen A => inc (push f t.1) t.2)
@[simp] theorem raw_gen {A B} (f : Map A B) (p : Plot A) (v) : raw f (gen p v) = inc (push f p) v := by simp [raw,gen]
theorem vanish {A} {x : Free A} (h : Rel A x) : (relations A).mkQ x = 0 := (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span h)
theorem respects {A B} (f : Map A B) : relations A ≤ (raw f).ker := by
  apply Submodule.span_le.mpr
  intro x hx
  change raw f x = 0
  change Rel A x at hx
  cases hx with
  | add p v w =>
    have H := vanish (Rel.add (A := B) (push f p) v w)
    simp only [map_sub, raw_gen, inc] at H ⊢
    exact H
  | scale p r v =>
    have H := vanish (Rel.scale (A := B) (push f p) r v)
    simp only [map_sub, map_smul, raw_gen, inc] at H ⊢
    exact H
  | change p q h sm hz maps triangle v =>
    have H := vanish (Rel.change (A := B) (push f p) (push f q) h sm hz maps (fun z => congrArg f.f (triangle z)) v)
    simp only [map_sub, raw_gen, inc] at H ⊢
    exact H
noncomputable def deriv {A B} (f : Map A B) : Tangent A →ₗ[ℝ] Tangent B := (relations A).liftQ (raw f) (respects f)
@[simp] theorem action {A B} (f : Map A B) (p : Plot A) (v) : deriv f (inc p v) = inc (push f p) v := raw_gen f p v
theorem uniq {A B} (l m : Tangent A →ₗ[ℝ] Tangent B) (h : ∀ p v, l (inc p v) = m (inc p v)) : l = m := by
  have he : l.comp (relations A).mkQ = m.comp (relations A).mkQ := by
    apply Finsupp.lhom_ext'
    intro t
    apply LinearMap.ext_ring
    exact h t.1 t.2
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := (relations A).mkQ_surjective x
  exact LinearMap.congr_fun he y
end OMA.S_mo_370007
open OMA.S_mo_370007
theorem OMA.solution : type_of% @OMA.S_mo_370007.main := by
  refine ⟨fun _ _ f => deriv f, fun _ _ => action, ?_, ?_⟩
  · intro A
    apply uniq
    intro p v
    rw [action]
    rfl
  · intro A B C f g
    apply uniq
    intro p v
    change deriv (comp g f) (inc p v) = deriv g (deriv f (inc p v))
    rw [action, action f, action g]
    rfl
