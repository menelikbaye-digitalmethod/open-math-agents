import OMAStatements.S_mo_286430
import Mathlib

open OMA.S_mo_286430

theorem OMA.solution : type_of% @OMA.S_mo_286430.main := by
  intro d hd R A _ _ _ H j L stable
  let f (g : H) (x : L) : L := ⟨g.val.val * x.val, stable g x⟩
  let F (g : H) : Quotient (scalarRel R L) → Quotient (scalarRel R L) := Quotient.map (f g) (by
    intro x y h
    change ∃ u : Rˣ, u • y.val = x.val at h
    obtain ⟨u, hu⟩ := h
    change ∃ u : Rˣ, u • (g.val.val * y.val) = g.val.val * x.val
    refine ⟨u, ?_⟩
    rw [← hu]
    simpa only [Units.smul_def] using (Matrix.mul_smul g.val.val (u : R) y.val).symm)
  have hone (q : Quotient (scalarRel R L)) : F 1 q = q := by
    induction q using Quotient.inductionOn with
    | _ x =>
      change Quotient.mk _ (f 1 x) = Quotient.mk _ x
      apply congrArg
      apply Subtype.ext
      change 1 * x.val = x.val
      exact Matrix.one_mul _
  have hmul (g h : H) (q : Quotient (scalarRel R L)) : F (g*h) q = F g (F h q) := by
    induction q using Quotient.inductionOn with
    | _ x =>
      change Quotient.mk _ (f (g*h) x) = Quotient.mk _ (f g (f h x))
      apply congrArg
      apply Subtype.ext
      exact Matrix.mul_assoc _ _ _
  exact ⟨{ smul := F, one_smul := hone, mul_smul := hmul }, fun _ _ => rfl⟩
