import OMAStatements.S_mo_162629
import Mathlib
open OMA.S_mo_162629
 theorem OMA.solution : type_of% @OMA.S_mo_162629.main := by
  intro d a n h
  dsimp only
  constructor
  · simp
  let K := (i : Fin (d+1)) → Fin (n i + 1)
  let T := {b : Row (d+1) // ∀ i, a i.succ ≤ b i ∧ b i ≤ a i.castSucc}
  let b (k : K) : Row (d+1) := fun i => a i.succ + (k i).val
  have H (i) := h i
  simp only [gaps] at H
  let f : K ≃ T := {
    toFun := fun k => ⟨b k, fun i => by dsimp [b]; have := (k i).isLt; have := H i; omega⟩
    invFun := fun t i => ⟨(t.val i - a i.succ).toNat, by have := t.property i; have := H i; omega⟩
    left_inv := by intro k; funext i; apply Fin.ext; dsimp [b]; omega
    right_inv := by intro t; apply Subtype.ext; funext i; have := t.property i; dsimp [b]; omega }
  refine ⟨b, ?_, ?_⟩
  · intro k i
    have hh := H i.succ
    change a i.castSucc.succ + _ - (a i.succ.succ + _) = _
    rw [show i.castSucc.succ = i.succ.castSucc from rfl]
    omega
  · let g : (Σ k : K, Pat (d+1) (b k)) ≃ Pat (d+2) a := Equiv.sigmaCongrLeft (β := fun t : T => Pat (d+1) t.val) f
    refine ⟨g.symm, ?_⟩
    intro p
    obtain ⟨⟨k,q⟩, rfl⟩ := g.surjective p
    rw [g.symm_apply_apply]
    apply congrArg (gaps (d := d))
    funext i
    change Fin.lastCases ((∑ j, a j) - ∑ j, b k j) (diag q) i.castSucc = diag q i
    exact Fin.lastCases_castSucc i
