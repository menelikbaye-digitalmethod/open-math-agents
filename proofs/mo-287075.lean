import OMAStatements.S_mo_287075
import Mathlib
open OMA.S_mo_287075

theorem OMA.solution : type_of% @OMA.S_mo_287075.main := by
  have vanish (T : HSIntertwiner) (i j : ℕ) : T.val (i,j) = 0 := by
    obtain ⟨hs, comm⟩ := T.property
    have diag (k : ℕ) : T.val (k,k) = T.val (0,0) := by simpa using comm k 0 k 0
    have h := hs.comp_injective (i := fun k : ℕ => (k,k)) (fun _ _ h => congrArg Prod.fst h)
    have hc : Summable (fun _ : ℕ => ‖T.val (0,0)‖ ^ 2) := by simpa [Function.comp_def, diag] using h
    have hz := (summable_const_iff (β := ℕ) _).1 hc
    by_cases hij : i = j
    · subst j
      simpa [diag] using (show T.val (0,0) = 0 by simpa using hz)
    · simpa [hij] using comm j j i j
  have sub : Subsingleton HSIntertwiner := ⟨fun x y => Subtype.ext (funext (fun ⟨i,j⟩ => (vanish x i j).trans (vanish y i j).symm))⟩
  refine ⟨sub, ?_⟩
  rintro ⟨e⟩
  have := congrArg e (sub.elim (e.symm 0) (e.symm 1))
  simpa using this
