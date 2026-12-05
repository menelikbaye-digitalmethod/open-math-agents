import OMAStatements.S_mo_188242
import Mathlib
open OMA.S_mo_188242
theorem OMA.solution : type_of% @OMA.S_mo_188242.main := by
  classical
  intro I D b K A χ H x
  constructor
  · intro h
    refine ⟨x (base D b), ?_⟩
    ext s
    by_cases hs : s = base D b
    · simp [hs]
    · obtain ⟨i, hi⟩ : ∃ i, s.val i ≠ b i := by
        by_contra! hn
        exact hs (Subtype.ext (funext hn))
      obtain ⟨c, hc⟩ := (H i _).mp (fun k => h i k s)
      have e := DFunLike.congr_fun hc (s.val i)
      change x (replace D b s i (s.val i)) = _ at e
      have hr : replace D b s i (s.val i) = s := by apply Subtype.ext; simp [replace]
      simpa [hr, Finsupp.single_eq_of_ne hi, Finsupp.single_eq_of_ne hs] using e
  · rintro ⟨c, rfl⟩ i k s
    apply (H i _).mpr _ k
    refine ⟨slice D b (Finsupp.single (base D b) c) s i (b i), ?_⟩
    ext a
    by_cases ha : a = b i
    · subst a; simp
    · have hn : replace D b s i a ≠ base D b := by
        intro e
        exact ha (by simpa [replace, base] using congrArg (fun t : Config D b => t.val i) e)
      change Finsupp.single (base D b) c (replace D b s i a) = _
      rw [Finsupp.single_eq_of_ne hn, Finsupp.single_eq_of_ne ha]
