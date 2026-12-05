import OMAStatements.S_mo_241530
import Mathlib
open OMA.S_mo_241530

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_241530.main) := by
  have h (p v w : Plane) (hv : 0 < g p v v) (hw : 0 < g p w w) : bisec p v w = gaussian p := by
    unfold bisec
    apply (div_eq_iff (mul_ne_zero hv.ne' hw.ne')).2
    unfold g J
    dsimp
    ring
  have eqs : {k : ℝ | ∃ p v w : Plane, 0 < g p v v ∧ 0 < g p w w ∧ k = bisec p v w} = Set.range gaussian := by
    ext k
    constructor
    · rintro ⟨p,v,w,hv,hw,rfl⟩
      exact ⟨p,(h p v w hv hw).symm⟩
    · rintro ⟨p,rfl⟩
      have hp : 0 < g p (1,0) (1,0) := by
        simp [g,scale]
        positivity
      exact ⟨p,(1,0),(1,0),hp,hp,(h p _ _ hp hp).symm⟩
  rw [eqs]
  exact lt_irrefl _
