import OMAStatements.S_mo_283378
import Mathlib
open FirstOrder FirstOrder.Language
 theorem OMA.solution : type_of% @OMA.S_mo_283378.main := by
  classical
  intro L T
  constructor
  · intro h n
    obtain ⟨s,f,hf⟩ := h n
    refine ⟨s,f,?_⟩
    intro M _ _ _ _ x y hxy p
    obtain ⟨i,hi⟩ := hf M p
    exact (hi x).symm.trans ((hxy i).trans (hi y))
  · intro h n
    obtain ⟨k,g,hg⟩ := h n
    let atom (b : Fin k → Bool) : L.Formula (Fin n) :=
      Formula.iInf (fun i => if b i then g i else (g i).not)
    let form (A : (Fin k → Bool) → Bool) : L.Formula (Fin n) :=
      Formula.iSup (fun b : {b // A b = true} => atom b.val)
    let e := Fintype.equivFin ((Fin k → Bool) → Bool)
    refine ⟨_,fun i => form (e.symm i),?_⟩
    intro M _ _ _ _ p
    let pat (x : Fin n → M) (i : Fin k) : Bool := decide ((g i).Realize x)
    let A := fun b => decide (∃ x, p.Realize x ∧ pat x = b)
    refine ⟨e A,?_⟩
    intro x
    have ha (b : Fin k → Bool) : (atom b).Realize x ↔ pat x = b := by
      rw [funext_iff]
      simp only [atom, Formula.realize_iInf]
      apply forall_congr'
      intro i
      cases hi : b i <;> simp [pat, Formula.realize_not]
    simp only [Equiv.symm_apply_apply, form, Formula.realize_iSup, ha]
    constructor
    · rintro ⟨⟨b,hb⟩, hpat⟩
      have hmem : ∃ y, p.Realize y ∧ pat y = b := of_decide_eq_true hb
      obtain ⟨y,hy,hyp⟩ := hmem
      apply (hg M y x (fun i => ?_) p).mp hy
      have hi := congrFun (hyp.trans hpat.symm) i
      simpa [pat] using hi
    · intro hx
      exact ⟨⟨pat x, decide_eq_true ⟨x,hx,rfl⟩⟩,rfl⟩
