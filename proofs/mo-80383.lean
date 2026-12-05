import OMAStatements.S_mo_80383
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_80383.main := by
 intro R _ n _ hb I
 constructor
 · rintro ⟨c,hc,hI⟩
   refine ⟨c 0, ⟨trivial, ?_⟩, hI 0, c,hc,rfl⟩
   intro Q _ hQ
   by_contra h
   have hlt : Q < c 0 := lt_of_le_not_ge hQ h
   apply hb
   refine ⟨Fin.cons Q c, ?_⟩
   apply Fin.strictMono_iff_lt_succ.mpr
   intro i
   refine Fin.cases ?_ (fun j => ?_) i
   · simpa using hlt
   · simpa using hc (Fin.castSucc_lt_succ (i := j))
 · rintro ⟨P,_,hI,c,hc,rfl⟩
   refine ⟨c,hc,fun i => hI.trans ?_⟩
   exact hc.monotone (Fin.zero_le i)
