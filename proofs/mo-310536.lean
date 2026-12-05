import OMAStatements.S_mo_310536
import Mathlib

open OMA.S_mo_310536

theorem OMA.solution : type_of% @OMA.S_mo_310536.main := by
  intro n r U hU
  classical
  constructor
  · intro j hj
    let L (i : Fin (n+1)) : Jet n r →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)
    have h (i : Fin (n+1)) : fderiv ℝ (Y (n:=n) (r:=r) i) j = L i :=
      (L i).hasFDerivAt.fderiv
    simp only [h]
    apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    have he := congrArg (fun f : Jet n r →L[ℝ] ℝ => f (0, Pi.single i 1)) hc
    simpa [ContinuousLinearMap.sum_apply, L, Pi.single_apply] using he
  · refine ⟨fun x => (x, 0), Prod.fst, by fun_prop, by fun_prop,
      hU.preimage (by fun_prop), ?_, fun _ => rfl, ?_⟩
    · ext j
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨hx, rfl⟩
      · rintro ⟨hj, hz⟩
        have e : (j.1, (0 : V (n+1))) = j := Prod.ext rfl hz.symm
        exact ⟨j.1, e.symm ▸ hj, e⟩
    · intro j hj h
      exact Prod.ext rfl h.symm
