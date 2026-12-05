import OMAStatements.S_mo_446284

open OMA.S_mo_446284
open Finset

private theorem expansion (E : LinearRecurrence ℤ) (u : ℕ → ℤ)
    (hu : E.IsSolution u) (n : ℕ) :
    u n = ∑ i : Fin E.order, u i * fundamental E i n := by
  classical
  let v : ℕ → ℤ := fun m => ∑ i : Fin E.order, u i * fundamental E i m
  have hv : E.IsSolution v := by
    intro m
    simp only [v, fundamental, E.is_sol_mkSol _ m, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => by
      exact sum_congr rfl fun i _ => by ring
  have hval (i : Fin E.order) : v i = u i := by
    simp [v, fundamental, E.mkSol_eq_init, Pi.single_apply, mul_ite]
  exact congrFun
    ((E.eq_mk_of_is_sol_of_eq_init' hu (fun _ => rfl)).trans
      (E.eq_mk_of_is_sol_of_eq_init' hv hval).symm) n

theorem OMA.solution : type_of% @OMA.S_mo_446284.main := by
  classical
  intro E
  refine ⟨fun i => E.is_sol_mkSol _, ?_⟩
  intro u hu
  constructor
  · refine ⟨fun i => u i, expansion E u hu, ?_⟩
    intro c hc
    funext i
    simpa [fundamental, E.mkSol_eq_init, Pi.single_apply, mul_ite] using (hc i).symm
  · intro m n
    have hshift : E.IsSolution (fun k => u (m + k)) := by
      intro k
      simpa only [Nat.add_assoc] using hu (m + k)
    exact expansion E _ hshift n
