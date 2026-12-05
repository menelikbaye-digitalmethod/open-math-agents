import OMAStatements.S_mo_351777
import Mathlib

open OMA.S_mo_351777
set_option maxHeartbeats 1000000 in
 theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_351777.main) := by
  intro h
  let q : Conic := ⟨1,0,0,0,0,0⟩
  let r : Conic := ⟨0,1,0,0,0,0⟩
  let P : Fin 3 → ℂ := ![0,0,1]
  have hP : P ≠ 0 := by
    intro he
    have he2 := congrFun he 2
    simpa [P] using he2
  have hind : ∀ s t : ℂ, q.pencil r s t = ⟨0,0,0,0,0,0⟩ → s = 0 ∧ t = 0 := by
    intro s t e
    constructor
    · have ea := congrArg Conic.a e
      simpa [q,r,Conic.pencil] using ea
    · have eb := congrArg Conic.b e
      simpa [q,r,Conic.pencil] using eb
  have hbase : {p : Fin 3 → ℂ | (∃ i, p i = 1) ∧ q.eval p = 0 ∧ r.eval p = 0}.Finite := by
    apply (Set.finite_singleton P).subset
    intro p hp
    rcases hp with ⟨⟨i, hi⟩, hx, hy⟩
    have hx0 : p 0 ^ 2 = 0 := by simpa [q, Conic.eval] using hx
    have hy0 : p 1 ^ 2 = 0 := by simpa [r, Conic.eval] using hy
    have hp0 : p 0 = 0 := (sq_eq_zero_iff).mp hx0
    have hp1 : p 1 = 0 := (sq_eq_zero_iff).mp hy0
    have hpi : p i = 1 := hi
    have h2 : p 2 = 1 := by
      fin_cases i
      · simp [hp0] at hpi
      · simp [hp1] at hpi
      · exact hpi
    apply Set.mem_singleton_iff.mpr
    funext j
    fin_cases j
    · exact hp0
    · exact hp1
    · exact h2
  obtain ⟨s,t,hst,hc⟩ := h q r hind hbase
  have hz : (q.pencil r s t).eval P = 0 := by
    simp [q,r,P,Conic.pencil,Conic.eval]
  have bad := hc P hP hz
  rcases bad with bad | bad | bad
  · simpa [q,r,P,Conic.pencil] using bad
  · simpa [q,r,P,Conic.pencil] using bad
  · simpa [q,r,P,Conic.pencil] using bad
