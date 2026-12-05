import OMAStatements.S_mo_448921

namespace CoendCounterexample
open OMA.S_mo_448921

/-- Query the same continuation twice and evaluate the first function at the second index. -/
private def observe (W : Type) (x : tVal Unit Bool Bool Bool W W) : Bool :=
  x (fun p => x (fun q => p.2 (q.1, ())))

private def twoQueries : tVal Unit Bool Bool Bool Bool Bool :=
  fun k => k (false, fun p => p.1) || k (true, fun _ => false)

private def oneQuery : tVal Unit Bool Bool Bool Bool Bool :=
  fun k => k (false, fun _ => false)

end CoendCounterexample
open CoendCounterexample OMA.S_mo_448921 in
theorem OMA.solution : type_of% @OMA.S_mo_448921.main := by
  intro h
  obtain ⟨m, hm, _⟩ := h Unit Bool Bool Bool Bool observe (fun _ _ _ _ => rfl)
  have heq : evalLeg Unit Bool Bool Bool Bool twoQueries =
      evalLeg Unit Bool Bool Bool Bool oneQuery := by
    funext k
    simp [evalLeg, twoQueries, oneQuery]
  have bad := (hm Bool twoQueries).symm.trans ((congrArg m heq).trans (hm Bool oneQuery))
  exact Bool.noConfusion bad
