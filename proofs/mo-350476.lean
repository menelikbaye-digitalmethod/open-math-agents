import OMAStatements.S_mo_350476

/-!
David E. Speyer's counterexample at https://mathoverflow.net/a/350489
uses the order ideals of a poset consisting of an antichain underneath a chain.
For an antichain of size three and a chain of size one, these ideals form a
Boolean cube with one additional top element. The two sums are 16 and 20,
whose difference equals the number of join-irreducibles.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_350476.main) := by
  intro bound
  have h := bound (WithTop (Bool × Bool × Bool))
  revert h
  decide +kernel
