import OMAStatements.S_arxiv_2610_01596

open OMA.S_arxiv_2610_01596

private def orbit : List Word := [
  [0,2,4,1,5,7,3,8,6],
  [0,2,4,7,5,1,6,8,3],
  [0,2,5,3,8,4,6,1,7],
  [0,2,6,3,5,7,1,8,4],
  [0,2,7,3,1,4,6,8,5],
  [0,2,8,3,5,1,6,4,7],
  [0,3,1,6,2,4,8,5,7],
  [0,3,5,7,4,8,1,6,2],
  [0,4,1,3,5,8,6,2,7],
  [0,4,6,2,7,5,8,1,3],
  [0,5,1,3,7,4,6,8,2],
  [0,5,1,8,2,4,6,3,7],
  [0,5,3,6,8,1,7,2,4],
  [0,5,7,2,8,1,3,6,4],
  [0,6,1,3,8,4,2,5,7],
  [0,6,8,1,4,2,7,3,5],
  [0,7,1,3,5,2,6,8,4],
  [0,7,3,8,1,5,2,4,6]]

private theorem closedOrbit :
    ∀ a ∈ orbit, ∀ b ∈ sameOrSmaller a, b ∈ orbit := by
  have h : orbit.all (fun a => (sameOrSmaller a).all (fun b => orbit.contains b)) = true := by
    decide +kernel
  simpa using h

private theorem orbitLength : ∀ a ∈ orbit, a.length = 9 := by
  have h : orbit.all (fun a => a.length == 9) = true := by decide
  simpa using h

private instance (p : Word) : Decidable (valid p) := by unfold valid; infer_instance
private instance (p q : Word) : Decidable (step p q) := by unfold step; infer_instance

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2610_01596.main) := by
  intro h
  let p : Word := [0,2,4,1,5,7,3,8,6]
  have untangle : Relation.ReflTransGen step p [0] := by
    apply Relation.ReflTransGen.tail (b := [0,1,2]) _ (by decide)
    apply Relation.ReflTransGen.tail (b := [0,3,1,2,4]) _ (by decide)
    apply Relation.ReflTransGen.tail (b := [0,3,5,6,1,2,4]) _ (by decide)
    apply Relation.ReflTransGen.tail (b := [0,7,8,3,5,6,1,2,4]) _ (by decide)
    apply Relation.ReflTransGen.tail (b := [0,2,4,1,6,8,3,5,7]) _ (by decide)
    apply Relation.ReflTransGen.tail (b := [0,2,4,1,6,10,3,5,7,9,8]) _ (by decide)
    apply Relation.ReflTransGen.tail (b := [0,2,4,1,7,9,3,5,6,10,8]) _ (by decide)
    apply Relation.ReflTransGen.tail (b := [0,2,4,1,5,7,3,8,6]) _ (by decide)
    exact .refl
  have bounded := h p (by decide) untangle
  have preserved {q : Word} (path : Relation.ReflTransGen
      (fun a b => step a b ∧ b.length ≤ p.length) p q) : q ∈ orbit := by
    induction path with
    | refl => decide
    | @tail a b _ hab ih =>
      rcases hab with ⟨⟨_,hm | ⟨hl,_⟩⟩,hb⟩
      · exact closedOrbit a ih b hm
      · have ha := orbitLength a ih
        change b.length ≤ 9 at hb
        omega
  exact (by decide : ([0] : Word) ∉ orbit) (preserved bounded)
