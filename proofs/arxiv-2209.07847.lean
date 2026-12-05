import OMAStatements.S_arxiv_2209_07847

open OMA.S_arxiv_2209_07847

private def generators : List ℕ := [21, 37, 69, 133, 25, 14, 38]
private def cycle (b : List ℕ) : ULift (ZMod 2) := if b = [21, 37, 69, 133, 14] then 1 else 0
private def dual (b : List ℕ) : ULift (ZMod 2) :=
  if [[21, 37, 69, 133, 14], [21, 69, 133, 25, 38], [21, 69, 133, 14, 38], [37, 69, 133, 25, 14], [37, 69, 133, 25, 38]].contains b then 1 else 0

private theorem torFive : hasTor (ULift (ZMod 2)) generators 5 := by
  refine ⟨255, cycle, dual, ?_, ?_, ?_⟩
  · have basis : basisAt generators 4 255 = [[69, 133, 25, 38]] := by decide +kernel
    intro a ha
    change a ∈ basisAt generators 4 255 at ha
    rw [basis] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    subst a
    decide +kernel
  · have basis : basisAt generators 6 255 = [[21, 37, 69, 133, 25, 14], [21, 37, 69, 133, 25, 38], [21, 37, 69, 133, 14, 38], [21, 69, 133, 25, 14, 38], [37, 69, 133, 25, 14, 38]] := by decide +kernel
    intro a ha
    change a ∈ basisAt generators 6 255 at ha
    rw [basis] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2209_07847.main) := by
  classical
  intro h
  have hG : ∀ a ∈ generators, 0 < a ∧ a < 2^8 := by
    intro a ha
    simp only [generators, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hmin : generators.Pairwise (fun a b => a &&& b ≠ a ∧ a &&& b ≠ b) := by decide
  have h1 : squarePower generators 1 = generators := by decide
  have h2 : squarePower generators 2 = [63] := by decide
  have bound := h (ULift (ZMod 2)) 8 generators hG hmin 1 (by decide) (by rw [show 1+1=2 by decide, h2]; decide)
  change normalized (ULift (ZMod 2)) 8 generators 2 ≤ normalized (ULift (ZMod 2)) 8 generators 1 at bound
  simp only [normalized, h2, h1, show minDegree 8 [63] = 6 by decide,
    show minDegree 8 generators = 3 by decide] at bound
  have lo : 5 ≤ projDim (ULift (ZMod 2)) generators := by
    unfold projDim
    apply Finset.le_sup (f := id)
    exact Finset.mem_filter.mpr ⟨by decide, torFive⟩
  have hi : projDim (ULift (ZMod 2)) [63] ≤ 1 := by
    unfold projDim
    apply Finset.sup_le
    intro i hi
    have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    change i ≤ 1
    simp at this
    omega
  omega
