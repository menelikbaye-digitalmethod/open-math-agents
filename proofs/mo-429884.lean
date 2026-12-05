import OMAStatements.S_mo_429884

namespace OMA.S_mo_429884

private def realPoint (p : ℚ × ℚ) : ℝ × ℝ := (p.1, p.2)

private theorem realPoint_injective : Function.Injective realPoint := by
  intro a b h
  exact Prod.ext (Rat.cast_inj.mp (congrArg Prod.fst h))
    (Rat.cast_inj.mp (congrArg Prod.snd h))

private theorem slope_realPoint (a b : ℚ × ℚ) :
    slope (realPoint a) (realPoint b) = ((slope a b : ℚ) : ℝ) := by
  simp [slope, realPoint]

private theorem slopes_realPoint (X : List (ℚ × ℚ)) :
    slopes (X.map realPoint) = (slopes X).map ((↑) : ℚ → ℝ) := by
  simp only [slopes, ← List.map_tail, List.zipWith_map, List.map_zipWith, slope_realPoint]

private theorem sublistsLen_map {α β : Type*} (f : α → β) (k : ℕ) (X : List α) :
    (X.map f).sublistsLen k = (X.sublistsLen k).map (List.map f) := by
  induction X generalizing k with
  | nil => cases k <;> simp
  | cons p X ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.map_cons, List.sublistsLen_succ_cons, ih, List.map_append, List.map_map]
      rfl

private theorem admissible_realPoint (X : List (ℚ × ℚ)) (h : Admissible X) :
    Admissible (X.map realPoint) := by
  refine ⟨List.pairwise_map.mpr (h.1.imp fun hlt => Rat.cast_lt.mpr hlt), ?_⟩
  rw [sublistsLen_map]
  intro T hT
  obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hT
  simpa only [slopes_realPoint, List.isChain_map, ne_eq, Rat.cast_inj] using h.2 S hS

private theorem structures_realPoint (k : ℕ) (X : List (ℚ × ℚ)) :
    structures k (X.map realPoint) = (structures k X).map (List.map realPoint) := by
  simp only [structures, sublistsLen_map, List.filter_map]
  congr 1
  apply List.filter_congr
  intro T _
  simp only [Function.comp_apply, slopes_realPoint, List.isChain_map, Rat.cast_lt, gt_iff_lt]

private theorem incidence_realPoint (k : ℕ) (X : List (ℚ × ℚ)) (p : ℚ × ℚ) :
    incidence k (X.map realPoint) (realPoint p) = incidence k X p := by
  simp only [incidence, structures_realPoint, List.filter_map, List.length_map]
  congr 1
  apply List.filter_congr
  intro T _
  exact decide_eq_decide.mpr (List.mem_map_of_injective realPoint_injective)

private def leftBlock : List (ℚ × ℚ) := [(0, 4), (1, 4), (2, 0), (3, 2)]

private def rightBlock : List (ℚ × ℚ) := [(4, -2), (5, 3), (6, 2), (7, 3)]

private def points : List (ℚ × ℚ) := leftBlock ++ rightBlock

private def p : ℚ × ℚ := (2, 0)

private theorem points_admissible : Admissible (points.map realPoint) := by
  apply admissible_realPoint
  unfold Admissible
  decide +kernel

private theorem points_no_five : structures 5 (points.map realPoint) = [] := by
  have h : structures 5 points = [] := by decide +kernel
  simp only [structures_realPoint, h, List.map_nil]

private theorem points_incidence : incidence 4 points p = 10 := by decide +kernel

private theorem incidence_counterexample : ¬ IncidenceConjecture := by
  intro conjecture
  have result := conjecture 5 (points.map realPoint) (by decide) points_admissible
    (by rw [List.length_map]; decide)
  rcases result with hasFive | counts
  · exact hasFive points_no_five
  · have count := counts (realPoint p) (List.mem_map_of_mem (by decide : p ∈ points))
    rw [incidence_realPoint] at count
    change incidence 4 points p = 7 at count
    rw [points_incidence] at count
    exact (by decide : ¬ (10 : ℕ) = 7) count

end OMA.S_mo_429884

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_429884.main) := by
  intro h
  exact OMA.S_mo_429884.incidence_counterexample h.1
