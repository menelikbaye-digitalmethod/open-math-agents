import OMAStatements.S_mo_496458

/-!
Let A = (-2, 0), B = (-1, 1), C = (2, 0), D = (1, 1), and M = (0, 3).
Use the segments AC, AD, BC and the polygonal arcs A–M–B and C–M–D.
The two polygonal arcs meet at M, with their branches on opposite sides
of the vertical line through M.
-/

namespace OMA.Mo496458

open private Plane Realization DrawnTree DrawnTree.mk DrawnTree.draw leavesIn
  from OMAStatements.S_mo_496458

private theorem edge_isTree : (⊤ : SimpleGraph (Fin 2)).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨SimpleGraph.connected_top, ?_⟩
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  norm_num [Nat.card_eq_fintype_card]

private abbrev Edge := Realization (⊤ : SimpleGraph (Fin 2))

private theorem sum_coords (x : Edge) : x.val 0 + x.val 1 = 1 := by
  simpa only [Fin.sum_univ_two] using x.property.2.1

private noncomputable def edgePoint (t : Set.Icc (0 : ℝ) 2) : Edge :=
  ⟨![1 - t.val / 2, t.val / 2], by
    rcases t.property with ⟨ht₀, ht₂⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_two]
    · intro i j _ _ hij
      simpa using hij⟩

private theorem edgePoint_continuous : Continuous edgePoint := by
  refine Continuous.subtype_mk ?_ _
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

private theorem edgePoint_surjective : Function.Surjective edgePoint := by
  intro x
  have hs := sum_coords x
  have h₀ := x.property.1 0
  have h₁ := x.property.1 1
  refine ⟨⟨2 * x.val 1, by constructor <;> linarith⟩, Subtype.ext ?_⟩
  funext i
  fin_cases i
  · simp [edgePoint]
    linarith
  · simp [edgePoint]

private theorem edge_compact : CompactSpace Edge :=
  edgePoint_surjective.compactSpace edgePoint_continuous

private noncomputable def time (x : Edge) : ℝ := 2 * x.val 1

private theorem time_nonneg (x : Edge) : 0 ≤ time x := by
  unfold time
  linarith [x.property.1 1]

private theorem time_le_two (x : Edge) : time x ≤ 2 := by
  unfold time
  linarith [sum_coords x, x.property.1 0]

private theorem time_injective : Function.Injective time := by
  intro x y h
  unfold time at h
  apply Subtype.ext
  funext i
  fin_cases i <;> simp <;> linarith [sum_coords x, sum_coords y]

private theorem time_edgePoint (t : Set.Icc (0 : ℝ) 2) :
    time (edgePoint t) = t.val := by
  simp [time, edgePoint]
  ring

/-- The endpoints and midpoints of the three segments and the two bent arcs. -/
private noncomputable def corners : Fin 5 → Fin 3 → ℝ × ℝ :=
  ![![(-2, 0), (0, 0), (2, 0)],
    ![(-2, 0), (-1 / 2, 1 / 2), (1, 1)],
    ![(-1, 1), (1 / 2, 1 / 2), (2, 0)],
    ![(-2, 0), (0, 3), (-1, 1)],
    ![(2, 0), (0, 3), (1, 1)]]

private noncomputable def bend (a b c t : ℝ) : ℝ :=
  a + min t 1 * (b - a) + max (t - 1) 0 * (c - b)

private theorem bend_left (a b c : ℝ) {t : ℝ} (ht : t ≤ 1) :
    bend a b c t = a + t * (b - a) := by
  simp [bend, min_eq_left ht, max_eq_right (sub_nonpos.mpr ht)]

private theorem bend_right (a b c : ℝ) {t : ℝ} (ht : 1 ≤ t) :
    bend a b c t = b + (t - 1) * (c - b) := by
  simp [bend, min_eq_right ht, max_eq_left (sub_nonneg.mpr ht)]

private noncomputable def arc (i : Fin 5) (t : ℝ) : ℝ × ℝ :=
  (bend (corners i 0).1 (corners i 1).1 (corners i ⟨2, by decide⟩).1 t,
   bend (corners i 0).2 (corners i 1).2 (corners i ⟨2, by decide⟩).2 t)

private theorem arc_continuous (i : Fin 5) : Continuous (arc i) := by
  unfold arc bend
  fun_prop

private theorem arc_injective (i : Fin 5) : Function.Injective (arc i) := by
  intro t u e
  have ex := congrArg Prod.fst e
  have ey := congrArg Prod.snd e
  rcases le_total t 1 with ht | ht <;> rcases le_total u 1 with hu | hu <;>
    fin_cases i <;>
    norm_num [arc, corners, bend_left, bend_right, ht, hu] at ex ey <;>
    linarith

/-- The entry at row `i`, column `j` gives the parameter on arc `i` of its meeting with arc `j`. -/
private noncomputable def meetingTime : Fin 5 → Fin 5 → ℝ :=
  ![![0, 0, 2, 0, 2],
    ![0, 0, 4 / 3, 0, 2],
    ![2, 2 / 3, 0, 0, 2],
    ![0, 0, 2, 0, 1],
    ![0, 2, 0, 1, 0]]

private theorem meetingTime_mem (i j : Fin 5) : meetingTime i j ∈ Set.Icc (0 : ℝ) 2 := by
  fin_cases i <;> fin_cases j <;> norm_num [meetingTime, Set.mem_Icc]

private theorem meetingTime_eq (i j : Fin 5) :
    arc i (meetingTime i j) = arc j (meetingTime j i) := by
  fin_cases i <;> fin_cases j <;> norm_num [arc, corners, bend, meetingTime, min_def, max_def]

private theorem eq_meetingTime {i j : Fin 5} (hij : i < j) {t u : ℝ}
    (ht₀ : 0 ≤ t) (ht₂ : t ≤ 2) (_hu₀ : 0 ≤ u) (hu₂ : u ≤ 2)
    (e : arc i t = arc j u) : t = meetingTime i j := by
  have ex := congrArg Prod.fst e
  have ey := congrArg Prod.snd e
  fin_cases i <;> fin_cases j <;> try (simp [Fin.lt_def] at hij)
  all_goals
    rcases le_total t 1 with ht | ht <;> rcases le_total u 1 with hu | hu <;>
      norm_num [arc, corners, bend_left, bend_right, ht, hu, meetingTime] at ex ey ⊢ <;>
      linarith

private noncomputable def point (p : ℝ × ℝ) : Plane :=
  WithLp.toLp 2 ![p.1, p.2]

private theorem point_continuous : Continuous point := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi ?_)
  intro k
  fin_cases k
  · exact continuous_fst
  · exact continuous_snd

private theorem point_injective : Function.Injective point := by
  intro p q e
  exact Prod.ext (congrArg (fun z : Plane => z 0) e) (congrArg (fun z : Plane => z 1) e)

private theorem time_continuous : Continuous time := by
  exact continuous_const.mul ((continuous_apply (1 : Fin 2)).comp continuous_subtype_val)

private noncomputable def drawing (i : Fin 5) : DrawnTree :=
  DrawnTree.mk 2 ⊤ edge_isTree le_rfl (fun x => point (arc i (time x))) (by
    let _ : CompactSpace Edge := edge_compact
    have hc := (point_continuous.comp (arc_continuous i)).comp time_continuous
    have hi := point_injective.comp ((arc_injective i).comp time_injective)
    exact (hc.isClosedEmbedding hi).isEmbedding)

private noncomputable def leafPoint (i : Fin 4) : Plane :=
  point ((![(-2, 0), (-1, 1), (2, 0), (1, 1)] : Fin 4 → ℝ × ℝ) i)

private noncomputable def leafPoints : Finset Plane :=
  Finset.univ.image leafPoint

private theorem leafPoints_card : leafPoints.card ≤ 4 := by
  simpa [leafPoints] using (Finset.card_image_le (s := Finset.univ) (f := leafPoint))

private theorem leafPoint_mem (k : Fin 4) : leafPoint k ∈ leafPoints :=
  Finset.mem_image_of_mem leafPoint (Finset.mem_univ k)

private theorem drawing_leaves (i : Fin 5) : leavesIn (drawing i) leafPoints := by
  intro k _ x hk
  change point (arc i (time x)) ∈ leafPoints
  fin_cases k
  · change x.val (0 : Fin 2) = 1 at hk
    have ht : time x = 0 := by
      unfold time
      linarith [sum_coords x]
    rw [ht]
    fin_cases i <;> norm_num [arc, corners, bend, min_def, max_def]
    all_goals first | exact leafPoint_mem 0 | exact leafPoint_mem 1 | exact leafPoint_mem 2
  · change x.val (1 : Fin 2) = 1 at hk
    have ht : time x = 2 := by simp [time, hk]
    rw [ht]
    fin_cases i <;> norm_num [arc, corners, bend, min_def, max_def]
    all_goals first | exact leafPoint_mem 1 | exact leafPoint_mem 2 | exact leafPoint_mem 3

private theorem drawing_inter_of_lt {i j : Fin 5} (hij : i < j) :
    ∃ p : Plane,
      Set.range (DrawnTree.draw (drawing i)) ∩ Set.range (DrawnTree.draw (drawing j)) = {p} := by
  refine ⟨point (arc i (meetingTime i j)), Set.Subset.antisymm ?_ ?_⟩
  · rintro p ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    have e : arc i (time x) = arc j (time y) := point_injective (hx.trans hy.symm)
    have ht := eq_meetingTime hij (time_nonneg x) (time_le_two x)
      (time_nonneg y) (time_le_two y) e
    exact Set.mem_singleton_iff.mpr (hx.symm.trans (congrArg (point ∘ arc i) ht))
  · intro p hp
    obtain rfl := Set.mem_singleton_iff.mp hp
    constructor
    · refine ⟨edgePoint ⟨_, meetingTime_mem i j⟩, ?_⟩
      change point (arc i (time (edgePoint _))) = _
      rw [time_edgePoint]
    · refine ⟨edgePoint ⟨_, meetingTime_mem j i⟩, ?_⟩
      change point (arc j (time (edgePoint _))) = _
      rw [time_edgePoint]
      exact congrArg point (meetingTime_eq i j).symm

private theorem drawing_inter (i j : Fin 5) (hne : i ≠ j) :
    ∃ p : Plane,
      Set.range (DrawnTree.draw (drawing i)) ∩ Set.range (DrawnTree.draw (drawing j)) = {p} := by
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact drawing_inter_of_lt hij
  · rw [Set.inter_comm]
    exact drawing_inter_of_lt hji

end OMA.Mo496458

open OMA.Mo496458 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496458.main) := by
  intro h
  have hc := h leafPoints 5 drawing drawing_leaves drawing_inter
  exact (by decide : ¬ 5 ≤ 4) (hc.trans leafPoints_card)
