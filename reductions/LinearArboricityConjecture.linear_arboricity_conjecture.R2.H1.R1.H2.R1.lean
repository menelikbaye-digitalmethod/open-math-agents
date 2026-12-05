import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H1_R1

namespace OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H1_R1_H2_R1

open LinearArboricityConjecture SimpleGraph

private theorem walk_preserves {Vertex : Type} {graph : SimpleGraph Vertex} (side : Vertex → Prop)
    (stable : ∀ left right, graph.Adj left right → side left → side right) {start finish : Vertex}
    (walk : graph.Walk start finish) : side start → side finish := by
  induction walk with
  | nil => exact id
  | cons adjacent rest induction => exact fun included => induction (stable _ _ adjacent included)

private theorem increasing_bridge {Vertex : Type} (graph : SimpleGraph Vertex) (rank : Vertex → ℕ)
    (injective : Function.Injective rank)
    (step : ∀ left right, graph.Adj left right → rank left + 1 = rank right ∨ rank right + 1 = rank left)
    {low high : Vertex} (next : rank low + 1 = rank high) : graph.IsBridge s(low, high) := by
  rw [SimpleGraph.isBridge_iff]
  rintro ⟨walk⟩
  have stable (left right : Vertex) (adjacent : (graph.deleteEdges {s(low, high)}).Adj left right)
      (inside : rank left ≤ rank low) : rank right ≤ rank low := by
    obtain ⟨original, retained⟩ := SimpleGraph.deleteEdges_adj.mp adjacent
    have close := step left right original
    by_contra outside
    have sameLeft : left = low := injective (by omega)
    have sameRight : right = high := injective (by omega)
    exact retained (by simp [sameLeft, sameRight])
  have impossible := walk_preserves (fun vertex => rank vertex ≤ rank low) stable walk le_rfl
  omega

private theorem linear_of_consecutive {Vertex : Type} (graph : SimpleGraph Vertex) (rank : Vertex → ℕ)
    (injective : Function.Injective rank)
    (step : ∀ left right, graph.Adj left right → rank left + 1 = rank right ∨ rank right + 1 = rank left) :
    IsLinearForest graph := by
  constructor
  · apply SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr
    intro left right adjacent
    rcases step left right adjacent with forward | backward
    · exact increasing_bridge graph rank injective step forward
    · rw [Sym2.eq_swap]
      exact increasing_bridge graph rank injective step backward
  · intro vertex
    refine (Set.ncard_le_ncard_of_injOn (t := {rank vertex - 1, rank vertex + 1}) rank ?_ injective.injOn).trans ?_
    · intro other adjacent
      have order := step vertex other adjacent
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
    · simpa using Set.ncard_insert_le (rank vertex - 1) ({rank vertex + 1} : Set ℕ)

private theorem shifted_sum (colors pivot left right : ℕ) (pivotBound : pivot < colors)
    (leftBound : left < 2 * colors) (rightBound : right < 2 * colors)
    (label : (if left + right < 2 * colors then left + right else left + right - 2 * colors) / 2 = pivot) :
    let shift := fun entry : ℕ => if pivot ≤ entry then entry - pivot else 2 * colors + entry - pivot
    shift left + shift right = 0 ∨ shift left + shift right = 1 ∨
      shift left + shift right = 2 * colors ∨ shift left + shift right = 2 * colors + 1 := by
  dsimp only
  split_ifs at * <;> omega

private theorem zigzag_injective (colors left right : ℕ) (leftBound : left < 2 * colors)
    (rightBound : right < 2 * colors) :
    let position := fun entry : ℕ => if entry = 0 then 0 else if entry ≤ colors then 2 * entry - 1 else 2 * (2 * colors - entry)
    position left = position right → left = right := by
  dsimp only
  split_ifs <;> omega

private theorem zigzag_step (colors left right : ℕ) (leftBound : left < 2 * colors)
    (rightBound : right < 2 * colors) (different : left ≠ right)
    (sum : left + right = 0 ∨ left + right = 1 ∨ left + right = 2 * colors ∨ left + right = 2 * colors + 1) :
    let position := fun entry : ℕ => if entry = 0 then 0 else if entry ≤ colors then 2 * entry - 1 else 2 * (2 * colors - entry)
    position left + 1 = position right ∨ position right + 1 = position left := by
  dsimp only
  split_ifs <;> omega

theorem small_order {Vertex : Type} [Fintype Vertex] (graph : SimpleGraph Vertex) (colors : ℕ)
    (capacity : Fintype.card Vertex ≤ 2 * colors) : HasLinearForestDecomposition graph colors := by
  classical
  let place := fun vertex : Vertex => (Fintype.equivFin Vertex vertex).val
  have placeBound (vertex) : place vertex < 2 * colors := (Fintype.equivFin Vertex vertex).isLt.trans_le capacity
  have placeInj : Function.Injective place := fun _ _ equal => (Fintype.equivFin Vertex).injective (Fin.ext equal)
  let paint := fun left right : Vertex =>
    (if place left + place right < 2 * colors then place left + place right else place left + place right - 2 * colors) / 2
  have paintBound (left right : Vertex) : paint left right < colors := by
    have := placeBound left
    have := placeBound right
    dsimp only [paint]
    split_ifs <;> omega
  let family := fun shade : Fin colors => (⟨fun left right => graph.Adj left right ∧ paint left right = shade.val,
    ⟨fun {left right} pair => ⟨pair.1.symm, by simpa only [paint, Nat.add_comm (place right) (place left)] using pair.2⟩⟩,
    ⟨fun _ pair => graph.irrefl pair.1⟩⟩ : SimpleGraph Vertex)
  refine ⟨family, ?_, ?_⟩
  · intro shade
    refine ⟨?_, fun _ _ member => member.1⟩
    let shift := fun entry : ℕ => if shade.val ≤ entry then entry - shade.val else 2 * colors + entry - shade.val
    let position := fun entry : ℕ => if entry = 0 then 0 else if entry ≤ colors then 2 * entry - 1 else 2 * (2 * colors - entry)
    have shiftBound (vertex : Vertex) : shift (place vertex) < 2 * colors := by
      have := placeBound vertex
      have := shade.isLt
      dsimp only [shift]
      split_ifs <;> omega
    have shiftInj : Function.Injective (fun vertex => shift (place vertex)) := by
      intro left right equal
      apply placeInj
      have := placeBound left
      have := placeBound right
      dsimp only [shift] at equal
      split_ifs at equal <;> omega
    apply linear_of_consecutive (family shade) (fun vertex => position (shift (place vertex)))
    · intro left right equal
      exact shiftInj (zigzag_injective colors _ _ (shiftBound left) (shiftBound right) equal)
    · intro left right member
      exact zigzag_step colors _ _ (shiftBound left) (shiftBound right) (fun equal => member.1.ne (shiftInj equal))
        (shifted_sum colors shade.val _ _ shade.isLt (placeBound left) (placeBound right) member.2)
  · intro left right
    constructor
    · intro adjacent
      exact ⟨⟨paint left right, paintBound left right⟩, ⟨adjacent, rfl⟩, fun other pair => Fin.ext pair.2.symm⟩
    · rintro ⟨shade, pair, _⟩
      exact pair.1

private theorem neighbor_count_on {Vertex : Type} (graph : SimpleGraph Vertex) (region : Set Vertex)
    (piece : SimpleGraph region) (closed : ∀ {left right}, graph.Adj left right → left ∈ region → right ∈ region)
    (agrees : ∀ left right : region, piece.Adj left right ↔ graph.Adj left.val right.val) (vertex : region) :
    (piece.neighborSet vertex).ncard = (graph.neighborSet vertex.val).ncard := by
  apply Set.ncard_congr'
  exact ⟨fun other => ⟨other.val.val, (agrees vertex other.val).mp other.property⟩,
    fun other => ⟨⟨other.val, closed other.property vertex.property⟩, (agrees vertex _).mpr other.property⟩,
    fun _ => rfl, fun _ => rfl⟩

private theorem walk_inside {Vertex : Type} {region : Set Vertex} {graph : SimpleGraph Vertex}
    {piece : SimpleGraph region} (closed : ∀ {left right}, graph.Adj left right → left ∈ region → right ∈ region)
    (liftEdge : ∀ {left right}, graph.Adj left right → ∀ (hl : left ∈ region) (hr : right ∈ region),
      piece.Adj ⟨left, hl⟩ ⟨right, hr⟩) {start finish : Vertex} (walk : graph.Walk start finish) :
    ∀ (hs : start ∈ region) (hf : finish ∈ region), piece.Reachable ⟨start, hs⟩ ⟨finish, hf⟩ := by
  induction walk with
  | nil => exact fun _ _ => SimpleGraph.Reachable.rfl
  | cons edge rest induction =>
    intro hs hf
    exact (liftEdge edge hs (closed edge hs)).reachable.trans (induction (closed edge hs) hf)

theorem assemble_components {Vertex : Type} (graph : SimpleGraph Vertex) (colors : ℕ)
    (solved : ∀ component : graph.ConnectedComponent, HasLinearForestDecomposition component.toSimpleGraph colors) :
    HasLinearForestDecomposition graph colors := by
  classical
  choose pieces bounds partition using solved
  let family := fun shade : Fin colors => (⟨fun left right => ∃ (component : graph.ConnectedComponent)
    (hl : left ∈ component.supp) (hr : right ∈ component.supp), (pieces component shade).Adj ⟨left, hl⟩ ⟨right, hr⟩,
    ⟨by rintro left right ⟨component, hl, hr, edge⟩; exact ⟨component, hr, hl, edge.symm⟩⟩,
    ⟨by rintro vertex ⟨component, hv, _, edge⟩; exact (pieces component shade).irrefl edge⟩⟩ : SimpleGraph Vertex)
  have within (shade : Fin colors) : family shade ≤ graph := by
    rintro left right ⟨component, hl, hr, edge⟩
    exact (bounds component shade).2 edge
  have restrict (shade : Fin colors) (component : graph.ConnectedComponent) {left right : Vertex}
      (hl : left ∈ component.supp) (hr : right ∈ component.supp) :
      (family shade).Adj left right ↔ (pieces component shade).Adj ⟨left, hl⟩ ⟨right, hr⟩ := by
    constructor
    · rintro ⟨other, hol, hor, edge⟩
      have equal : other = component := ((other.mem_supp_iff left).mp hol).symm.trans ((component.mem_supp_iff left).mp hl)
      cases equal
      exact edge
    · exact fun edge => ⟨component, hl, hr, edge⟩
  refine ⟨family, ?_, ?_⟩
  · intro shade
    refine ⟨⟨?_, ?_⟩, within shade⟩
    · apply SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mpr
      intro left right adjacent
      let component := graph.connectedComponentMk left
      have hl : left ∈ component.supp := rfl
      have hr := (component.mem_supp_congr_adj (within shade adjacent)).mp hl
      let localLeft : component := ⟨left, hl⟩
      let localRight : component := ⟨right, hr⟩
      have localEdge : (pieces component shade).Adj localLeft localRight := (restrict shade component hl hr).mp adjacent
      have bridge := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp (bounds component shade).1.1 localEdge
      apply SimpleGraph.isBridge_iff.mpr
      rintro ⟨walk⟩
      apply SimpleGraph.isBridge_iff.mp bridge
      refine walk_inside (region := component.supp) ?_ ?_ walk hl hr
      · intro source dest edge member
        exact (component.mem_supp_congr_adj (within shade (SimpleGraph.deleteEdges_adj.mp edge).1)).mp member
      · intro source dest edge hs hd
        obtain ⟨oldEdge, kept⟩ := SimpleGraph.deleteEdges_adj.mp edge
        refine SimpleGraph.deleteEdges_adj.mpr ⟨(restrict shade component hs hd).mp oldEdge, ?_⟩
        intro removed
        apply kept
        exact Set.mem_singleton_iff.mpr (congrArg (Sym2.map (fun vertex : component => vertex.val))
          (Set.mem_singleton_iff.mp removed))
    · intro vertex
      let component := graph.connectedComponentMk vertex
      let localVertex : component := ⟨vertex, rfl⟩
      have equal := neighbor_count_on (family shade) component.supp (pieces component shade)
        (fun edge contained => (component.mem_supp_congr_adj (within shade edge)).mp contained)
        (fun left right => (restrict shade component left.property right.property).symm) localVertex
      exact equal.ge.trans ((bounds component shade).1.2 localVertex)
  · intro left right
    constructor
    · intro edge
      let component := graph.connectedComponentMk left
      have hl : left ∈ component.supp := rfl
      have hr := (component.mem_supp_congr_adj edge).mp hl
      have localEdge : component.toSimpleGraph.Adj ⟨left, hl⟩ ⟨right, hr⟩ := edge
      obtain ⟨shade, included, unique⟩ := (partition component _ _).mp localEdge
      exact ⟨shade, (restrict shade component hl hr).mpr included,
        fun other otherEdge => unique other ((restrict other component hl hr).mp otherEdge)⟩
    · rintro ⟨shade, edge, _⟩
      exact within shade edge

def H1 : Prop := ∀ (Vertex : Type) [Fintype Vertex] (graph : SimpleGraph Vertex) [DecidableRel graph.Adj]
    (half : ℕ), 2 ≤ half → 2 * (half + 1) < Fintype.card Vertex → graph.Connected → graph.IsBipartite →
    (∀ vertex, graph.degree vertex = 2 * half) → HasLinearForestDecomposition graph (half + 1)

def H2 : Prop := ∀ (Vertex : Type) [Fintype Vertex] (graph : SimpleGraph Vertex) [DecidableRel graph.Adj]
    (half : ℕ), 2 ≤ half → 2 * (half + 1) < Fintype.card Vertex → graph.Connected → ¬ graph.IsBipartite →
    (∀ vertex, graph.degree vertex = 2 * half) → HasLinearForestDecomposition graph (half + 1)

theorem main : H1 → H2 → OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H1_R1.H2 := by
  classical
  intro bipartiteCase otherCase Vertex _ graph _ half notOne regular
  by_cases zero : half = 0
  · subst half
    have empty : graph = ⊥ := SimpleGraph.eq_bot_iff_forall_not_adj.mpr (by
      intro left right edge
      have positive := (graph.degree_pos_iff_exists_adj left).mpr ⟨right, edge⟩
      have := regular left
      omega)
    subst graph
    refine ⟨fun _ => ⊥, fun _ => ⟨isLinearForest_bot, le_rfl⟩, ?_⟩
    intro left right
    exact iff_of_false (fun edge => edge) (by rintro ⟨_, edge, _⟩; exact edge)
  apply assemble_components graph (half + 1)
  intro component
  letI : Fintype component := Fintype.ofFinite component
  by_cases small : Fintype.card component ≤ 2 * (half + 1)
  · exact small_order component.toSimpleGraph (half + 1) small
  have localRegular (vertex : component) : component.toSimpleGraph.degree vertex = 2 * half := by
    have equal := neighbor_count_on graph component.supp component.toSimpleGraph
      (fun edge contained => (component.mem_supp_congr_adj edge).mp contained) (fun _ _ => Iff.rfl) vertex
    rw [OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2.ncard_eq_degree,
      OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2.ncard_eq_degree] at equal
    exact equal.trans (regular vertex.val)
  by_cases bipartite : component.toSimpleGraph.IsBipartite
  · exact bipartiteCase component component.toSimpleGraph half (by omega) (by omega)
      component.connected_toSimpleGraph bipartite localRegular
  · exact otherCase component component.toSimpleGraph half (by omega) (by omega)
      component.connected_toSimpleGraph bipartite localRegular

end OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R2_H1_R1_H2_R1
