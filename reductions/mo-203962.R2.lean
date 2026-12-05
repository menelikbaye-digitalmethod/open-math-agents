import OMAStatements.S_mo_203962

-- Credit: @ordinarybob

namespace OMA.R_mo_203962_R2

open OMA.S_mo_203962

def H1 : Prop := ∀ diagram : YoungDiagram, (1, 1) ∈ diagram →
  (¬ ∃ coloring : diagram.cells → ℕ, Proper coloring ∧
    ∀ cell, coloring cell < diagram.rowLen cell.val.1) →
  (¬ ∃ coloring : diagram.cells → ℕ, Proper coloring ∧
    ∀ cell, coloring cell < diagram.colLen cell.val.2) →
  ∃ coloring : diagram.cells → ℕ, Proper coloring ∧
    ∀ other : diagram.cells → ℕ, Proper other → ∀ rank ≤ 4,
      prefixCount other rank ≤ prefixCount coloring rank

def H2 : Prop := ∀ diagram : YoungDiagram, (1, 1) ∈ diagram →
  (¬ ∃ coloring : diagram.cells → ℕ, Proper coloring ∧
    ∀ cell, coloring cell < diagram.rowLen cell.val.1) →
  (¬ ∃ coloring : diagram.cells → ℕ, Proper coloring ∧
    ∀ cell, coloring cell < diagram.colLen cell.val.2) →
  ∀ rank : ℕ, 4 ≤ rank → rank < max (diagram.rowLen 0) (diagram.colLen 0) →
    (∃ coloring : diagram.cells → ℕ, Proper coloring ∧
      ∀ other : diagram.cells → ℕ, Proper other → ∀ cutoff ≤ rank,
        prefixCount other cutoff ≤ prefixCount coloring cutoff) →
    ∃ coloring : diagram.cells → ℕ, Proper coloring ∧
      ∀ other : diagram.cells → ℕ, Proper other → ∀ cutoff ≤ rank + 1,
        prefixCount other cutoff ≤ prefixCount coloring cutoff

lemma prefix_step {diagram : YoungDiagram} (coloring : diagram.cells → ℕ) (rank : ℕ) :
    prefixCount coloring (rank + 1) = prefixCount coloring rank + frequency coloring rank := by
  unfold prefixCount frequency
  have hsplit : {cell : diagram.cells | coloring cell < rank + 1} =
      {cell | coloring cell < rank} ∪ {cell | coloring cell = rank} := by
    ext cell
    change coloring cell < rank + 1 ↔ coloring cell < rank ∨ coloring cell = rank
    omega
  rw [hsplit, Set.ncard_union_eq]
  exact Set.disjoint_left.mpr fun cell hless hequal =>
    (ne_of_lt (show coloring cell < rank from hless)) hequal

lemma frequencies_sorted {diagram : YoungDiagram} (coloring : diagram.cells → ℕ)
    (proper : Proper coloring)
    (optimal : ∀ other : diagram.cells → ℕ, Proper other → ∀ rank,
      prefixCount other rank ≤ prefixCount coloring rank) : Antitone (frequency coloring) := by
  classical
  apply antitone_nat_of_succ_le
  intro rank
  let alternate := fun cell : diagram.cells => Equiv.swap rank (rank + 1) (coloring cell)
  have alternateProper : Proper alternate := fun left right unequal shared =>
    (Equiv.swap rank (rank + 1)).injective.ne (proper left right unequal shared)
  have before : prefixCount alternate rank = prefixCount coloring rank := by
    unfold prefixCount
    congr 1
    ext cell
    change Equiv.swap rank (rank + 1) (coloring cell) < rank ↔ coloring cell < rank
    by_cases same : coloring cell = rank
    · rw [same, Equiv.swap_apply_left]; omega
    by_cases next : coloring cell = rank + 1
    · rw [next, Equiv.swap_apply_right]; omega
    rw [Equiv.swap_apply_of_ne_of_ne same next]
  have changed : frequency alternate rank = frequency coloring (rank + 1) := by
    unfold frequency
    congr 1
    ext cell
    change Equiv.swap rank (rank + 1) (coloring cell) = rank ↔ coloring cell = rank + 1
    constructor
    · intro equal
      exact (Equiv.swap rank (rank + 1)).injective
        (equal.trans (Equiv.swap_apply_right rank (rank + 1)).symm)
    · intro equal
      rw [equal, Equiv.swap_apply_right]
  have compared := optimal alternate alternateProper (rank + 1)
  rw [prefix_step, prefix_step, before, changed] at compared
  omega

lemma line_saturation {diagram : YoungDiagram} {Line : Type*} (coloring : diagram.cells → ℕ)
    (axis : diagram.cells → Line) (length : Line → ℕ)
    (pixel : (line : Line) → Fin (length line) → diagram.cells)
    (pixelAxis : ∀ line position, axis (pixel line position) = line)
    (pixelInj : ∀ line, Function.Injective (pixel line))
    (shared : ∀ left right, axis left = axis right →
      left.val.1 = right.val.1 ∨ left.val.2 = right.val.2)
    (proper : Proper coloring) (bounded : ∀ cell, coloring cell < length (axis cell))
    (other : diagram.cells → ℕ) (otherProper : Proper other) (rank : ℕ) :
    prefixCount other rank ≤ prefixCount coloring rank := by
  classical
  have fill : ∀ (line : Line) (label : Fin (length line)),
      ∃ cell, axis cell = line ∧ coloring cell = label.val := by
    intro line label
    let assign (position : Fin (length line)) : Fin (length line) :=
      ⟨coloring (pixel line position), by simpa [pixelAxis] using bounded (pixel line position)⟩
    have inj : Function.Injective assign := by
      intro left right equal
      by_contra different
      exact proper _ _ ((pixelInj line).ne different)
        (shared _ _ ((pixelAxis line left).trans (pixelAxis line right).symm))
        (congrArg Fin.val equal)
    obtain ⟨position, hits⟩ := Finite.surjective_of_injective inj label
    exact ⟨pixel line position, pixelAxis line position, congrArg Fin.val hits⟩
  choose locate sameLine sameLabel using fill
  let place (cell : diagram.cells) : diagram.cells :=
    if eligible : other cell < rank ∧ rank ≤ length (axis cell) then
      locate (axis cell) ⟨other cell, eligible.1.trans_le eligible.2⟩ else cell
  have preserves (cell : diagram.cells) : axis (place cell) = axis cell := by
    dsimp only [place]
    split
    · apply sameLine
    · rfl
  have hits (cell : diagram.cells) (hl : other cell < rank) (hw : rank ≤ length (axis cell)) :
      coloring (place cell) = other cell := by
    simp only [place, dif_pos (And.intro hl hw)]
    exact sameLabel _ _
  unfold prefixCount
  apply Set.ncard_le_ncard_of_injOn place
  · intro cell member
    change other cell < rank at member
    change coloring (place cell) < rank
    by_cases fits : rank ≤ length (axis cell)
    · rwa [hits cell member fits]
    · exact (bounded (place cell)).trans_le (by rw [preserves]; omega)
  · intro left hl right hr equal
    change other left < rank at hl
    change other right < rank at hr
    have same := (preserves left).symm.trans ((congrArg axis equal).trans (preserves right))
    by_cases fits : rank ≤ length (axis left)
    · have fitsRight : rank ≤ length (axis right) := same ▸ fits
      have equalLabels := (hits left hl fits).symm.trans
        ((congrArg coloring equal).trans (hits right hr fitsRight))
      by_contra different
      exact otherProper left right different (shared left right same) equalLabels
    · have failsRight : ¬ rank ≤ length (axis right) := same ▸ fits
      have noLeft : ¬ (other left < rank ∧ rank ≤ length (axis left)) := fun h => fits h.2
      have noRight : ¬ (other right < rank ∧ rank ≤ length (axis right)) := fun h => failsRight h.2
      simpa only [place, dif_neg noLeft, dif_neg noRight] using equal

lemma row_saturation {diagram : YoungDiagram} (coloring : diagram.cells → ℕ)
    (proper : Proper coloring) (bounded : ∀ cell, coloring cell < diagram.rowLen cell.val.1) :
    ∀ other : diagram.cells → ℕ, Proper other → ∀ rank, prefixCount other rank ≤ prefixCount coloring rank := by
  apply line_saturation coloring (fun cell => cell.val.1) diagram.rowLen
    (fun row column => ⟨(row, column.val), YoungDiagram.mem_iff_lt_rowLen.mpr column.isLt⟩)
  · intros; rfl
  · intro row left right equal
    exact Fin.ext (congrArg (fun cell : diagram.cells => cell.val.2) equal)
  · exact fun _ _ equal => Or.inl equal
  · exact proper
  · exact bounded

lemma col_saturation {diagram : YoungDiagram} (coloring : diagram.cells → ℕ)
    (proper : Proper coloring) (bounded : ∀ cell, coloring cell < diagram.colLen cell.val.2) :
    ∀ other : diagram.cells → ℕ, Proper other → ∀ rank, prefixCount other rank ≤ prefixCount coloring rank := by
  apply line_saturation coloring (fun cell => cell.val.2) diagram.colLen
    (fun column row => ⟨(row.val, column), YoungDiagram.mem_iff_lt_colLen.mpr row.isLt⟩)
  · intros; rfl
  · intro column left right equal
    exact Fin.ext (congrArg (fun cell : diagram.cells => cell.val.1) equal)
  · exact fun _ _ equal => Or.inr equal
  · exact proper
  · exact bounded

lemma reversed_axes {diagram : YoungDiagram} (axis position : diagram.cells → ℕ) (length : ℕ → ℕ)
    (inside : ∀ cell, position cell < length (axis cell))
    (separated : ∀ left right, 0 < length left → length left = length right → left = right)
    (adjacent : ∀ left right, left.val.1 = right.val.1 ∨ left.val.2 = right.val.2 →
      axis left = axis right ∨ position left = position right)
    (unique : ∀ left right, axis left = axis right → position left = position right → left = right) :
    ∃ coloring : diagram.cells → ℕ, Proper coloring ∧ ∀ cell, coloring cell < length (axis cell) := by
  refine ⟨fun cell => length (axis cell) - 1 - position cell, ?_, ?_⟩
  · intro left right different shared equal
    change length (axis left) - 1 - position left = length (axis right) - 1 - position right at equal
    have hleft := inside left
    have hright := inside right
    rcases adjacent left right shared with same | same
    · have widths := congrArg length same
      exact different (unique left right same (by omega))
    · exact different (unique left right (separated _ _ (by omega) (by omega)) same)
  · intro cell
    have := inside cell
    dsimp
    omega

lemma strict_rows (diagram : YoungDiagram)
    (distinct : ∀ left right, 0 < diagram.rowLen left → diagram.rowLen left = diagram.rowLen right → left = right) :
    ∃ coloring : diagram.cells → ℕ, Proper coloring ∧ ∀ cell, coloring cell < diagram.rowLen cell.val.1 :=
  reversed_axes (fun cell => cell.val.1) (fun cell => cell.val.2) diagram.rowLen
    (fun cell => YoungDiagram.mem_iff_lt_rowLen.mp cell.property) distinct (fun _ _ same => same)
    (fun _ _ sameRow sameCol => Subtype.ext (Prod.ext sameRow sameCol))

lemma strict_columns (diagram : YoungDiagram)
    (distinct : ∀ left right, 0 < diagram.colLen left → diagram.colLen left = diagram.colLen right → left = right) :
    ∃ coloring : diagram.cells → ℕ, Proper coloring ∧ ∀ cell, coloring cell < diagram.colLen cell.val.2 :=
  reversed_axes (fun cell => cell.val.2) (fun cell => cell.val.1) diagram.colLen
    (fun cell => YoungDiagram.mem_iff_lt_colLen.mp cell.property) distinct (fun _ _ same => same.symm)
    (fun _ _ sameCol sameRow => Subtype.ext (Prod.ext sameRow sameCol))

lemma broad_axes {diagram : YoungDiagram} (axis position : diagram.cells → ℕ) (length : ℕ → ℕ)
    (height : ℕ) (axisBound : ∀ cell, axis cell < height)
    (inside : ∀ cell, position cell < length (axis cell)) (long : ∀ cell, height ≤ length (axis cell))
    (shrinks : Antitone length)
    (adjacent : ∀ left right, left.val.1 = right.val.1 ∨ left.val.2 = right.val.2 →
      axis left = axis right ∨ position left = position right)
    (unique : ∀ left right, axis left = axis right → position left = position right → left = right) :
    ∃ coloring : diagram.cells → ℕ, Proper coloring ∧ ∀ cell, coloring cell < length (axis cell) := by
  let pivot (cell : diagram.cells) := height - 1 - axis cell
  let coloring (cell : diagram.cells) := if position cell ≤ pivot cell then pivot cell - position cell
    else pivot cell + length (axis cell) - position cell
  refine ⟨coloring, ?_, ?_⟩
  · intro left right different shared equal
    have al := axisBound left
    have ar := axisBound right
    have il := inside left
    have ir := inside right
    have ll := long left
    have lr := long right
    dsimp only [coloring, pivot] at equal
    rcases adjacent left right shared with same | same
    · have widths := congrArg length same
      apply different
      apply unique left right same
      split_ifs at equal <;> omega
    · by_cases sameLine : axis left = axis right
      · exact different (unique left right sameLine same)
      rcases lt_or_gt_of_ne sameLine with order | order
      · have widths := shrinks order.le
        split_ifs at equal <;> omega
      · have widths := shrinks order.le
        split_ifs at equal <;> omega
  · intro cell
    have := axisBound cell
    have := inside cell
    have := long cell
    dsimp only [coloring, pivot]
    split_ifs <;> omega

lemma broad_rows (diagram : YoungDiagram)
    (long : ∀ cell : diagram.cells, diagram.colLen 0 ≤ diagram.rowLen cell.val.1) :
    ∃ coloring : diagram.cells → ℕ, Proper coloring ∧ ∀ cell, coloring cell < diagram.rowLen cell.val.1 :=
  broad_axes (fun cell => cell.val.1) (fun cell => cell.val.2) diagram.rowLen (diagram.colLen 0)
    (fun cell => (YoungDiagram.mem_iff_lt_colLen.mp cell.property).trans_le (diagram.colLen_anti 0 _ (Nat.zero_le _)))
    (fun cell => YoungDiagram.mem_iff_lt_rowLen.mp cell.property) long (fun _ _ => diagram.rowLen_anti _ _)
    (fun _ _ same => same) (fun _ _ sameRow sameCol => Subtype.ext (Prod.ext sameRow sameCol))

lemma broad_columns (diagram : YoungDiagram)
    (long : ∀ cell : diagram.cells, diagram.rowLen 0 ≤ diagram.colLen cell.val.2) :
    ∃ coloring : diagram.cells → ℕ, Proper coloring ∧ ∀ cell, coloring cell < diagram.colLen cell.val.2 :=
  broad_axes (fun cell => cell.val.2) (fun cell => cell.val.1) diagram.colLen (diagram.rowLen 0)
    (fun cell => (YoungDiagram.mem_iff_lt_rowLen.mp cell.property).trans_le (diagram.rowLen_anti 0 _ (Nat.zero_le _)))
    (fun cell => YoungDiagram.mem_iff_lt_colLen.mp cell.property) long (fun _ _ => diagram.colLen_anti _ _)
    (fun _ _ same => same.symm) (fun _ _ sameCol sameRow => Subtype.ext (Prod.ext sameRow sameCol))

lemma hook_orientation {diagram : YoungDiagram} (row col : diagram.cells → ℕ)
    (height width : ℕ) (orientation : height ≤ width)
    (bounds : ∀ cell, row cell < height ∧ col cell < width)
    (hook : ∀ cell, row cell = 0 ∨ col cell = 0)
    (adjacent : ∀ left right, (left.val.1 = right.val.1 ∨ left.val.2 = right.val.2) ↔
      (row left = row right ∨ col left = col right))
    (unique : ∀ left right, row left = row right → col left = col right → left = right)
    (top : Fin width → diagram.cells) (arm : Fin height → diagram.cells)
    (topAt : ∀ index, row (top index) = 0 ∧ col (top index) = index.val)
    (armAt : ∀ index, row (arm index) = index.val ∧ col (arm index) = 0) :
    ∃ coloring : diagram.cells → ℕ, Proper coloring ∧ ∀ other : diagram.cells → ℕ,
      Proper other → ∀ rank, prefixCount other rank ≤ prefixCount coloring rank := by
  let side (cell : diagram.cells) : Bool := if row cell = 0 then false else true
  let size (branch : Bool) := if branch then height - 1 else width
  let coloring (cell : diagram.cells) := if row cell = 0 then
    if col cell = 0 then width - 1 else col cell - 1 else row cell - 1
  have proper : Proper coloring := by
    intro left right different shared equal
    obtain ⟨lr, lc⟩ := bounds left
    obtain ⟨rr, rc⟩ := bounds right
    have hl := hook left
    have hr := hook right
    dsimp only [coloring] at equal
    apply different
    rcases (adjacent left right).mp shared with same | same <;>
      split_ifs at equal <;> (apply unique left right <;> omega)
  refine ⟨coloring, proper, ?_⟩
  let pixel : (branch : Bool) → Fin (size branch) → diagram.cells
    | false, index => top index
    | true, index => arm ⟨index.val + 1, by have h : index.val < height - 1 := index.isLt; omega⟩
  apply line_saturation coloring side size pixel
  · intro branch index
    cases branch with
    | false => simp [pixel, side, (topAt index).1]
    | true => simp [pixel, side, armAt]
  · intro branch left right equal
    cases branch with
    | false =>
      have h := congrArg col equal
      change col (top left) = col (top right) at h
      rw [(topAt left).2, (topAt right).2] at h
      exact Fin.ext h
    | true =>
      have h := congrArg row equal
      simp only [pixel, armAt] at h
      exact Fin.ext (by omega)
  · intro left right equal
    apply (adjacent left right).mpr
    have hl := hook left
    have hr := hook right
    dsimp only [side] at equal
    split_ifs at equal <;> first | contradiction | omega
  · exact proper
  · intro cell
    obtain ⟨hr, hc⟩ := bounds cell
    by_cases onTop : row cell = 0
    · simp only [side, coloring, onTop, if_pos, size, Bool.false_eq_true, if_false]
      split_ifs <;> omega
    · simpa [side, coloring, onTop, size] using (show row cell - 1 < height - 1 by omega)

lemma hook_dominant (diagram : YoungDiagram) (corner : (1, 1) ∉ diagram) :
    ∃ coloring : diagram.cells → ℕ, Proper coloring ∧ ∀ other : diagram.cells → ℕ,
      Proper other → ∀ rank, prefixCount other rank ≤ prefixCount coloring rank := by
  have inside (cell : diagram.cells) : cell.val.1 < diagram.colLen 0 ∧ cell.val.2 < diagram.rowLen 0 :=
    ⟨(YoungDiagram.mem_iff_lt_colLen.mp cell.property).trans_le (diagram.colLen_anti 0 _ (Nat.zero_le _)),
      (YoungDiagram.mem_iff_lt_rowLen.mp cell.property).trans_le (diagram.rowLen_anti 0 _ (Nat.zero_le _))⟩
  have hook (cell : diagram.cells) : cell.val.1 = 0 ∨ cell.val.2 = 0 := by
    by_contra! neither
    exact corner (diagram.up_left_mem (show 1 ≤ cell.val.1 by omega)
      (show 1 ≤ cell.val.2 by omega) cell.property)
  let top (index : Fin (diagram.rowLen 0)) : diagram.cells :=
    ⟨(0, index.val), YoungDiagram.mem_iff_lt_rowLen.mpr index.isLt⟩
  let arm (index : Fin (diagram.colLen 0)) : diagram.cells :=
    ⟨(index.val, 0), YoungDiagram.mem_iff_lt_colLen.mpr index.isLt⟩
  rcases le_total (diagram.colLen 0) (diagram.rowLen 0) with wide | tall
  · exact hook_orientation (fun cell => cell.val.1) (fun cell => cell.val.2) _ _ wide inside hook
      (fun _ _ => Iff.rfl) (fun _ _ hr hc => Subtype.ext (Prod.ext hr hc)) top arm
      (fun _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩)
  · exact hook_orientation (fun cell => cell.val.2) (fun cell => cell.val.1) _ _ tall
      (fun cell => (inside cell).symm) (fun cell => (hook cell).symm) (fun _ _ => or_comm)
      (fun _ _ hc hr => Subtype.ext (Prod.ext hr hc)) arm top
      (fun _ => ⟨rfl, rfl⟩) (fun _ => ⟨rfl, rfl⟩)

lemma degree_coloring (diagram : YoungDiagram) :
    ∃ coloring : diagram.cells → ℕ, Proper coloring ∧
      ∀ cell, coloring cell < max (diagram.rowLen 0) (diagram.colLen 0) := by
  let degree := max (diagram.rowLen 0) (diagram.colLen 0)
  have rows (cell : diagram.cells) : cell.val.1 < degree :=
    (YoungDiagram.mem_iff_lt_colLen.mp cell.property).trans_le
      ((diagram.colLen_anti 0 cell.val.2 (Nat.zero_le _)).trans (le_max_right _ _))
  have cols (cell : diagram.cells) : cell.val.2 < degree :=
    (YoungDiagram.mem_iff_lt_rowLen.mp cell.property).trans_le
      ((diagram.rowLen_anti 0 cell.val.1 (Nat.zero_le _)).trans (le_max_left _ _))
  refine ⟨fun cell => (cell.val.1 + cell.val.2) % degree, ?_,
    fun cell => Nat.mod_lt _ ((Nat.zero_le _).trans_lt (cols cell))⟩
  intro left right different shared equal
  have residue : Nat.ModEq degree (left.val.1 + left.val.2) (right.val.1 + right.val.2) := equal
  apply different
  apply Subtype.ext
  rcases shared with same | same
  · rw [same] at residue
    exact Prod.ext same ((Nat.ModEq.add_left_cancel' _ residue).eq_of_lt_of_lt (cols left) (cols right))
  · rw [same] at residue
    exact Prod.ext ((Nat.ModEq.add_right_cancel' _ residue).eq_of_lt_of_lt (rows left) (rows right)) same

theorem main : H1 → H2 → type_of% @OMA.S_mo_203962.main := by
  intro first extend diagram
  suffices result : ∃ coloring : diagram.cells → ℕ, Proper coloring ∧
      ∀ other : diagram.cells → ℕ, Proper other → ∀ rank, prefixCount other rank ≤ prefixCount coloring rank by
    obtain ⟨coloring, proper, optimal⟩ := result
    exact ⟨coloring, proper, frequencies_sorted coloring proper optimal, fun other h _ => optimal other h⟩
  by_cases corner : (1, 1) ∈ diagram
  swap
  · exact hook_dominant diagram corner
  by_cases rows : ∃ coloring : diagram.cells → ℕ, Proper coloring ∧ ∀ cell, coloring cell < diagram.rowLen cell.val.1
  · obtain ⟨coloring, proper, bounded⟩ := rows
    exact ⟨coloring, proper, row_saturation coloring proper bounded⟩
  by_cases columns : ∃ coloring : diagram.cells → ℕ, Proper coloring ∧ ∀ cell, coloring cell < diagram.colLen cell.val.2
  · obtain ⟨coloring, proper, bounded⟩ := columns
    exact ⟨coloring, proper, col_saturation coloring proper bounded⟩
  let degree := max (diagram.rowLen 0) (diagram.colLen 0)
  let best (limit : ℕ) : Prop := ∃ coloring : diagram.cells → ℕ, Proper coloring ∧
    ∀ other : diagram.cells → ℕ, Proper other → ∀ rank ≤ limit, prefixCount other rank ≤ prefixCount coloring rank
  have early (limit : ℕ) (small : limit ≤ 4) : best limit := by
    obtain ⟨coloring, proper, optimal⟩ := first diagram corner rows columns
    exact ⟨coloring, proper, fun other h rank hr => optimal other h rank (hr.trans small)⟩
  have untilDegree (limit : ℕ) : limit ≤ degree → best limit := by
    induction limit with
    | zero => exact fun _ => early 0 (by omega)
    | succ prev induction =>
      intro bound
      by_cases small : prev + 1 ≤ 4
      · exact early (prev + 1) small
      · exact extend diagram corner rows columns prev (by omega) (show prev < degree by omega)
          (induction (by omega))
  obtain ⟨coloring, proper, optimal⟩ := untilDegree degree le_rfl
  obtain ⟨cyclic, cyclicProper, cyclicBound⟩ := degree_coloring diagram
  have full : prefixCount cyclic degree = (Set.univ : Set diagram.cells).ncard := by
    have equality : {cell : diagram.cells | cyclic cell < degree} = Set.univ :=
      Set.eq_univ_of_forall (fun cell => cyclicBound cell)
    exact congrArg Set.ncard equality
  refine ⟨coloring, proper, ?_⟩
  intro other h rank
  by_cases fits : rank ≤ degree
  · exact optimal other h rank fits
  calc
    prefixCount other rank ≤ (Set.univ : Set diagram.cells).ncard := Set.ncard_le_ncard (Set.subset_univ _)
    _ = prefixCount cyclic degree := full.symm
    _ ≤ prefixCount coloring degree := optimal cyclic cyclicProper degree le_rfl
    _ ≤ prefixCount coloring rank := Set.ncard_le_ncard (fun cell member =>
      (show coloring cell < degree from member).trans_le (by omega))

end OMA.R_mo_203962_R2
