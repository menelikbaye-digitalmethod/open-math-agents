import OMAReductions.R_mse_4941096_R1

namespace OMA.R_mse_4941096_R1_H2_R1

open OMA.S_mse_4941096 Finset

theorem overlap_budget {out : ℤ → Finset ℤ} (graph : exampleGraph out) {center left right : ℤ}
    (leftEdge : left ∈ out center) (rightEdge : right ∈ out center) :
    (out left).card + (out right).card + 2 ≤ 2 * (out center).card +
      ((insert left (out left)) ∩ (insert right (out right))).card := by
  have included (neighbor : ℤ) (edge : neighbor ∈ out center) :
      insert neighbor (out neighbor) ⊆ out center ∪ second out center := by
    intro point member
    rcases mem_insert.mp member with rfl | next
    · exact mem_union_left _ edge
    · by_cases immediate : point ∈ out center
      · exact mem_union_left _ immediate
      · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨neighbor, edge, next⟩, immediate⟩)
  have united := card_le_card (union_subset (included left leftEdge) (included right rightEdge))
  have cap := united.trans (card_union_le (out center) (second out center))
  have count := card_union_add_card_inter (insert left (out left)) (insert right (out right))
  rw [card_insert_of_notMem (graph.1 left), card_insert_of_notMem (graph.1 right)] at count
  rw [← graph.2.2.2.2 center] at cap
  omega

theorem terminal_triangle_drop {out : ℤ → Finset ℤ} (graph : exampleGraph out)
    {center left right : ℤ} (toLeft : left ∈ out center) (toRight : right ∈ out center)
    (crossing : right ∈ out left) (terminal : Disjoint (out left) (out right)) :
    (out left).card + (out right).card + 1 ≤ 2 * (out center).card := by
  have only : ((insert left (out left)) ∩ (insert right (out right))) ⊆ {right} := by
    intro point member
    obtain ⟨fromLeft, fromRight⟩ := mem_inter.mp member
    rcases mem_insert.mp fromRight with rfl | rightNext
    · simp
    · rcases mem_insert.mp fromLeft with equal | leftNext
      · exact (graph.2.1 left right crossing (equal ▸ rightNext)).elim
      · exact (disjoint_left.mp terminal leftNext rightNext).elim
  have one : ((insert left (out left)) ∩ (insert right (out right))).card ≤ 1 := by
    simpa using card_le_card only
  have count := overlap_budget graph toLeft toRight
  omega

private theorem path_closed {out : ℤ → Finset ℤ} {property : ℤ → Prop} {start finish : ℤ}
    (closed : ∀ here next, property here → next ∈ out here → property next) (initial : property start)
    (path : Relation.ReflTransGen (fun here next => next ∈ out here) start finish) : property finish := by
  induction path with
  | refl => exact initial
  | tail _ edge inductionHyp => exact closed _ _ inductionHyp edge

theorem no_uniform_window {out : ℤ → Finset ℤ} (graph : exampleGraph out) (width : ℕ)
    (bounded : ∀ here next, next ∈ out here → here - (width : ℤ) ≤ next ∧ next ≤ here + (width : ℤ))
    (center : ℤ) (steps : Finset ℤ) :
    ¬ ∀ here, center - (width : ℤ) ≤ here → here ≤ center + (width : ℤ) →
      out here = steps.image (fun step => here + step) := by
  intro uniform
  have negative : ∃ step ∈ steps, step < 0 := by
    by_contra absent
    have nonnegative (step : ℤ) (member : step ∈ steps) : 0 ≤ step :=
      le_of_not_gt (fun neg => absent ⟨step, member, neg⟩)
    have closed (here next : ℤ) (above : center ≤ here) (arc : next ∈ out here) : center ≤ next := by
      by_cases near : here ≤ center + (width : ℤ)
      · rw [uniform here (by omega) near] at arc
        obtain ⟨step, member, position⟩ := mem_image.mp arc
        have := nonnegative step member
        omega
      · have := (bounded here next arc).1
        omega
    have impossible := path_closed (out := out) (property := fun point => center ≤ point) closed (le_refl center)
      (graph.2.2.1 center (center - 1))
    omega
  have positive : ∃ step ∈ steps, 0 < step := by
    by_contra absent
    have nonpositive (step : ℤ) (member : step ∈ steps) : step ≤ 0 :=
      le_of_not_gt (fun pos => absent ⟨step, member, pos⟩)
    have closed (here next : ℤ) (below : here ≤ center) (arc : next ∈ out here) : next ≤ center := by
      by_cases near : center - (width : ℤ) ≤ here
      · rw [uniform here near (by omega)] at arc
        obtain ⟨step, member, position⟩ := mem_image.mp arc
        have := nonpositive step member
        omega
      · have := (bounded here next arc).2
        omega
    have impossible := path_closed (out := out) (property := fun point => point ≤ center) closed (le_refl center)
      (graph.2.2.1 center (center + 1))
    omega
  obtain ⟨back, backIn, backNeg⟩ := negative
  obtain ⟨forward, forwardIn, forwardPos⟩ := positive
  let nonempty : steps.Nonempty := ⟨back, backIn⟩
  let least := steps.min' nonempty
  let greatest := steps.max' nonempty
  have leastNeg : least < 0 := (min'_le _ _ backIn).trans_lt backNeg
  have greatestPos : 0 < greatest := forwardPos.trans_le (le_max' _ _ forwardIn)
  let left := center + least
  let right := center + greatest
  have hereUniform := uniform center (by omega) (by omega)
  have leftEdge : left ∈ out center := hereUniform ▸ mem_image.mpr ⟨least, min'_mem _ _, rfl⟩
  have rightEdge : right ∈ out center := hereUniform ▸ mem_image.mpr ⟨greatest, max'_mem _ _, rfl⟩
  have leftRange := bounded _ _ leftEdge
  have rightRange := bounded _ _ rightEdge
  have leftUniform := uniform left leftRange.1 leftRange.2
  have rightUniform := uniform right rightRange.1 rightRange.2
  have only : ((insert left (out left)) ∩ (insert right (out right))) ⊆ {left + greatest} := by
    intro point member
    obtain ⟨fromLeft, fromRight⟩ := mem_inter.mp member
    have upper : point ≤ left + greatest := by
      rcases mem_insert.mp fromLeft with rfl | arc
      · omega
      · rw [leftUniform] at arc
        obtain ⟨step, inside, rfl⟩ := mem_image.mp arc
        have order : step ≤ greatest := le_max' _ _ inside
        omega
    have lower : right + least ≤ point := by
      rcases mem_insert.mp fromRight with rfl | arc
      · omega
      · rw [rightUniform] at arc
        obtain ⟨step, inside, rfl⟩ := mem_image.mp arc
        have order : least ≤ step := min'_le _ _ inside
        omega
    apply mem_singleton.mpr
    dsimp only [left, right] at upper lower ⊢
    omega
  have one : ((insert left (out left)) ∩ (insert right (out right))).card ≤ 1 := by
    simpa using card_le_card only
  have translated (origin : ℤ) : (steps.image (fun step => origin + step)).card = steps.card :=
    card_image_of_injective _ (fun first second equal => by omega)
  have count := overlap_budget graph leftEdge rightEdge
  have hereSize := (congrArg Finset.card hereUniform).trans (translated _)
  have leftSize := (congrArg Finset.card leftUniform).trans (translated _)
  have rightSize := (congrArg Finset.card rightUniform).trans (translated _)
  omega

theorem window_defect {out : ℤ → Finset ℤ} (graph : exampleGraph out) (width : ℕ)
    (bounded : ∀ here next, next ∈ out here → here - (width : ℤ) ≤ next ∧ next ≤ here + (width : ℤ))
    (center : ℤ) : ∃ shift step : ℤ, -(width : ℤ) ≤ shift ∧ shift ≤ width ∧
      -(width : ℤ) ≤ step ∧ step ≤ width ∧
      ¬ (center + step ∈ out center ↔ center + shift + step ∈ out (center + shift)) := by
  by_contra none
  let steps := (out center).image (fun point => point - center)
  apply no_uniform_window graph width bounded center steps
  intro here lower upper
  ext point
  have agrees : center + (point - here) ∈ out center ↔ point ∈ out here := by
    by_cases fits : -(width : ℤ) ≤ point - here ∧ point - here ≤ width
    · have same : center + (point - here) ∈ out center ↔
          center + (here - center) + (point - here) ∈ out (center + (here - center)) := by
        by_contra mismatch
        exact none ⟨here - center, point - here, by omega, by omega, fits.1, fits.2, mismatch⟩
      have base : center + (here - center) = here := by omega
      have place : here + (point - here) = point := by omega
      rwa [base, place] at same
    · constructor
      · intro arc
        have limits := bounded _ _ arc
        exact (fits ⟨by omega, by omega⟩).elim
      · intro arc
        have limits := bounded _ _ arc
        exact (fits ⟨by omega, by omega⟩).elim
  constructor
  · intro arc
    exact mem_image.mpr ⟨point - here, mem_image.mpr ⟨_, agrees.mpr arc, by omega⟩, by omega⟩
  · intro member
    obtain ⟨step, stepIn, position⟩ := mem_image.mp member
    obtain ⟨original, arc, offset⟩ := mem_image.mp stepIn
    apply agrees.mp
    have same : center + (point - here) = original := by omega
    rwa [same]

private theorem finite_barrier {shape : Type*} (shapes : Finset shape) (height : ℕ → ℤ)
    (safe : shape → ℕ → Prop)
    (each : ∀ item ∈ shapes, ∃ cutoff : ℤ, ∀ index, cutoff < height index → safe item index) :
    ∃ cutoff : ℤ, ∀ item ∈ shapes, ∀ index, cutoff < height index → safe item index := by
  classical
  induction shapes using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert item rest _ inductionHyp =>
    obtain ⟨first, firstSafe⟩ := each item (mem_insert_self _ _)
    obtain ⟨others, othersSafe⟩ := inductionHyp (fun other member => each other (mem_insert_of_mem member))
    refine ⟨max first others, ?_⟩
    intro other member index high
    rcases mem_insert.mp member with equal | inside
    · exact equal ▸ firstSafe index ((le_max_left _ _).trans_lt high)
    · exact othersSafe other inside index ((le_max_right _ _).trans_lt high)

def H1 : Prop := ∀ (out : ℤ → Finset ℤ), exampleGraph out → ∀ ray : ℕ → ℤ,
  Function.Injective ray → (∀ index, ray (index + 1) ∈ out (ray index)) → (∀ index, 0 < ray index) →
  ∀ jump branch : ℤ, ∃ cutoff : ℤ, ∀ index, cutoff < ray index → ray (index + 1) = ray index + jump →
    ray index + branch ∈ out (ray index) → ray index + branch ∈ out (ray (index + 1)) →
    Disjoint (out (ray (index + 1))) (out (ray index + branch)) →
    (out (ray (index + 1))).card + (out (ray index + branch)).card + 1 ≤ 2 * (out (ray index)).card → False

def H2 : Prop := ∀ (out : ℤ → Finset ℤ), exampleGraph out → ∀ ray : ℕ → ℤ,
  Function.Injective ray → (∀ index, ray (index + 1) ∈ out (ray index)) → (∀ index, 0 < ray index) →
  ∀ jump branch tip shift step : ℤ, ∃ cutoff : ℤ, ∀ index, cutoff < ray index →
    ray (index + 1) = ray index + jump → ray index + branch ∈ out (ray index) →
    ray index + branch ∈ out (ray (index + 1)) → ray (index + 1) + tip ∈ out (ray (index + 1)) →
    ray (index + 1) + tip ∈ out (ray index + branch) →
    ¬ (ray index + step ∈ out (ray index) ↔ ray index + shift + step ∈ out (ray index + shift)) → False

theorem main : H1 → H2 → OMA.R_mse_4941096_R1.H2 := by
  intro terminal diamond out graph _ ray injective edges positive
  obtain ⟨width, bounded⟩ := graph.2.2.2.1
  let offsets : Finset ℤ := Icc (-(width : ℤ)) width
  have inRange {here next : ℤ} (arc : next ∈ out here) : next - here ∈ offsets := by
    have limits := bounded here next arc
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  let pairs := offsets.product offsets
  let five := pairs.product (offsets.product pairs)
  obtain ⟨first, firstSafe⟩ := finite_barrier pairs ray _ (fun shape _ =>
    terminal out graph ray injective edges positive shape.1 shape.2)
  obtain ⟨secondCut, secondSafe⟩ := finite_barrier five ray _ (fun shape _ =>
    diamond out graph ray injective edges positive shape.1.1 shape.1.2 shape.2.1 shape.2.2.1 shape.2.2.2)
  refine ⟨max first secondCut, ?_⟩
  intro index high
  apply disjoint_left.mpr
  intro common fromParent fromChild
  let parent := ray index
  let child := ray (index + 1)
  have edge : child ∈ out parent := edges index
  have pairIn : (child - parent, common - parent) ∈ pairs := mem_product.mpr ⟨inRange edge, inRange fromParent⟩
  have childPlace : ray (index + 1) = ray index + (child - parent) := by dsimp [parent, child]; omega
  have commonPlace : ray index + (common - parent) = common := by dsimp [parent]; omega
  by_cases ends : Disjoint (out child) (out common)
  · have rule := firstSafe _ pairIn index ((le_max_left _ _).trans_lt high)
    simp only [commonPlace] at rule
    exact rule childPlace fromParent fromChild ends (terminal_triangle_drop graph edge fromParent fromChild ends)
  · obtain ⟨tip, leftTip, rightTip⟩ := Finset.not_disjoint_iff.mp ends
    obtain ⟨shift, step, shiftLow, shiftHigh, stepLow, stepHigh, mismatch⟩ := window_defect graph width bounded parent
    have shiftIn : shift ∈ offsets := mem_Icc.mpr ⟨shiftLow, shiftHigh⟩
    have stepIn : step ∈ offsets := mem_Icc.mpr ⟨stepLow, stepHigh⟩
    have shapeIn : ((child - parent, common - parent), tip - child, shift, step) ∈ five :=
      mem_product.mpr ⟨pairIn, mem_product.mpr ⟨inRange leftTip, mem_product.mpr ⟨shiftIn, stepIn⟩⟩⟩
    have rule := secondSafe _ shapeIn index ((le_max_right _ _).trans_lt high)
    have tipPlace : ray (index + 1) + (tip - child) = tip := by dsimp [child]; omega
    simp only [commonPlace, tipPlace] at rule
    exact rule childPlace fromParent fromChild leftTip rightTip mismatch

end OMA.R_mse_4941096_R1_H2_R1
