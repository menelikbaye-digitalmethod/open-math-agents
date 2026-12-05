import OMAStatements.S_oeis_a389392
import Mathlib.Tactic
import Mathlib.Data.Finset.Card
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors

open OMA.S_oeis_a389392

namespace A389392

private def scale (p : Point) : Point := (3 * p.1, 3 * p.2)

/-- Move a scaled face centroid into a placement's local coordinates. -/
def localPoint (turn : Fin 6) (shift p : Point) : Point :=
  (rotate^[6 - turn.val]) (p.1 - 3 * shift.1, p.2 - 3 * shift.2)

private theorem leftOf_local (turn : Fin 6) (shift a b p : Point) :
    leftOf (scale (place turn shift a)) (scale (place turn shift b)) p ↔
      leftOf (scale a) (scale b) (localPoint turn shift p) := by
  fin_cases turn <;>
    norm_num [leftOf, scale, place, localPoint, rotate, Function.iterate_succ_apply'] <;>
    (constructor <;> intro h <;> nlinarith only [h])

private theorem cover_in_local {b s : ℕ} (hs : 0 < s) (hb : s < b) (p : Point) :
    covers (b, s) 0 (0, 0) p ↔
      0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 3 * (s : ℤ) ∧ p.1 + p.2 ≤ 3 * (b : ℤ) := by
  rw [covers, Fin.forall_fin_succ]
  simp [Fin.forall_fin_succ, corners, place, leftOf]
  have hs' : (0 : ℤ) < s := by exact_mod_cast hs
  have hb' : (s : ℤ) < b := by exact_mod_cast hb
  constructor <;> rintro ⟨h₁, h₂, h₃, h₄⟩ <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- Every placed trapezoid is specified by four linear bounds in its
local triangular-lattice coordinates. -/
theorem covers_iff_local_bounds {b s : ℕ} (hs : 0 < s) (hb : s < b)
    (turn : Fin 6) (shift p : Point) :
    covers (b, s) turn shift p ↔
      let q := localPoint turn shift p
      0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.2 ≤ 3 * (s : ℤ) ∧ q.1 + q.2 ≤ 3 * (b : ℤ) := by
  rw [← cover_in_local hs hb (localPoint turn shift p)]
  unfold covers
  apply forall_congr'
  intro i
  simpa only [scale, place, Fin.val_zero, Function.iterate_zero_apply, add_zero] using
    leftOf_local turn shift (corners (b, s) i) (corners (b, s) (i + 1)) p

/-- Intersection of coordinate and diagonal intervals has an integer
point exactly when the coordinate ranges and attainable sums overlap. -/
theorem integer_region_nonempty (lx ux ly uy lsum usum : ℤ) :
    (∃ x y : ℤ, lx ≤ x ∧ x ≤ ux ∧ ly ≤ y ∧ y ≤ uy ∧
      lsum ≤ x + y ∧ x + y ≤ usum) ↔
    lx ≤ ux ∧ ly ≤ uy ∧ max lsum (lx + ly) ≤ min usum (ux + uy) := by
  constructor
  · rintro ⟨x, y, hx₁, hx₂, hy₁, hy₂, hs₁, hs₂⟩
    omega
  · rintro ⟨hx, hy, hsum⟩
    let total := max lsum (lx + ly)
    let x := max lx (total - uy)
    refine ⟨x, total - x, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      dsimp [x, total] <;> omega

/-- For each face orientation, its integer indices range over a triangle. -/
theorem boardFace_iff_index {n : ℕ} {p : Point} :
    BoardFace n p ↔
      ∃ (d : Fin 2) (x y : ℤ), 0 ≤ x ∧ 0 ≤ y ∧
        x + y ≤ (n : ℤ) - d.val - 1 ∧
        p = (3 * x + d.val + 1, 3 * y + d.val + 1) := by
  constructor
  · rintro ⟨x, y, d, rfl, hx, hy, hsum⟩
    refine ⟨d, x, y, by positivity, by positivity, ?_, rfl⟩
    fin_cases d <;> norm_num at hsum ⊢ <;> omega
  · rintro ⟨d, x, y, hx, hy, hsum, rfl⟩
    refine ⟨x.toNat, y.toNat, d, ?_, ?_⟩
    · simp [Int.toNat_of_nonneg hx, Int.toNat_of_nonneg hy]
    · unfold inBoard
      fin_cases d <;> norm_num at hsum ⊢ <;> omega

/-- One integer half-plane in the three lattice directions. -/
inductive IndexBound where
  | lowerX (k : ℤ)
  | upperX (k : ℤ)
  | lowerY (k : ℤ)
  | upperY (k : ℤ)
  | lowerSum (k : ℤ)
  | upperSum (k : ℤ)

def IndexBound.holds (x y : ℤ) : IndexBound → Prop
  | .lowerX k => k ≤ x
  | .upperX k => x ≤ k
  | .lowerY k => k ≤ y
  | .upperY k => y ≤ k
  | .lowerSum k => k ≤ x + y
  | .upperSum k => x + y ≤ k

def IndexBound.complement : IndexBound → IndexBound
  | .lowerX k => .upperX (k - 1)
  | .upperX k => .lowerX (k + 1)
  | .lowerY k => .upperY (k - 1)
  | .upperY k => .lowerY (k + 1)
  | .lowerSum k => .upperSum (k - 1)
  | .upperSum k => .lowerSum (k + 1)

theorem IndexBound.complement_iff (bound : IndexBound) (x y : ℤ) :
    bound.complement.holds x y ↔ ¬ bound.holds x y := by
  cases bound <;> simp only [IndexBound.complement, IndexBound.holds] <;> omega

/-- Tile bounds on the unscaled indices of a face of orientation d. -/
def tileIndexBounds (shape : Shape) (turn : Fin 6) (shift : Point) (d : Fin 2) :
    List IndexBound :=
  let u := shift.1
  let v := shift.2
  let b : ℤ := shape.1
  let s : ℤ := shape.2
  let e : ℤ := d.val
  ![[.lowerX u, .lowerY v, .upperY (v + s - 1), .upperSum (u + v + b - e - 1)],
    [.lowerSum (u + v - e), .upperX (u - 1), .lowerX (u - s), .upperY (v + b - 1)],
    [.lowerY v, .upperSum (u + v - e - 1), .lowerSum (u + v - s - e), .lowerX (u - b)],
    [.upperX (u - 1), .upperY (v - 1), .lowerY (v - s), .lowerSum (u + v - b - e)],
    [.upperSum (u + v - e - 1), .lowerX u, .upperX (u + s - 1), .lowerY (v - b)],
    [.upperY (v - 1), .lowerSum (u + v - e), .upperSum (u + v + s - e - 1),
      .upperX (u + b - 1)]] turn

theorem covers_iff_index_bounds {b s : ℕ} (hs : 0 < s) (hb : s < b)
    (turn : Fin 6) (shift : Point) (d : Fin 2) (x y : ℤ) :
    covers (b, s) turn shift (3 * x + d.val + 1, 3 * y + d.val + 1) ↔
      ∀ bound ∈ tileIndexBounds (b, s) turn shift d, bound.holds x y := by
  rw [covers_iff_local_bounds hs hb]
  fin_cases turn <;> fin_cases d <;>
    norm_num [localPoint, tileIndexBounds, rotate, Function.iterate_succ_apply',
      List.forall_mem_cons, IndexBound.holds] <;> omega

/-- Bounded intervals for the two indices and their sum. -/
structure IndexRegion where
  lx : ℤ
  ux : ℤ
  ly : ℤ
  uy : ℤ
  lsum : ℤ
  usum : ℤ

def IndexRegion.contains (region : IndexRegion) (x y : ℤ) : Prop :=
  region.lx ≤ x ∧ x ≤ region.ux ∧ region.ly ≤ y ∧ y ≤ region.uy ∧
    region.lsum ≤ x + y ∧ x + y ≤ region.usum

/-- The projected vertex minima and maxima along the three lattice axes. -/
def tileVertexRegion (shape : Shape) (turn : Fin 6) (shift : Point) : IndexRegion :=
  let u := shift.1
  let v := shift.2
  let b : ℤ := shape.1
  let s : ℤ := shape.2
  ![⟨u, u + b, v, v + s, u + v, u + v + b⟩,
    ⟨u - s, u, v, v + b, u + v, u + v + b⟩,
    ⟨u - b, u, v, v + b, u + v - s, u + v⟩,
    ⟨u - b, u, v - s, v, u + v - b, u + v⟩,
    ⟨u, u + s, v - b, v, u + v - b, u + v⟩,
    ⟨u, u + b, v - b, v, u + v, u + v + s⟩] turn

theorem tile_vertices_inBoard_iff {n b s : ℕ} (hb : s ≤ b)
    (turn : Fin 6) (shift : Point) :
    (∀ i, inBoard n (place turn shift (corners (b, s) i))) ↔
      let r := tileVertexRegion (b, s) turn shift
      0 ≤ r.lx ∧ 0 ≤ r.ly ∧ r.usum ≤ n := by
  fin_cases turn <;>
    norm_num [tileVertexRegion, Fin.forall_fin_succ, inBoard, place, corners, rotate,
      Function.iterate_succ_apply'] <;> omega

def tileFaceRegion (shape : Shape) (turn : Fin 6) (shift : Point) (d : Fin 2) :
    IndexRegion :=
  let r := tileVertexRegion shape turn shift
  ⟨r.lx, r.ux - 1, r.ly, r.uy - 1, r.lsum - d.val, r.usum - d.val - 1⟩

theorem covers_iff_face_region {b s : ℕ} (hs : 0 < s) (hb : s < b)
    (turn : Fin 6) (shift : Point) (d : Fin 2) (x y : ℤ) :
    covers (b, s) turn shift (3 * x + d.val + 1, 3 * y + d.val + 1) ↔
      (tileFaceRegion (b, s) turn shift d).contains x y := by
  rw [covers_iff_index_bounds hs hb]
  fin_cases turn <;>
    norm_num [tileFaceRegion, tileVertexRegion, tileIndexBounds, IndexRegion.contains,
      List.forall_mem_cons, IndexBound.holds] <;> omega

def IndexRegion.tighten (region : IndexRegion) : IndexBound → IndexRegion
  | .lowerX k => { region with lx := max region.lx k }
  | .upperX k => { region with ux := min region.ux k }
  | .lowerY k => { region with ly := max region.ly k }
  | .upperY k => { region with uy := min region.uy k }
  | .lowerSum k => { region with lsum := max region.lsum k }
  | .upperSum k => { region with usum := min region.usum k }

theorem IndexRegion.tighten_iff (region : IndexRegion) (bound : IndexBound) (x y : ℤ) :
    (region.tighten bound).contains x y ↔ region.contains x y ∧ bound.holds x y := by
  cases bound <;>
    simp [IndexRegion.tighten, IndexRegion.contains, IndexBound.holds] <;>
    tauto

def IndexRegion.nonempty (r : IndexRegion) : Bool :=
  decide (r.lx ≤ r.ux ∧ r.ly ≤ r.uy ∧ max r.lsum (r.lx + r.ly) ≤ min r.usum (r.ux + r.uy))

/-- The finite intersection test returns true exactly when the constraints
have a common lattice point. -/
theorem index_constraints_feasible (r : IndexRegion) (bounds : List IndexBound) :
    (bounds.foldl IndexRegion.tighten r).nonempty = true ↔
      ∃ x y : ℤ, r.contains x y ∧ ∀ bound ∈ bounds, bound.holds x y := by
  induction bounds generalizing r with
  | nil =>
      simpa [IndexRegion.nonempty, IndexRegion.contains] using
        (integer_region_nonempty r.lx r.ux r.ly r.uy r.lsum r.usum).symm
  | cons bound bounds ih =>
      simp only [List.foldl_cons, ih, IndexRegion.tighten_iff, List.forall_mem_cons, and_assoc]

/-- An uncovered point violates at least one bound from each tile. -/
def uncoveredPatterns : List (List IndexBound) → List (List IndexBound)
  | [] => [[]]
  | tile :: tiles => tile.flatMap fun bound =>
      (uncoveredPatterns tiles).map fun rest => bound.complement :: rest

theorem exists_uncovered_pattern (tiles : List (List IndexBound)) (x y : ℤ) :
    (∃ pattern ∈ uncoveredPatterns tiles, ∀ bound ∈ pattern, bound.holds x y) ↔
      ∀ tile ∈ tiles, ¬ (∀ bound ∈ tile, bound.holds x y) := by
  classical
  induction tiles with
  | nil => simp [uncoveredPatterns]
  | cons tile tiles ih =>
      simp only [uncoveredPatterns, List.mem_flatMap, List.mem_map, List.forall_mem_cons]
      constructor
      · rintro ⟨_, ⟨bound, hbound, rest, hrest, rfl⟩, hpat⟩
        simp only [List.forall_mem_cons] at hpat
        obtain ⟨hfail, hholds⟩ := hpat
        exact ⟨fun hall => (bound.complement_iff x y).mp hfail (hall _ hbound),
          ih.mp ⟨rest, hrest, hholds⟩⟩
      · rintro ⟨hfail, htiles⟩
        push Not at hfail
        obtain ⟨bound, hbound, hnot⟩ := hfail
        obtain ⟨rest, hrest, hholds⟩ := ih.mpr htiles
        refine ⟨bound.complement :: rest, ⟨bound, hbound, rest, hrest, rfl⟩, ?_⟩
        simpa only [List.forall_mem_cons] using
          And.intro ((bound.complement_iff x y).mpr hnot) hholds

/-- Detect a face index left uncovered by any tile in the list. -/
def hasUncoveredIndex (board : IndexRegion) (tiles : List (List IndexBound)) : Bool :=
  (uncoveredPatterns tiles).any fun bounds => (bounds.foldl IndexRegion.tighten board).nonempty

theorem hasUncoveredIndex_iff (board : IndexRegion) (tiles : List (List IndexBound)) :
    hasUncoveredIndex board tiles = true ↔
      ∃ x y : ℤ, board.contains x y ∧
        ∀ tile ∈ tiles, ¬ (∀ bound ∈ tile, bound.holds x y) := by
  simp only [hasUncoveredIndex, List.any_eq_true, index_constraints_feasible,
    ← exists_uncovered_pattern]
  constructor
  · rintro ⟨pattern, hp, x, y, hxy, hpat⟩
    exact ⟨x, y, hxy, pattern, hp, hpat⟩
  · rintro ⟨x, y, hxy, pattern, hp, hpat⟩
    exact ⟨pattern, hp, x, y, hxy, hpat⟩

def boardIndexRegion (n : ℕ) (d : Fin 2) : IndexRegion :=
  ⟨0, n, 0, n, 0, (n : ℤ) - d.val - 1⟩

theorem boardIndexRegion_contains (n : ℕ) (d : Fin 2) (x y : ℤ) :
    (boardIndexRegion n d).contains x y ↔
      0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ (n : ℤ) - d.val - 1 := by
  unfold boardIndexRegion IndexRegion.contains
  dsimp
  omega

def hasOverlapIndex {count : ℕ} (board : IndexRegion)
    (bounds : Fin count → List IndexBound) : Bool :=
  (List.finRange count).any fun i =>
    (List.finRange count).any fun j =>
      decide (i ≠ j) && ((bounds i ++ bounds j).foldl IndexRegion.tighten board).nonempty

private theorem fold_bounds_contains (board : IndexRegion) (bounds : List IndexBound)
    (x y : ℤ) :
    (bounds.foldl IndexRegion.tighten board).contains x y ↔
      board.contains x y ∧ ∀ b ∈ bounds, b.holds x y := by
  induction bounds generalizing board with
  | nil => simp
  | cons b rest ih =>
      simp only [List.foldl_cons, ih, IndexRegion.tighten_iff, List.forall_mem_cons, and_assoc]

theorem hasOverlapIndex_iff {count : ℕ} (board : IndexRegion)
    (bounds : Fin count → List IndexBound) :
    hasOverlapIndex board bounds = true ↔
      ∃ i j : Fin count, i ≠ j ∧ ∃ x y : ℤ, board.contains x y ∧
        (∀ b ∈ bounds i, b.holds x y) ∧ (∀ b ∈ bounds j, b.holds x y) := by
  simp [hasOverlapIndex, List.any_eq_true, index_constraints_feasible, fold_bounds_contains, and_assoc]

def checkFaceCoverage {count : ℕ} (n : ℕ) (shape : Fin count → Shape)
    (turn : Fin count → Fin 6) (shift : Fin count → Point) : Bool :=
  (List.finRange 2).all fun d =>
    let board := boardIndexRegion n d
    let bounds := fun i => tileIndexBounds (shape i) (turn i) (shift i) d
    !hasUncoveredIndex board ((List.finRange count).map bounds) &&
      !hasOverlapIndex board bounds

/-- The finite test is equivalent to exact-once face coverage. -/
theorem checkFaceCoverage_iff {n count : ℕ} {shape : Fin count → Shape}
    {turn : Fin count → Fin 6} {shift : Fin count → Point}
    (hshape : ∀ i, 0 < (shape i).2 ∧ (shape i).2 < (shape i).1) :
    checkFaceCoverage n shape turn shift = true ↔
      ∀ p, BoardFace n p → ∃! i, covers (shape i) (turn i) (shift i) p := by
  classical
  let bounded (d : Fin 2) (x y : ℤ) (i : Fin count) :=
    ∀ b ∈ tileIndexBounds (shape i) (turn i) (shift i) d, b.holds x y
  have hcover (d : Fin 2) (x y : ℤ) (i : Fin count) :
      covers (shape i) (turn i) (shift i) (3 * x + d.val + 1, 3 * y + d.val + 1) ↔
        bounded d x y i :=
    covers_iff_index_bounds (hshape i).1 (hshape i).2 _ _ _ _ _
  have htest : checkFaceCoverage n shape turn shift = true ↔
      ∀ d : Fin 2,
        (¬ ∃ x y : ℤ, (boardIndexRegion n d).contains x y ∧ ∀ i, ¬ bounded d x y i) ∧
        (¬ ∃ i j : Fin count, i ≠ j ∧ ∃ x y : ℤ, (boardIndexRegion n d).contains x y ∧
          bounded d x y i ∧ bounded d x y j) := by
    simp [checkFaceCoverage, List.all_eq_true,
      ← Bool.not_eq_true, hasUncoveredIndex_iff, hasOverlapIndex_iff, bounded]
  rw [htest]
  constructor
  · intro h p hp
    obtain ⟨d, x, y, hx, hy, hsum, rfl⟩ := boardFace_iff_index.mp hp
    have hboard := (boardIndexRegion_contains n d x y).mpr ⟨hx, hy, hsum⟩
    obtain ⟨i, hi⟩ : ∃ i, bounded d x y i := by
      by_contra! he
      exact (h d).1 ⟨x, y, hboard, he⟩
    refine ⟨i, (hcover d x y i).mpr hi, ?_⟩
    intro j hj
    by_contra hne
    exact (h d).2 ⟨j, i, hne, x, y, hboard, (hcover d x y j).mp hj, hi⟩
  · intro h d
    have hb (x y : ℤ) (hxy : (boardIndexRegion n d).contains x y) :
        BoardFace n (3 * x + d.val + 1, 3 * y + d.val + 1) := by
      obtain ⟨hx, hy, hsum⟩ := (boardIndexRegion_contains n d x y).mp hxy
      exact boardFace_iff_index.mpr ⟨d, x, y, hx, hy, hsum, rfl⟩
    constructor
    · rintro ⟨x, y, hxy, hnone⟩
      obtain ⟨i, hi, _⟩ := h _ (hb x y hxy)
      exact hnone i ((hcover d x y i).mp hi)
    · rintro ⟨i, j, hne, x, y, hxy, hi, hj⟩
      obtain ⟨k, _, huniq⟩ := h _ (hb x y hxy)
      exact hne ((huniq i ((hcover d x y i).mpr hi)).trans
        (huniq j ((hcover d x y j).mpr hj)).symm)

/-- An upper corner tile has its base on the vertical or diagonal side. -/
theorem top_corner_placement {n b s : ℕ} (hs : 0 < s) (hb : s < b)
    (turn : Fin 6) (shift : Point)
    (hi : ∀ i, inBoard n (place turn shift (corners (b, s) i)))
    (hc : covers (b, s) turn shift (1, 3 * ((n : ℤ) - 1) + 1)) :
    (turn.val = 4 ∧ shift = (0, (n : ℤ))) ∨
      (turn.val = 2 ∧ shift = ((b : ℤ), (n : ℤ) - b)) := by
  obtain ⟨u, v⟩ := shift
  have hvertex := (tile_vertices_inBoard_iff hb.le turn (u, v)).mp hi
  have hface := (covers_iff_face_region hs hb turn (u, v) 0 0 (n - 1)).mp
    (by simpa using hc)
  fin_cases turn <;>
    norm_num [tileFaceRegion, tileVertexRegion, IndexRegion.contains] at hvertex hface ⊢ <;>
    omega

/-- A lower-right corner tile has its base on the horizontal or diagonal side. -/
theorem right_corner_placement {n b s : ℕ} (hs : 0 < s) (hb : s < b)
    (turn : Fin 6) (shift : Point)
    (hi : ∀ i, inBoard n (place turn shift (corners (b, s) i)))
    (hc : covers (b, s) turn shift (3 * ((n : ℤ) - 1) + 1, 1)) :
    (turn.val = 2 ∧ shift = ((n : ℤ), 0)) ∨
      (turn.val = 0 ∧ shift = ((n : ℤ) - b, 0)) := by
  obtain ⟨u, v⟩ := shift
  have hvertex := (tile_vertices_inBoard_iff hb.le turn (u, v)).mp hi
  have hface := (covers_iff_face_region hs hb turn (u, v) 0 (n - 1) 0).mp
    (by simpa using hc)
  fin_cases turn <;>
    norm_num [tileFaceRegion, tileVertexRegion, IndexRegion.contains] at hvertex hface ⊢ <;>
    omega

/-- A tile shared by any two board corners spans a full side. -/
theorem two_corner_faces_imply_full_base {n b s : ℕ} (hs : 0 < s) (hb : s < b)
    (turn : Fin 6) (shift : Point)
    (hi : ∀ i, inBoard n (place turn shift (corners (b, s) i)))
    (hc :
      let A := covers (b, s) turn shift (1, 1)
      let B := covers (b, s) turn shift (3 * ((n : ℤ) - 1) + 1, 1)
      let C := covers (b, s) turn shift (1, 3 * ((n : ℤ) - 1) + 1)
      (A ∧ B) ∨ (B ∧ C) ∨ (C ∧ A)) :
    b = n := by
  let r := tileFaceRegion (b, s) turn shift 0
  have hvertex := (tile_vertices_inBoard_iff hb.le turn shift).mp hi
  have origin : covers (b, s) turn shift (1, 1) ↔ r.contains 0 0 := by
    simpa using covers_iff_face_region hs hb turn shift 0 0 0
  have right : covers (b, s) turn shift (3 * ((n : ℤ) - 1) + 1, 1) ↔
      r.contains (n - 1) 0 := by
    simpa using covers_iff_face_region hs hb turn shift 0 (n - 1) 0
  have top : covers (b, s) turn shift (1, 3 * ((n : ℤ) - 1) + 1) ↔
      r.contains 0 (n - 1) := by
    simpa using covers_iff_face_region hs hb turn shift 0 0 (n - 1)
  dsimp only at hc
  rw [origin, right, top] at hc
  fin_cases turn <;>
    norm_num [r, tileFaceRegion, tileVertexRegion, IndexRegion.contains] at hvertex hc <;>
    omega

/-- A corner tile with a shorter base cannot cover any unit face along
the opposite board side. -/
theorem corner_tile_avoids_opposite_side {n b s : ℕ} (hs : 0 < s) (hb : s < b)
    (hshort : b < n) (turn : Fin 6) (shift : Point)
    (hi : ∀ i, inBoard n (place turn shift (corners (b, s) i))) (x y : ℤ) :
    let owns (u v : ℤ) := covers (b, s) turn shift (3 * u + 1, 3 * v + 1)
    (owns 0 0 → x + y = (n : ℤ) - 1 → ¬ owns x y) ∧
    (owns (n - 1) 0 → ¬ owns 0 y) ∧
    (owns 0 (n - 1) → ¬ owns x 0) := by
  let region := tileFaceRegion (b, s) turn shift 0
  have owns_iff (u v : ℤ) :
      covers (b, s) turn shift (3 * u + 1, 3 * v + 1) ↔ region.contains u v := by
    simpa using covers_iff_face_region hs hb turn shift 0 u v
  have hvertex := (tile_vertices_inBoard_iff hb.le turn shift).mp hi
  dsimp only
  simp only [owns_iff]
  fin_cases turn <;>
    norm_num [region, tileFaceRegion, tileVertexRegion, IndexRegion.contains] at hvertex ⊢ <;>
    omega

/-- A tile covering both incident sides and missing their common corner
cuts off identical face intervals on those sides. -/
theorem two_incident_side_contacts {n b s : ℕ} (hs : 0 < s) (hb : s < b)
    (turn : Fin 6) (shift : Point)
    (hi : ∀ i, inBoard n (place turn shift (corners (b, s) i)))
    (hcorner : ¬ covers (b, s) turn shift (1, 1))
    (x y : ℤ) (hx : covers (b, s) turn shift (3 * x + 1, 1))
    (hy : covers (b, s) turn shift (1, 3 * y + 1)) :
    turn.val = 2 ∧ shift = ((b : ℤ), 0) ∧
      ∀ z : ℤ,
        (covers (b, s) turn shift (3 * z + 1, 1) ↔ (b : ℤ) - s ≤ z ∧ z < b) ∧
        (covers (b, s) turn shift (1, 3 * z + 1) ↔ (b : ℤ) - s ≤ z ∧ z < b) := by
  obtain ⟨u, v⟩ := shift
  let region := tileFaceRegion (b, s) turn (u, v) 0
  have owns (a c : ℤ) :
      covers (b, s) turn (u, v) (3 * a + 1, 3 * c + 1) ↔ region.contains a c := by
    simpa using covers_iff_face_region hs hb turn (u, v) 0 a c
  have hvertex := (tile_vertices_inBoard_iff hb.le turn (u, v)).mp hi
  have hzero : ¬ region.contains 0 0 := by simpa [← owns] using hcorner
  have hleft : region.contains 0 y := by simpa [← owns] using hy
  have hbottom : region.contains x 0 := by simpa [← owns] using hx
  have hbottom_iff (z : ℤ) :
      covers (b, s) turn (u, v) (3 * z + 1, 1) ↔ region.contains z 0 := by
    simpa using owns z 0
  have hleft_iff (z : ℤ) :
      covers (b, s) turn (u, v) (1, 3 * z + 1) ↔ region.contains 0 z := by
    simpa using owns 0 z
  simp only [hbottom_iff, hleft_iff]
  fin_cases turn <;>
    norm_num [region, tileFaceRegion, tileVertexRegion, IndexRegion.contains]
      at hvertex hzero hleft hbottom ⊢
  all_goals first | exact False.elim (by omega) | skip
  refine ⟨⟨by omega, by omega⟩, fun z => ⟨?_, ?_⟩⟩ <;> omega

def exactlyOneOfThree (A B C : Prop) : Prop :=
  (A ∧ ¬ B ∧ ¬ C) ∨ (B ∧ ¬ A ∧ ¬ C) ∨ (C ∧ ¬ A ∧ ¬ B)

/-- In a disjoint, exhaustive cover of a side by a prefix, a nonempty
middle interval and a suffix, the middle starts at the prefix length. -/
theorem middle_interval_starts_after_prefix (n prefixEnd suffixStart lo hi : ℤ)
    (hprefixNonneg : 0 ≤ prefixEnd) (hlo : 0 ≤ lo) (hhi : lo < hi) (hn : hi ≤ n)
    (hcover : ∀ x : ℤ, 0 ≤ x → x < n →
      exactlyOneOfThree (x < prefixEnd) (lo ≤ x ∧ x < hi) (suffixStart ≤ x)) :
    lo = prefixEnd := by
  have hstart := hcover lo hlo (by omega)
  unfold exactlyOneOfThree at hstart
  have hp : prefixEnd ≤ lo := by omega
  have hs : lo < suffixStart := by omega
  have hprefix := hcover prefixEnd (by omega) (by omega)
  unfold exactlyOneOfThree at hprefix
  omega

/-- An origin tile covers unequal prefixes along the two incident sides. -/
theorem origin_tile_prefixes {n b s : ℕ} (hs : 0 < s) (hb : s < b)
    (turn : Fin 6) (shift : Point)
    (hi : ∀ i, inBoard n (place turn shift (corners (b, s) i)))
    (hcorner : covers (b, s) turn shift (1, 1)) :
    ∃ bottom left : ℕ, bottom ≠ left ∧
      ∀ z : ℤ, 0 ≤ z →
        (covers (b, s) turn shift (3 * z + 1, 1) ↔ z < bottom) ∧
        (covers (b, s) turn shift (1, 3 * z + 1) ↔ z < left) := by
  let region := tileFaceRegion (b, s) turn shift 0
  have hvertex := (tile_vertices_inBoard_iff hb.le turn shift).mp hi
  have hface (x y : ℤ) :
      covers (b, s) turn shift (3 * x + 1, 3 * y + 1) ↔ region.contains x y := by
    simpa using covers_iff_face_region hs hb turn shift 0 x y
  have hzero : region.contains 0 0 := (hface 0 0).mp (by simpa using hcorner)
  have hbottom (z : ℤ) : covers (b, s) turn shift (3 * z + 1, 1) ↔
      region.contains z 0 := by simpa using hface z 0
  have hleft (z : ℤ) : covers (b, s) turn shift (1, 3 * z + 1) ↔
      region.contains 0 z := by simpa using hface 0 z
  simp only [hbottom, hleft]
  fin_cases turn <;>
    norm_num [region, tileFaceRegion, tileVertexRegion, IndexRegion.contains] at hvertex hzero ⊢
  all_goals first | exact False.elim (by omega) | skip
  · refine ⟨b, s, by omega, fun z hz => ⟨?_, ?_⟩⟩ <;> omega
  · refine ⟨s, b, by omega, fun z hz => ⟨?_, ?_⟩⟩ <;> omega

/-- In a cover where the tiles at the other two corners give suffixes,
a fourth tile cannot fill gaps on both sides incident to the origin. -/
theorem origin_two_gaps_impossible {n b s B S : ℕ}
    (hs : 0 < s) (hb : s < b) (hS : 0 < S) (hB : S < B) (hBn : B ≤ n)
    (turn fourthTurn : Fin 6) (shift fourthShift : Point)
    (hi : ∀ i, inBoard n (place turn shift (corners (b, s) i)))
    (hfourth : ∀ i, inBoard n (place fourthTurn fourthShift (corners (B, S) i)))
    (hcorner : covers (b, s) turn shift (1, 1))
    (hnot : ¬ covers (B, S) fourthTurn fourthShift (1, 1))
    (bottomSuffix leftSuffix : ℤ)
    (hbottom : ∀ z : ℤ, 0 ≤ z → z < n → exactlyOneOfThree
      (covers (b, s) turn shift (3 * z + 1, 1))
      (covers (B, S) fourthTurn fourthShift (3 * z + 1, 1))
      (bottomSuffix ≤ z))
    (hleft : ∀ z : ℤ, 0 ≤ z → z < n → exactlyOneOfThree
      (covers (b, s) turn shift (1, 3 * z + 1))
      (covers (B, S) fourthTurn fourthShift (1, 3 * z + 1))
      (leftSuffix ≤ z)) :
    ¬ ((∃ x : ℤ, covers (B, S) fourthTurn fourthShift (3 * x + 1, 1)) ∧
       (∃ y : ℤ, covers (B, S) fourthTurn fourthShift (1, 3 * y + 1))) := by
  rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
  obtain ⟨bottom, left, hne, hprefix⟩ := origin_tile_prefixes hs hb turn shift hi hcorner
  obtain ⟨_, _, hgap⟩ :=
    two_incident_side_contacts hS hB fourthTurn fourthShift hfourth hnot x y hx hy
  have hstartBottom := middle_interval_starts_after_prefix n bottom bottomSuffix
    ((B : ℤ) - S) B (by positivity) (by omega) (by omega) (by omega) (by
      intro z hz hn
      simpa only [← (hprefix z hz).1, ← (hgap z).1] using hbottom z hz hn)
  have hstartLeft := middle_interval_starts_after_prefix n left leftSuffix
    ((B : ℤ) - S) B (by positivity) (by omega) (by omega) (by omega) (by
      intro z hz hn
      simpa only [← (hprefix z hz).2, ← (hgap z).2] using hleft z hz hn)
  exact hne (by omega)

/-- Right-corner coverage of the bottom side is a suffix whose length
is either the long base or the leg. -/
theorem right_corner_bottom_suffix {n b s : ℕ} (hs : 0 < s) (hb : s < b)
    (turn : Fin 6) (shift : Point)
    (hi : ∀ i, inBoard n (place turn shift (corners (b, s) i)))
    (hc : covers (b, s) turn shift (3 * ((n : ℤ) - 1) + 1, 1)) :
    ∃ start : ℤ, ∀ z : ℤ, z < n →
      (covers (b, s) turn shift (3 * z + 1, 1) ↔ start ≤ z) := by
  rcases right_corner_placement hs hb turn shift hi hc with ⟨hr, rfl⟩ | ⟨hr, rfl⟩
  · have he : turn = 2 := Fin.ext hr
    subst turn
    refine ⟨(n : ℤ) - s, fun z hz => ?_⟩
    simpa only [mul_zero, zero_add, Fin.val_zero, Nat.cast_zero, add_zero] using
      (covers_iff_face_region hs hb 2 (n, 0) 0 z 0).trans
        (by
          have hreg : tileFaceRegion (b, s) 2 (n, 0) 0 =
              ⟨(n : ℤ) - b, (n : ℤ) - 1, 0, 0 + (b : ℤ) - 1,
                (n : ℤ) + 0 - s - (0 : Fin 2).val, (n : ℤ) + 0 - (0 : Fin 2).val - 1⟩ := rfl
          rw [hreg]
          unfold IndexRegion.contains
          norm_num
          omega)
  · have he : turn = 0 := Fin.ext hr
    subst turn
    refine ⟨(n : ℤ) - b, fun z hz => ?_⟩
    simpa only [mul_zero, zero_add, Fin.val_zero, Nat.cast_zero, add_zero] using
      (covers_iff_face_region hs hb 0 ((n : ℤ) - b, 0) 0 z 0).trans
        (by norm_num [tileFaceRegion, tileVertexRegion, IndexRegion.contains]; omega)

/-- Top-corner coverage of the left side is a suffix. -/
theorem top_corner_left_suffix {n b s : ℕ} (hs : 0 < s) (hb : s < b)
    (turn : Fin 6) (shift : Point)
    (hi : ∀ i, inBoard n (place turn shift (corners (b, s) i)))
    (hc : covers (b, s) turn shift (1, 3 * ((n : ℤ) - 1) + 1)) :
    ∃ start : ℤ, ∀ z : ℤ, z < n →
      (covers (b, s) turn shift (1, 3 * z + 1) ↔ start ≤ z) := by
  let region := tileFaceRegion (b, s) turn shift 0
  have hleft (z : ℤ) :
      covers (b, s) turn shift (1, 3 * z + 1) ↔ region.contains 0 z := by
    simpa using covers_iff_face_region hs hb turn shift 0 0 z
  have hcorner := (hleft (n - 1)).mp hc
  have hvertex := (tile_vertices_inBoard_iff hb.le turn shift).mp hi
  simp only [hleft]
  fin_cases turn <;>
    norm_num [region, tileFaceRegion, tileVertexRegion, IndexRegion.contains] at hcorner hvertex ⊢
  all_goals first | exact False.elim (by omega) | skip
  · exact ⟨(n : ℤ) - s, fun z hz => by omega⟩
  · exact ⟨(n : ℤ) - b, fun z hz => by omega⟩

private theorem boundary_unique_of_four {P : Fin 4 → Prop} (hex : ∃! j, P j) :
    (¬ P 2 → exactlyOneOfThree (P 0) (P 3) (P 1)) ∧
    (¬ P 1 → exactlyOneOfThree (P 0) (P 3) (P 2)) := by
  simp [ExistsUnique, Fin.exists_fin_succ, Fin.forall_fin_succ] at hex
  unfold exactlyOneOfThree
  tauto

/-- For any exact four-tile cover with no full-side tile, index the
three corner tiles first. The fourth cannot meet both origin sides. -/
theorem indexed_no_two_origin_sides {n : ℕ} {shape : Fin 4 → Shape}
    {turn : Fin 4 → Fin 6} {shift : Fin 4 → Point}
    (hshape : ∀ j, 0 < (shape j).2 ∧ (shape j).2 < (shape j).1 ∧ (shape j).1 < n)
    (hin : ∀ j i, inBoard n (place (turn j) (shift j) (corners (shape j) i)))
    (hcover : ∀ p, BoardFace n p → ∃! j, covers (shape j) (turn j) (shift j) p)
    (hzero : covers (shape 0) (turn 0) (shift 0) (1, 1))
    (hright : covers (shape 1) (turn 1) (shift 1) (3 * ((n : ℤ) - 1) + 1, 1))
    (htop : covers (shape 2) (turn 2) (shift 2) (1, 3 * ((n : ℤ) - 1) + 1)) :
    ¬ ((∃ x : ℤ, covers (shape 3) (turn 3) (shift 3) (3 * x + 1, 1)) ∧
       (∃ y : ℤ, covers (shape 3) (turn 3) (shift 3) (1, 3 * y + 1))) := by
  have bottomFace (z : ℤ) (hz : 0 ≤ z) (hn : z < n) : BoardFace n (3 * z + 1, 1) :=
    boardFace_iff_index.mpr ⟨0, z, 0, hz, by omega, by simp; omega, by simp⟩
  have leftFace (z : ℤ) (hz : 0 ≤ z) (hn : z < n) : BoardFace n (1, 3 * z + 1) :=
    boardFace_iff_index.mpr ⟨0, 0, z, by omega, hz, by simp; omega, by simp⟩
  have hn : (0 : ℤ) < n := by have := (hshape 0).2.2; omega
  have hnot : ¬ covers (shape 3) (turn 3) (shift 3) (1, 1) := by
    intro h
    obtain ⟨j, _, hj⟩ := hcover _ (bottomFace 0 (by omega) hn)
    exact (by decide : (0 : Fin 4) ≠ 3) ((hj 0 hzero).trans (hj 3 h).symm)
  obtain ⟨bottom, hb⟩ :=
    right_corner_bottom_suffix (hshape 1).1 (hshape 1).2.1 (turn 1) (shift 1) (hin 1) hright
  obtain ⟨left, hl⟩ :=
    top_corner_left_suffix (hshape 2).1 (hshape 2).2.1 (turn 2) (shift 2) (hin 2) htop
  apply origin_two_gaps_impossible (hshape 0).1 (hshape 0).2.1 (hshape 3).1 (hshape 3).2.1
    (hshape 3).2.2.le (turn 0) (turn 3) (shift 0) (shift 3) (hin 0) (hin 3)
    hzero hnot bottom left
  · intro z hz hn
    have haway := (corner_tile_avoids_opposite_side (hshape 2).1 (hshape 2).2.1
      (hshape 2).2.2 (turn 2) (shift 2) (hin 2) z 0).2.2 (by simpa using htop)
    simpa only [← hb z hn] using
      (boundary_unique_of_four (hcover _ (bottomFace z hz hn))).1 (by simpa using haway)
  · intro z hz hn
    have haway := (corner_tile_avoids_opposite_side (hshape 1).1 (hshape 1).2.1
      (hshape 1).2.2 (turn 1) (shift 1) (hin 1) 0 z).2.1 (by simpa using hright)
    simpa only [← hl z hn] using
      (boundary_unique_of_four (hcover _ (leftFace z hz hn))).2 (by simpa using haway)

end A389392

open OMA.S_oeis_a389392

namespace A389392

/-- A tile covering the origin face has an acute vertex at the origin,
with its long base on one of the two incident board sides. -/
theorem origin_face_placement {n b s : ℕ} (hs : 0 < s) (hb : s < b)
    (turn : Fin 6) (shift : Point)
    (hi : ∀ i, inBoard n (place turn shift (corners (b, s) i)))
    (hc : covers (b, s) turn shift (1, 1)) :
    (turn = 0 ∧ shift = (0, 0)) ∨ (turn = 4 ∧ shift = (0, (b : ℤ))) := by
  obtain ⟨x, y⟩ := shift
  have hs' : (0 : ℤ) < s := by exact_mod_cast hs
  have hb' : (s : ℤ) < b := by exact_mod_cast hb
  have hlong : (0 : ℤ) < b := hs'.trans hb'
  have hshort : 0 < (b : ℤ) - s := sub_pos.mpr hb'
  have next₀ : (0 : Fin 4) + 1 = 1 := rfl
  have next₁ : (1 : Fin 4) + 1 = 2 := rfl
  have next₂ : (2 : Fin 4) + 1 = 3 := rfl
  have next₃ : (3 : Fin 4) + 1 = 0 := rfl
  have corner₀ : corners (b, s) 0 = (0, 0) := rfl
  have corner₁ : corners (b, s) 1 = ((b : ℤ), 0) := rfl
  have corner₂ : corners (b, s) 2 = ((b : ℤ) - s, (s : ℤ)) := rfl
  have corner₃ : corners (b, s) 3 = (0, (s : ℤ)) := rfl
  unfold covers at hc
  have c₀ := hc 0
  have c₁ := hc 1
  have c₂ := hc 2
  have c₃ := hc 3
  clear hc
  simp only [next₀, next₁, next₂, next₃, corner₀, corner₁, corner₂, corner₃] at c₀ c₁ c₂ c₃
  have i₀ := hi 0
  have i₁ := hi 1
  have i₂ := hi 2
  have i₃ := hi 3
  clear hi
  simp only [corner₀, corner₁, corner₂, corner₃] at i₀ i₁ i₂ i₃
  fin_cases turn <;>
    norm_num [place, rotate, inBoard, leftOf, Function.iterate_succ_apply']
      at c₀ c₁ c₂ c₃ i₀ i₁ i₂ i₃
  · have hx : 3 * x ≤ 1 := by nlinarith only [c₃, hs']
    have hy : 3 * y ≤ 1 := by nlinarith only [c₀, hlong]
    exact Or.inl ⟨by decide, Prod.ext (by omega) (by omega)⟩
  · have hsum : 3 * (x + y) ≤ 2 := by nlinarith only [c₃, hs']
    omega
  · have hsum : 3 * (x + y - s) ≤ 2 := by nlinarith only [c₂, hshort]
    omega
  · have hsum : 3 * (x + y - b) ≤ 2 := by nlinarith only [c₁, hs']
    omega
  · have hx : 3 * x ≤ 1 := by nlinarith only [c₀, hlong]
    have hy : 3 * (y - b) ≤ 1 := by nlinarith only [c₁, hs']
    exact Or.inr ⟨by decide, Prod.ext (by omega) (by omega)⟩
  · have hsum : 3 * (x + y) ≤ 2 := by nlinarith only [c₀, hlong]
    omega

end A389392

open OMA.S_oeis_a389392

namespace A389392

/-- Rotate the triangular board through 120 degrees. The argument is
the board side in the same coordinate units as p. -/
def rotateBoard (n : ℤ) (p : Point) : Point :=
  (n - p.1 - p.2, p.1)

theorem rotateBoard_three (n : ℤ) (p : Point) :
    rotateBoard n (rotateBoard n (rotateBoard n p)) = p := by
  apply Prod.ext <;> simp [rotateBoard] <;> ring

theorem board_rotation_preserves_vertices (n : ℕ) (p : Point) :
    inBoard n (rotateBoard n p) ↔ inBoard n p := by
  simp [rotateBoard, inBoard]
  omega

private theorem rotating_placement (n : ℤ) (r : Fin 6) (shift p : Point) :
    place (r + 2) (rotateBoard n shift) p = rotateBoard n (place r shift p) := by
  fin_cases r <;> apply Prod.ext <;>
    norm_num [place, rotateBoard, rotate, Fin.add_def, Function.iterate_succ_apply'] <;>
    ring

private theorem leftOf_rotation (n : ℤ) (a b p : Point) :
    leftOf (rotateBoard n a) (rotateBoard n b) (rotateBoard n p) ↔ leftOf a b p := by
  unfold leftOf rotateBoard
  dsimp only
  constructor <;> intro h <;> nlinarith only [h]

theorem board_rotation_preserves_coverage (n : ℤ) (shape : Shape)
    (r : Fin 6) (shift p : Point) :
    covers shape (r + 2) (rotateBoard n shift) (rotateBoard (3 * n) p) ↔
      covers shape r shift p := by
  have hscale (q : Point) :
      (3 * (rotateBoard n q).1, 3 * (rotateBoard n q).2) =
        rotateBoard (3 * n) (3 * q.1, 3 * q.2) := by
    apply Prod.ext
    · simp [rotateBoard]
      ring
    · rfl
  simp only [covers, rotating_placement, hscale, leftOf_rotation]

/-- Rotation cycles the two face indices and their remaining distance
from the opposite side. The face orientation stays fixed. -/
theorem rotateBoard_face_indices (n x y : ℤ) (d : Fin 2) :
    rotateBoard (3 * n) (3 * x + d.val + 1, 3 * y + d.val + 1) =
      (3 * (n - x - y - d.val - 1) + d.val + 1, 3 * x + d.val + 1) := by
  apply Prod.ext
  · simp [rotateBoard]
    ring
  · rfl

private theorem boardFace_rotate {n : ℕ} {p : Point} (hp : BoardFace n p) :
    BoardFace n (rotateBoard (3 * (n : ℤ)) p) := by
  obtain ⟨x, y, d, rfl, hx, hy, hsum⟩ := hp
  refine ⟨n - x - y - (d.val + 1), x, d, ?_, ?_⟩
  · fin_cases d <;> norm_num [rotateBoard, Prod.mk.injEq] at hsum ⊢ <;> omega
  · fin_cases d <;> norm_num [rotateBoard, inBoard] at hx hy hsum ⊢ <;> omega

theorem board_rotation_preserves_faces (n : ℕ) (p : Point) :
    BoardFace n (rotateBoard (3 * (n : ℤ)) p) ↔ BoardFace n p := by
  constructor
  · intro h
    simpa only [rotateBoard_three] using boardFace_rotate (boardFace_rotate h)
  · exact boardFace_rotate

/-- Rotating all indexed tiles preserves containment and exact-once coverage. -/
theorem rotate_indexed_tiling {n count : ℕ} {shape : Fin count → Shape}
    {turn : Fin count → Fin 6} {shift : Fin count → Point}
    (hin : ∀ j i, inBoard n (place (turn j) (shift j) (corners (shape j) i)))
    (hcover : ∀ p, BoardFace n p → ∃! j, covers (shape j) (turn j) (shift j) p) :
    (∀ j i, inBoard n (place (turn j + 2) (rotateBoard n (shift j)) (corners (shape j) i))) ∧
    ∀ p, BoardFace n p → ∃! j,
      covers (shape j) (turn j + 2) (rotateBoard n (shift j)) p := by
  constructor
  · intro j i
    rw [rotating_placement, board_rotation_preserves_vertices]
    exact hin j i
  · intro p hp
    let q := rotateBoard (3 * (n : ℤ)) (rotateBoard (3 * (n : ℤ)) p)
    have hq : BoardFace n q := boardFace_rotate (boardFace_rotate hp)
    have hrot : rotateBoard (3 * (n : ℤ)) q = p := rotateBoard_three _ _
    rw [← hrot]
    simp only [board_rotation_preserves_coverage]
    exact hcover q hq

end A389392

open OMA.S_oeis_a389392

namespace A389392

/-- A full-length base fits only along a board side. -/
theorem full_base_placement {n s : ℕ} (hs : 0 < s) (hb : s < n)
    (turn : Fin 6) (shift : Point)
    (hi : ∀ i, inBoard n (place turn shift (corners (n, s) i))) :
    (turn.val = 0 ∧ shift = (0, 0)) ∨
    (turn.val = 2 ∧ shift = ((n : ℤ), 0)) ∨
    (turn.val = 4 ∧ shift = (0, (n : ℤ))) := by
  obtain ⟨x, y⟩ := shift
  have hv := (tile_vertices_inBoard_iff hb.le turn (x, y)).mp hi
  fin_cases turn <;> norm_num [tileVertexRegion] at hv ⊢ <;> omega

/-- A tile inside the board covers a face on the row of its lowest vertex. -/
theorem tile_covers_lowest_row {n b s : ℕ} (hs : 0 < s) (hb : s < b)
    (turn : Fin 6) (shift : Point)
    (hi : ∀ i, inBoard n (place turn shift (corners (b, s) i))) :
    ∃ (d : Fin 2) (x : ℤ),
      let y := (tileVertexRegion (b, s) turn shift).ly
      let p : Point := (3 * x + d.val + 1, 3 * y + d.val + 1)
      BoardFace n p ∧ covers (b, s) turn shift p := by
  let y := (tileVertexRegion (b, s) turn shift).ly
  have hv := (tile_vertices_inBoard_iff hb.le turn shift).mp hi
  suffices ∃ (d : Fin 2) (x : ℤ), (boardIndexRegion n d).contains x y ∧
      (tileFaceRegion (b, s) turn shift d).contains x y by
    obtain ⟨d, x, hboard, htile⟩ := this
    obtain ⟨hx, hy, hsum⟩ := (boardIndexRegion_contains n d x y).mp hboard
    exact ⟨d, x, boardFace_iff_index.mpr ⟨d, x, y, hx, hy, hsum, rfl⟩,
      (covers_iff_face_region hs hb turn shift d x y).mpr htile⟩
  fin_cases turn
  · refine ⟨0, shift.1, ?_⟩
    norm_num [y, tileVertexRegion, tileFaceRegion, boardIndexRegion, IndexRegion.contains] at hv ⊢
    omega
  · refine ⟨1, shift.1 - 1, ?_⟩
    norm_num [y, tileVertexRegion, tileFaceRegion, boardIndexRegion, IndexRegion.contains] at hv ⊢
    omega
  · refine ⟨0, shift.1 - s, ?_⟩
    norm_num [y, tileVertexRegion, tileFaceRegion, boardIndexRegion, IndexRegion.contains] at hv ⊢
    omega
  · refine ⟨0, shift.1 - b + s, ?_⟩
    norm_num [y, tileVertexRegion, tileFaceRegion, boardIndexRegion, IndexRegion.contains] at hv ⊢
    omega
  · refine ⟨0, shift.1, ?_⟩
    norm_num [y, tileVertexRegion, tileFaceRegion, boardIndexRegion, IndexRegion.contains] at hv ⊢
    omega
  · refine ⟨1, shift.1 + b - 1, ?_⟩
    norm_num [y, tileVertexRegion, tileFaceRegion, boardIndexRegion, IndexRegion.contains] at hv ⊢
    omega

/-- On either face orientation, the full bottom tile occupies the rows below its leg length. -/
theorem full_bottom_covers_iff {n s : ℕ} (hs : 0 < s) (hb : s < n)
    (d : Fin 2) (x y : ℤ) (hboard : (boardIndexRegion n d).contains x y) :
    covers (n, s) 0 (0, 0) (3 * x + d.val + 1, 3 * y + d.val + 1) ↔ y < s := by
  rw [covers_iff_face_region hs hb]
  norm_num [boardIndexRegion, tileVertexRegion, tileFaceRegion, IndexRegion.contains] at hboard ⊢
  omega

/-- Any tile disjoint from the full bottom tile has every vertex at or above its upper edge. -/
theorem disjoint_tile_above_full_bottom {n t b s : ℕ}
    (ht : 0 < t) (htn : t < n) (hs : 0 < s) (hb : s < b)
    (turn : Fin 6) (shift : Point)
    (hi : ∀ i, inBoard n (place turn shift (corners (b, s) i)))
    (hdisjoint : ∀ p, BoardFace n p →
      covers (b, s) turn shift p → ¬ covers (n, t) 0 (0, 0) p) :
    (t : ℤ) ≤ (tileVertexRegion (b, s) turn shift).ly := by
  by_contra! hbelow
  obtain ⟨d, x, hboard, htile⟩ := tile_covers_lowest_row hs hb turn shift hi
  let y := (tileVertexRegion (b, s) turn shift).ly
  have hindices (d : Fin 2) (x y : ℤ)
      (h : BoardFace n (3 * x + d.val + 1, 3 * y + d.val + 1)) :
      (boardIndexRegion n d).contains x y := by
    obtain ⟨e, u, v, hu, hv, hsum, heq⟩ := boardFace_iff_index.mp h
    rw [Prod.mk.injEq] at heq
    obtain ⟨h₁, h₂⟩ := heq
    exact (boardIndexRegion_contains n d x y).mpr (by omega)
  exact hdisjoint _ hboard htile
    ((full_bottom_covers_iff ht htn d x y (hindices d x y hboard)).mpr hbelow)

private theorem shift_down_inBoard {n t b s : ℕ} (ht : t ≤ n) (hb : s ≤ b)
    (turn : Fin 6) (shift : Point)
    (hi : ∀ i, inBoard n (place turn shift (corners (b, s) i)))
    (hmin : (t : ℤ) ≤ (tileVertexRegion (b, s) turn shift).ly) :
    ∀ i, inBoard (n - t)
      (place turn (shift.1, shift.2 - t) (corners (b, s) i)) := by
  have h := (tile_vertices_inBoard_iff hb turn shift).mp hi
  apply (tile_vertices_inBoard_iff hb turn (shift.1, shift.2 - t)).mpr
  fin_cases turn <;> norm_num [tileVertexRegion] at h hmin ⊢ <;> omega

private theorem move_face_up {n t : ℕ} (ht : t ≤ n) {p : Point}
    (hp : BoardFace (n - t) p) :
    BoardFace n (p.1, p.2 + 3 * (t : ℤ)) := by
  obtain ⟨d, x, y, hx, hy, hsum, rfl⟩ := boardFace_iff_index.mp hp
  refine boardFace_iff_index.mpr ⟨d, x, y + t, hx, by omega, by omega, ?_⟩
  apply Prod.ext
  · rfl
  · dsimp
    ring

private theorem cover_shift_down (shape : Shape) (turn : Fin 6) (shift p : Point) (t : ℤ) :
    covers shape turn (shift.1, shift.2 - t) p ↔
      covers shape turn shift (p.1, p.2 + 3 * t) := by
  unfold covers
  apply forall_congr'
  intro i
  simp only [place, leftOf]
  ring_nf

/-- Removing the full bottom tile and translating leaves an exact cover
of the smaller triangle by the remaining tiles. -/
theorem remove_full_bottom {n t count : ℕ} (ht : 0 < t) (htn : t < n)
    {shape : Fin count → Shape} {turn : Fin count → Fin 6} {shift : Fin count → Point}
    (hshape : ∀ j, 0 < (shape j).2 ∧ (shape j).2 < (shape j).1)
    (hin : ∀ j i, inBoard n (place (turn j) (shift j) (corners (shape j) i)))
    (hexact : ∀ p, BoardFace n p →
      (covers (n, t) 0 (0, 0) p ∧ ∀ j, ¬ covers (shape j) (turn j) (shift j) p) ∨
      (¬ covers (n, t) 0 (0, 0) p ∧ ∃! j, covers (shape j) (turn j) (shift j) p)) :
    (∀ j i, inBoard (n - t)
      (place (turn j) ((shift j).1, (shift j).2 - t) (corners (shape j) i))) ∧
    (∀ p, BoardFace (n - t) p → ∃! j,
      covers (shape j) (turn j) ((shift j).1, (shift j).2 - t) p) := by
  constructor
  · intro j
    apply shift_down_inBoard htn.le (hshape j).2.le _ _ (hin j)
    apply disjoint_tile_above_full_bottom ht htn (hshape j).1 (hshape j).2 _ _ (hin j)
    intro p hp hj hfull
    rcases hexact p hp with ⟨_, hnone⟩ | ⟨hnot, _⟩
    · exact hnone j hj
    · exact hnot hfull
  · intro p hp
    simp only [cover_shift_down]
    have hlarge := move_face_up htn.le hp
    have hnot : ¬ covers (n, t) 0 (0, 0) (p.1, p.2 + 3 * (t : ℤ)) := by
      obtain ⟨d, x, y, hx, hy, hsum, rfl⟩ := boardFace_iff_index.mp hp
      have heq : 3 * y + d.val + 1 + 3 * (t : ℤ) = 3 * (y + t) + d.val + 1 := by ring
      rw [heq]
      have hboard := (boardIndexRegion_contains n d x (y + t)).mpr
        ⟨hx, by omega, by omega⟩
      rw [full_bottom_covers_iff ht htn d x (y + t) hboard]
      omega
    rcases hexact _ hlarge with ⟨hfull, _⟩ | ⟨_, hrest⟩
    · exact (hnot hfull).elim
    · exact hrest

/-- The long base of every contained tile is at most the board side. -/
theorem tile_base_le_board {n b s : ℕ} (hb : s ≤ b) (r : Fin 6) (shift : Point)
    (hin : ∀ i, inBoard n (place r shift (corners (b, s) i))) : b ≤ n := by
  have h := (tile_vertices_inBoard_iff hb r shift).mp hin
  fin_cases r <;> norm_num [tileVertexRegion] at h <;> omega

/-- Any full-side tile can be moved to the bottom and removed. The
remaining tile shapes keep their original indices apart from the removed tile. -/
theorem remove_full_tile {n count : ℕ} {shape : Fin (count + 1) → Shape}
    {turn : Fin (count + 1) → Fin 6} {shift : Fin (count + 1) → Point}
    (hshape : ∀ j, 0 < (shape j).2 ∧ (shape j).2 < (shape j).1)
    (hin : ∀ j i, inBoard n (place (turn j) (shift j) (corners (shape j) i)))
    (hcover : ∀ p, BoardFace n p → ∃! j, covers (shape j) (turn j) (shift j) p)
    (pivot : Fin (count + 1)) (hfull : (shape pivot).1 = n) :
    ∃ (newTurn : Fin count → Fin 6) (newShift : Fin count → Point),
      (∀ j i, inBoard (n - (shape pivot).2)
        (place (newTurn j) (newShift j) (corners (shape (pivot.succAbove j)) i))) ∧
      ∀ p, BoardFace (n - (shape pivot).2) p →
        ∃! j, covers (shape (pivot.succAbove j)) (newTurn j) (newShift j) p := by
  let t := (shape pivot).2
  have htile : shape pivot = (n, t) := Prod.ext hfull rfl
  have ht : 0 < t := (hshape pivot).1
  have htn : t < n := hfull ▸ (hshape pivot).2
  have remove (r : Fin (count + 1) → Fin 6) (s : Fin (count + 1) → Point)
      (hi : ∀ j i, inBoard n (place (r j) (s j) (corners (shape j) i)))
      (hc : ∀ p, BoardFace n p → ∃! j, covers (shape j) (r j) (s j) p)
      (hr : r pivot = 0) (hs : s pivot = (0, 0)) :
      ∃ (newTurn : Fin count → Fin 6) (newShift : Fin count → Point),
        (∀ j i, inBoard (n - t)
          (place (newTurn j) (newShift j) (corners (shape (pivot.succAbove j)) i))) ∧
        ∀ p, BoardFace (n - t) p →
          ∃! j, covers (shape (pivot.succAbove j)) (newTurn j) (newShift j) p := by
    have hexact (p : Point) (hp : BoardFace n p) :
        (covers (n, t) 0 (0, 0) p ∧
          ∀ j, ¬ covers (shape (pivot.succAbove j)) (r (pivot.succAbove j)) (s (pivot.succAbove j)) p) ∨
        (¬ covers (n, t) 0 (0, 0) p ∧
          ∃! j, covers (shape (pivot.succAbove j)) (r (pivot.succAbove j)) (s (pivot.succAbove j)) p) := by
      obtain ⟨j, hj, hu⟩ := hc p hp
      by_cases he : j = pivot
      · subst j
        left
        refine ⟨by simpa only [htile, hr, hs] using hj, fun k hk => ?_⟩
        exact Fin.succAbove_ne _ _ (hu _ hk)
      · right
        refine ⟨fun hpivot => he (hu _ (by simpa only [htile, hr, hs] using hpivot)).symm, ?_⟩
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq he
        exact ⟨k, hj, fun l hl => Fin.succAbove_right_injective (hu _ hl)⟩
    obtain ⟨hinside, hcovered⟩ := remove_full_bottom ht htn
      (fun j => hshape (pivot.succAbove j)) (fun j i => hi (pivot.succAbove j) i) hexact
    exact ⟨fun j => r (pivot.succAbove j),
      fun j => ((s (pivot.succAbove j)).1, (s (pivot.succAbove j)).2 - t),
      hinside, hcovered⟩
  have hplace := full_base_placement ht htn (turn pivot) (shift pivot)
    (fun i => by simpa [htile] using hin pivot i)
  rcases hplace with ⟨hr, hs⟩ | ⟨hr, hs⟩ | ⟨hr, hs⟩
  · exact remove turn shift hin hcover (Fin.ext hr) hs
  · obtain ⟨hi, hc⟩ := rotate_indexed_tiling hin hcover
    obtain ⟨hi', hc'⟩ := rotate_indexed_tiling hi hc
    have hturn : turn pivot = 2 := Fin.ext hr
    exact remove _ _ hi' hc' (by rw [hturn]; decide) (by simp [hs, rotateBoard])
  · obtain ⟨hi, hc⟩ := rotate_indexed_tiling hin hcover
    have hturn : turn pivot = 4 := Fin.ext hr
    exact remove _ _ hi hc (by rw [hturn]; decide) (by simp [hs, rotateBoard])

end A389392

open OMA.S_oeis_a389392

namespace A389392

theorem bottom_row_tile {b s : ℕ} (hs : 0 < s) (hb : s < b)
    (u x : ℤ) (d : Fin 2) :
    covers (b, s) 0 (u, 0) (3 * x + d.val + 1, d.val + 1) ↔
      u ≤ x ∧ x ≤ u + b - d.val - 1 := by
  have h := covers_iff_face_region hs hb 0 (u, 0) d x 0
  rw [show (3 * (0 : ℤ) + d.val + 1) = d.val + 1 by ring] at h
  rw [h]
  norm_num [tileVertexRegion, tileFaceRegion, IndexRegion.contains]
  omega

theorem top_corner_avoids_bottom_row {n b s : ℕ} (hs : 0 < s) (hb : s < b)
    (hshort : b < n) (turn : Fin 6) (shift : Point)
    (hi : ∀ i, inBoard n (place turn shift (corners (b, s) i)))
    (hc : covers (b, s) turn shift (1, 3 * ((n : ℤ) - 1) + 1))
    (x : ℤ) (d : Fin 2) :
    ¬ covers (b, s) turn shift (3 * x + d.val + 1, d.val + 1) := by
  have h := covers_iff_face_region hs hb turn shift d x 0
  rw [show (3 * (0 : ℤ) + d.val + 1) = d.val + 1 by ring] at h
  rw [h]
  obtain ⟨u, v⟩ := shift
  have ht := top_corner_placement hs hb turn (u, v) hi hc
  fin_cases turn <;> norm_num at ht
  all_goals norm_num [tileVertexRegion, tileFaceRegion, IndexRegion.contains]
  all_goals omega

/-- Two short corner bases sharing the bottom side leave a gap in
the other face orientation just above where they meet. -/
theorem three_tiles_no_two_bottom_bases {n : ℕ} {shape : Fin 3 → Shape}
    {turn : Fin 3 → Fin 6} {shift : Fin 3 → Point}
    (hshape : ∀ j, 0 < (shape j).2 ∧ (shape j).2 < (shape j).1 ∧ (shape j).1 < n)
    (hin : ∀ j i, inBoard n (place (turn j) (shift j) (corners (shape j) i)))
    (hcover : ∀ p, BoardFace n p → ∃! j, covers (shape j) (turn j) (shift j) p)
    (htop : covers (shape 2) (turn 2) (shift 2) (1, 3 * ((n : ℤ) - 1) + 1))
    (hr₀ : turn 0 = 0) (hr₁ : turn 1 = 0)
    (hs₀ : shift 0 = (0, 0)) (hs₁ : shift 1 = ((n : ℤ) - (shape 1).1, 0)) :
    False := by
  let x : ℤ := ((shape 0).1 : ℤ) - 1
  have hsmall (d : Fin 2) : x + 0 ≤ (n : ℤ) - d.val - 1 := by
    have := (hshape 0).2.2
    dsimp [x]
    omega
  have hx : 0 ≤ x := by
    have := (hshape 0).1
    have := (hshape 0).2.1
    dsimp [x]
    omega
  have hface (d : Fin 2) : BoardFace n (3 * x + d.val + 1, d.val + 1) :=
    boardFace_iff_index.mpr ⟨d, x, 0, hx, by omega, hsmall d, by simp⟩
  have h0 (d : Fin 2) :
      covers (shape 0) (turn 0) (shift 0) (3 * x + d.val + 1, d.val + 1) ↔
        0 ≤ x ∧ x ≤ (shape 0).1 - (d.val : ℤ) - 1 := by
    rw [hr₀, hs₀]
    simpa only [zero_add] using bottom_row_tile (hshape 0).1 (hshape 0).2.1 0 x d
  have h1 (d : Fin 2) :
      covers (shape 1) (turn 1) (shift 1) (3 * x + d.val + 1, d.val + 1) ↔
        (n : ℤ) - (shape 1).1 ≤ x ∧ x ≤ n - (d.val : ℤ) - 1 := by
    rw [hr₁, hs₁, bottom_row_tile (hshape 1).1 (hshape 1).2.1]
    omega
  have hc0 := (h0 0).mpr ⟨hx, by simp [x]⟩
  obtain ⟨i, _, huniq⟩ := hcover _ (hface 0)
  have hleft : x < (n : ℤ) - (shape 1).1 := by
    by_contra! hle
    have hc1 := (h1 0).mpr ⟨hle, by simpa using hsmall 0⟩
    exact (by decide : (0 : Fin 3) ≠ 1) ((huniq 0 hc0).trans (huniq 1 hc1).symm)
  obtain ⟨j, hj, _⟩ := hcover _ (hface 1)
  fin_cases j
  · have hf := (h0 1).mp hj
    norm_num [x] at hf
  · exact hleft.not_ge ((h1 1).mp hj).1
  · exact top_corner_avoids_bottom_row (hshape 2).1 (hshape 2).2.1
      (hshape 2).2.2 (turn 2) (shift 2) (hin 2) htop x 1 hj

/-- No admissible trapezoid inside the board covers all three corners. -/
theorem tile_cannot_cover_three_corners {n b s : ℕ} (hs : 0 < s) (hb : s < b)
    (turn : Fin 6) (shift : Point)
    (hi : ∀ i, inBoard n (place turn shift (corners (b, s) i)))
    (hzero : covers (b, s) turn shift (1, 1))
    (hright : covers (b, s) turn shift (3 * ((n : ℤ) - 1) + 1, 1))
    (htop : covers (b, s) turn shift (1, 3 * ((n : ℤ) - 1) + 1)) : False := by
  let region := tileFaceRegion (b, s) turn shift 0
  have hface (x y : ℤ) :
      covers (b, s) turn shift (3 * x + 1, 3 * y + 1) ↔ region.contains x y := by
    simpa using covers_iff_face_region hs hb turn shift 0 x y
  have hz := (hface 0 0).mp (by simpa using hzero)
  have hr := (hface (n - 1) 0).mp (by simpa using hright)
  have ht := (hface 0 (n - 1)).mp (by simpa using htop)
  have hv := (tile_vertices_inBoard_iff hb.le turn shift).mp hi
  fin_cases turn <;>
    norm_num [region, tileVertexRegion, tileFaceRegion, IndexRegion.contains] at hz hr ht hv <;>
    omega

private theorem board_corner_faces {n : ℕ} (hn : 0 < n) :
    BoardFace n (1, 1) ∧
    BoardFace n (3 * ((n : ℤ) - 1) + 1, 1) ∧
    BoardFace n (1, 3 * ((n : ℤ) - 1) + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · exact boardFace_iff_index.mpr ⟨0, 0, 0, by omega, by omega, by simp; omega, by simp⟩
  · exact boardFace_iff_index.mpr ⟨0, (n : ℤ) - 1, 0, by omega, by omega, by simp, by simp⟩
  · exact boardFace_iff_index.mpr ⟨0, 0, (n : ℤ) - 1, by omega, by omega, by simp, by simp⟩

private theorem no_one_tile_cover {n : ℕ} (hn : 0 < n)
    {shape : Fin 1 → Shape} {turn : Fin 1 → Fin 6} {shift : Fin 1 → Point}
    (hshape : ∀ j, 0 < (shape j).2 ∧ (shape j).2 < (shape j).1)
    (hin : ∀ j i, inBoard n (place (turn j) (shift j) (corners (shape j) i)))
    (hcover : ∀ p, BoardFace n p → ∃! j, covers (shape j) (turn j) (shift j) p) : False := by
  have h (p : Point) (hp : BoardFace n p) : covers (shape 0) (turn 0) (shift 0) p := by
    obtain ⟨j, hj, _⟩ := hcover p hp
    simpa only [Subsingleton.elim j (0 : Fin 1)] using hj
  obtain ⟨hzero, hright, htop⟩ := board_corner_faces hn
  exact tile_cannot_cover_three_corners (hshape 0).1 (hshape 0).2 _ _ (hin 0)
    (h _ hzero) (h _ hright) (h _ htop)

/-- No two admissible trapezoids can tile a positive-side triangle. -/
theorem no_two_tile_cover {n : ℕ} (hn : 0 < n)
    {shape : Fin 2 → Shape} {turn : Fin 2 → Fin 6} {shift : Fin 2 → Point}
    (hshape : ∀ j, 0 < (shape j).2 ∧ (shape j).2 < (shape j).1)
    (hin : ∀ j i, inBoard n (place (turn j) (shift j) (corners (shape j) i)))
    (hcover : ∀ p, BoardFace n p → ∃! j, covers (shape j) (turn j) (shift j) p) : False := by
  by_cases hfull : ∃ i, (shape i).1 = n
  · obtain ⟨i, hi⟩ := hfull
    obtain ⟨_, _, hinside, hcovered⟩ := remove_full_tile hshape hin hcover i hi
    have ht := (hshape i).2
    exact no_one_tile_cover (by omega) (fun j => hshape (i.succAbove j)) hinside hcovered
  · obtain ⟨hzero, hright, htop⟩ := board_corner_faces hn
    obtain ⟨i, hi, _⟩ := hcover _ hzero
    obtain ⟨j, hj, _⟩ := hcover _ hright
    obtain ⟨k, hk, _⟩ := hcover _ htop
    have neq (a : Fin 2) (h : (shape a).1 = n) := hfull ⟨a, h⟩
    have hij : i ≠ j := by
      rintro rfl
      exact neq i (two_corner_faces_imply_full_base (hshape i).1 (hshape i).2 _ _ (hin i)
        (Or.inl ⟨hi, hj⟩))
    have hjk : j ≠ k := by
      rintro rfl
      exact neq j (two_corner_faces_imply_full_base (hshape j).1 (hshape j).2 _ _ (hin j)
        (Or.inr (Or.inl ⟨hj, hk⟩)))
    have hki : k ≠ i := by
      rintro rfl
      exact neq k (two_corner_faces_imply_full_base (hshape k).1 (hshape k).2 _ _ (hin k)
        (Or.inr (Or.inr ⟨hk, hi⟩)))
    omega

/-- Every tile in a positive-side three-tile cover has a short base. -/
theorem three_tile_bases_short {n : ℕ}
    {shape : Fin 3 → Shape} {turn : Fin 3 → Fin 6} {shift : Fin 3 → Point}
    (hshape : ∀ j, 0 < (shape j).2 ∧ (shape j).2 < (shape j).1)
    (hin : ∀ j i, inBoard n (place (turn j) (shift j) (corners (shape j) i)))
    (hcover : ∀ p, BoardFace n p → ∃! j, covers (shape j) (turn j) (shift j) p)
    (j : Fin 3) : (shape j).1 < n := by
  have hle := tile_base_le_board (hshape j).2.le _ _ (hin j)
  by_contra! hc
  have hfull : (shape j).1 = n := by omega
  obtain ⟨_, _, hinside, hcovered⟩ := remove_full_tile hshape hin hcover j hfull
  have ht := (hshape j).2
  exact no_two_tile_cover (by omega) (fun k => hshape (j.succAbove k)) hinside hcovered

/-- A short three-tile cover indexed by its corner tiles. -/
structure ThreeCornerCover (n : ℕ) where
  shape : Fin 3 → Shape
  turn : Fin 3 → Fin 6
  shift : Fin 3 → Point
  shortShape : ∀ j, 0 < (shape j).2 ∧ (shape j).2 < (shape j).1 ∧ (shape j).1 < n
  inside : ∀ j i, inBoard n (place (turn j) (shift j) (corners (shape j) i))
  uniqueCover : ∀ p, BoardFace n p → ∃! j, covers (shape j) (turn j) (shift j) p
  origin : covers (shape 0) (turn 0) (shift 0) (1, 1)
  right : covers (shape 1) (turn 1) (shift 1) (3 * ((n : ℤ) - 1) + 1, 1)
  top : covers (shape 2) (turn 2) (shift 2) (1, 3 * ((n : ℤ) - 1) + 1)

namespace ThreeCornerCover

private def permutation : Fin 3 ≃ Fin 3 :=
  (Equiv.swap 0 1).trans (Equiv.swap 1 2)

private theorem rotate_face (n x y : ℤ) :
    rotateBoard (3 * n) (3 * x + 1, 3 * y + 1) =
      (3 * (n - x - y - 1) + 1, 3 * x + 1) := by
  simpa using rotateBoard_face_indices n x y 0

private def rotated {n : ℕ} (t : ThreeCornerCover n) : ThreeCornerCover n := by
  have he₀ : permutation 0 = 2 := by decide
  have he₁ : permutation 1 = 0 := by decide
  have he₂ : permutation 2 = 1 := by decide
  have hcover (p : Point) (hp : BoardFace n p) :
      ∃! j, covers (t.shape (permutation j)) (t.turn (permutation j)) (t.shift (permutation j)) p := by
    obtain ⟨j, hj, hu⟩ := t.uniqueCover p hp
    refine ⟨permutation.symm j, ?_, fun k hk => ?_⟩
    · simpa only [Equiv.apply_symm_apply] using hj
    · apply permutation.injective
      simpa only [Equiv.apply_symm_apply] using hu (permutation k) hk
  have hrot := rotate_indexed_tiling (fun j i => t.inside (permutation j) i) hcover
  refine ⟨t.shape ∘ permutation, fun j => t.turn (permutation j) + 2,
    fun j => rotateBoard n (t.shift (permutation j)), fun j => t.shortShape (permutation j),
    hrot.1, hrot.2, ?_, ?_, ?_⟩
  · have h := (board_rotation_preserves_coverage (n : ℤ) (t.shape 2) (t.turn 2) (t.shift 2)
      (3 * (0 : ℤ) + 1, 3 * ((n : ℤ) - 1) + 1)).mpr (by simpa using t.top)
    rw [rotate_face, show (n : ℤ) - 0 - ((n : ℤ) - 1) - 1 = 0 by omega] at h
    simpa [he₀] using h
  · have h := (board_rotation_preserves_coverage (n : ℤ) (t.shape 0) (t.turn 0) (t.shift 0)
      (3 * (0 : ℤ) + 1, 3 * (0 : ℤ) + 1)).mpr (by simpa using t.origin)
    rw [rotate_face, sub_zero, sub_zero] at h
    simpa [he₁] using h
  · have h := (board_rotation_preserves_coverage (n : ℤ) (t.shape 1) (t.turn 1) (t.shift 1)
      (3 * ((n : ℤ) - 1) + 1, 3 * (0 : ℤ) + 1)).mpr (by simpa using t.right)
    rw [rotate_face, show (n : ℤ) - ((n : ℤ) - 1) - 0 - 1 = 0 by omega] at h
    simpa [he₂] using h

private theorem no_two_bottom {n : ℕ} (t : ThreeCornerCover n) :
    ¬ (t.turn 0 = 0 ∧ t.turn 1 = 0) := by
  rintro ⟨h₀, h₁⟩
  obtain ⟨_, hs₀⟩ := (origin_face_placement (t.shortShape 0).1 (t.shortShape 0).2.1
    _ _ (t.inside 0) t.origin).resolve_right (by simp [h₀])
  obtain ⟨_, hs₁⟩ := (right_corner_placement (t.shortShape 1).1 (t.shortShape 1).2.1
    _ _ (t.inside 1) t.right).resolve_left (by simp [h₁])
  exact three_tiles_no_two_bottom_bases t.shortShape t.inside t.uniqueCover t.top h₀ h₁ hs₀ hs₁

/-- The long bases of the three corner pieces follow one of the two
cyclic orders around the board. -/
theorem cyclic_turns {n : ℕ} (t : ThreeCornerCover n) :
    (t.turn 0 = 0 ∧ t.turn 1 = 2 ∧ t.turn 2 = 4) ∨
      (t.turn 0 = 4 ∧ t.turn 1 = 0 ∧ t.turn 2 = 2) := by
  have e₀ : permutation 0 = 2 := by decide
  have e₁ : permutation 1 = 0 := by decide
  have e₂ : permutation 2 = 1 := by decide
  have hbottom := t.no_two_bottom
  have hleft : ¬ (t.turn 0 = 4 ∧ t.turn 2 = 4) := by
    rintro ⟨h₀, h₂⟩
    apply t.rotated.no_two_bottom
    constructor
    · simp only [rotated, e₀, h₂]
      decide
    · simp only [rotated, e₁, h₀]
      decide
  have hdiag : ¬ (t.turn 1 = 2 ∧ t.turn 2 = 2) := by
    rintro ⟨h₁, h₂⟩
    apply t.rotated.rotated.no_two_bottom
    constructor
    · simp only [rotated, e₀, e₂, h₁]
      decide
    · simp only [rotated, e₁, e₀, h₂]
      decide
  have h₀ : t.turn 0 = 0 ∨ t.turn 0 = 4 :=
    (origin_face_placement (t.shortShape 0).1 (t.shortShape 0).2.1 _ _ (t.inside 0)
      t.origin).imp And.left And.left
  have h₁ : t.turn 1 = 2 ∨ t.turn 1 = 0 :=
    (right_corner_placement (t.shortShape 1).1 (t.shortShape 1).2.1 _ _ (t.inside 1)
      t.right).imp (fun h => Fin.ext h.1) (fun h => Fin.ext h.1)
  have h₂ : t.turn 2 = 4 ∨ t.turn 2 = 2 :=
    (top_corner_placement (t.shortShape 2).1 (t.shortShape 2).2.1 _ _ (t.inside 2)
      t.top).imp (fun h => Fin.ext h.1) (fun h => Fin.ext h.1)
  tauto

theorem origin_bottom_exact {n b s : ℕ} (hs : 0 < s) (hb : s < b)
    (r : Fin 6) (shift : Point)
    (hi : ∀ i, inBoard n (place r shift (corners (b, s) i)))
    (hc : covers (b, s) r shift (1, 1)) (x : ℤ) (hx : 0 ≤ x) :
    covers (b, s) r shift (3 * x + 1, 1) ↔ x < (if r = 0 then b else s : ℕ) := by
  have h := origin_face_placement hs hb r shift hi hc
  have hregion :
      covers (b, s) r shift (3 * x + 1, 1) ↔ (tileFaceRegion (b, s) r shift 0).contains x 0 := by
    simpa using covers_iff_face_region hs hb r shift 0 x 0
  rw [hregion]
  obtain ⟨u, v⟩ := shift
  fin_cases r <;> norm_num [Fin.ext_iff] at h
  all_goals norm_num [tileFaceRegion, tileVertexRegion, IndexRegion.contains, Fin.ext_iff]
  all_goals omega

theorem right_bottom_exact {n b s : ℕ} (hs : 0 < s) (hb : s < b)
    (r : Fin 6) (shift : Point)
    (hi : ∀ i, inBoard n (place r shift (corners (b, s) i)))
    (hc : covers (b, s) r shift (3 * ((n : ℤ) - 1) + 1, 1)) (x : ℤ) (hx : x < n) :
    covers (b, s) r shift (3 * x + 1, 1) ↔ (n : ℤ) - (if r = 0 then b else s : ℕ) ≤ x := by
  have h := right_corner_placement hs hb r shift hi hc
  have hregion :
      covers (b, s) r shift (3 * x + 1, 1) ↔ (tileFaceRegion (b, s) r shift 0).contains x 0 := by
    simpa using covers_iff_face_region hs hb r shift 0 x 0
  rw [hregion]
  obtain ⟨u, v⟩ := shift
  fin_cases r <;> norm_num [Fin.ext_iff] at h
  all_goals norm_num [tileFaceRegion, tileVertexRegion, IndexRegion.contains, Fin.ext_iff]
  all_goals omega

/-- A prefix and a suffix covering the whole side exactly once have
lengths that sum to the board side. -/
theorem prefix_suffix_fill {n left right : ℕ} (hl : left < n) (hr : 0 < right)
    (hrn : right ≤ n)
    (side : ∀ (x : ℤ), 0 ≤ x → x < n →
      (x < left ∧ ¬ (n : ℤ) - right ≤ x) ∨
      ((n : ℤ) - right ≤ x ∧ ¬ x < left)) :
    left + right = n := by
  have hfirst := side left (by omega) (by omega)
  have hsecond := side ((n : ℤ) - right) (by omega) (by omega)
  omega

private theorem bottom_length {n : ℕ} (t : ThreeCornerCover n) :
    (if t.turn 0 = 0 then (t.shape 0).1 else (t.shape 0).2) +
      (if t.turn 1 = 0 then (t.shape 1).1 else (t.shape 1).2) = n := by
  let left := if t.turn 0 = 0 then (t.shape 0).1 else (t.shape 0).2
  let right := if t.turn 1 = 0 then (t.shape 1).1 else (t.shape 1).2
  have hl : left < n := by
    dsimp [left]
    split <;> have := t.shortShape 0 <;> omega
  have hr : right < n := by
    dsimp [right]
    split <;> have := t.shortShape 1 <;> omega
  have side (x : ℤ) (hx : 0 ≤ x) (hxn : x < n) :
      (x < left ∧ ¬ (n : ℤ) - right ≤ x) ∨
      ((n : ℤ) - right ≤ x ∧ ¬ x < left) := by
    have hp : BoardFace n (3 * x + 1, 1) :=
      boardFace_iff_index.mpr ⟨0, x, 0, hx, by omega, by simp; omega, by simp⟩
    have hc := t.uniqueCover _ hp
    simp [ExistsUnique, Fin.exists_fin_succ, Fin.forall_fin_succ] at hc
    have hleft := origin_bottom_exact (t.shortShape 0).1 (t.shortShape 0).2.1
      _ _ (t.inside 0) t.origin x hx
    have hright := right_bottom_exact (t.shortShape 1).1 (t.shortShape 1).2.1
      _ _ (t.inside 1) t.right x hxn
    have haway := top_corner_avoids_bottom_row (t.shortShape 2).1 (t.shortShape 2).2.1
      (t.shortShape 2).2.2 _ _ (t.inside 2) t.top x 0
    simp only [Fin.val_zero, Nat.cast_zero, add_zero, zero_add] at haway
    change _ ↔ x < left at hleft
    change _ ↔ (n : ℤ) - right ≤ x at hright
    tauto
  have hrpos : 0 < right := by
    dsimp [right]
    split <;> have := t.shortShape 1 <;> omega
  exact prefix_suffix_fill hl hrpos hr.le side

/-- The three board sides give one base-plus-leg equation each. -/
theorem cyclic_side_lengths {n : ℕ} (t : ThreeCornerCover n) :
    ((t.turn 0 = 0 ∧ t.turn 1 = 2 ∧ t.turn 2 = 4) ∧
      (t.shape 0).1 + (t.shape 1).2 = n ∧ (t.shape 2).1 + (t.shape 0).2 = n ∧
      (t.shape 1).1 + (t.shape 2).2 = n) ∨
    ((t.turn 0 = 4 ∧ t.turn 1 = 0 ∧ t.turn 2 = 2) ∧
      (t.shape 0).2 + (t.shape 1).1 = n ∧ (t.shape 2).2 + (t.shape 0).1 = n ∧
      (t.shape 1).2 + (t.shape 2).1 = n) := by
  have e₀ : permutation 0 = 2 := by decide
  have e₁ : permutation 1 = 0 := by decide
  have e₂ : permutation 2 = 1 := by decide
  have h₁ := t.bottom_length
  have h₂ := t.rotated.bottom_length
  have h₃ := t.rotated.rotated.bottom_length
  simp only [rotated, Function.comp_apply, e₀, e₁, e₂] at h₂ h₃
  rcases t.cyclic_turns with ⟨a, b, c⟩ | ⟨a, b, c⟩
  · exact Or.inl ⟨⟨a, b, c⟩, by simpa [a, b, c] using h₁,
      by simpa [a, b, c] using h₂, by simpa [a, b, c] using h₃⟩
  · exact Or.inr ⟨⟨a, b, c⟩, by simpa [a, b, c] using h₁,
      by simpa [a, b, c] using h₂, by simpa [a, b, c] using h₃⟩

/-- The central junction of three cyclic regions is forced. A strict
inequality in either direction leaves a face in one orientation uncovered. -/
theorem central_junction {n h k c : ℕ} (hh : 0 < h) (hhc : h < c) (hcn : c < n)
    (hcover : ∀ (d : Fin 2) (x y : ℤ), 0 ≤ x → 0 ≤ y →
      x + y ≤ (n : ℤ) - d.val - 1 →
      (x < h ∧ x + y ≤ (c : ℤ) - d.val - 1) ∨
      ((h : ℤ) ≤ x ∧ y < k) ∨
      ((k : ℤ) ≤ y ∧ (c : ℤ) - d.val ≤ x + y)) :
    c = h + k := by
  rcases lt_trichotomy c (h + k) with hlt | heq | hgt
  · have h := hcover 1 ((h : ℤ) - 1) ((c : ℤ) - h)
      (by omega) (by omega) (by norm_num; omega)
    norm_num at h
    omega
  · exact heq
  · have h := hcover 0 h k (by omega) (by omega) (by norm_num; omega)
    norm_num at h
    omega

private theorem face_zero_bounds {b s : ℕ} (hs : 0 < s) (hb : s < b)
    (u v x y : ℤ) (d : Fin 2)
    (hc : covers (b, s) 0 (u, v) (3 * x + d.val + 1, 3 * y + d.val + 1)) :
    u ≤ x ∧ y < v + s ∧ x + y ≤ u + v + b - d.val - 1 := by
  have h := (covers_iff_face_region hs hb 0 (u, v) d x y).mp hc
  exact ⟨h.1, by have hy := h.2.2.2.1; change y ≤ v + s - 1 at hy; omega, h.2.2.2.2.2⟩

private theorem face_two_bounds {b s : ℕ} (hs : 0 < s) (hb : s < b)
    (u v x y : ℤ) (d : Fin 2)
    (hc : covers (b, s) 2 (u, v) (3 * x + d.val + 1, 3 * y + d.val + 1)) :
    u - b ≤ x ∧ v ≤ y ∧ u + v - s - d.val ≤ x + y := by
  have h := (covers_iff_face_region hs hb 2 (u, v) d x y).mp hc
  exact ⟨h.1, h.2.2.1, h.2.2.2.2.1⟩

private theorem face_four_bounds {b s : ℕ} (hs : 0 < s) (hb : s < b)
    (u v x y : ℤ) (d : Fin 2)
    (hc : covers (b, s) 4 (u, v) (3 * x + d.val + 1, 3 * y + d.val + 1)) :
    v - b ≤ y ∧ x < u + s ∧ x + y ≤ u + v - d.val - 1 := by
  have h := (covers_iff_face_region hs hb 4 (u, v) d x y).mp hc
  exact ⟨h.2.2.1, by have hx := h.2.1; change x ≤ u + s - 1 at hx; omega, h.2.2.2.2.2⟩

/-- The legs of the three corner pieces sum to the side. The side
equations then express each base as a sum of two legs. -/
theorem leg_sum {n : ℕ} (t : ThreeCornerCover n) :
    (t.shape 0).2 + (t.shape 1).2 + (t.shape 2).2 = n := by
  have ho := origin_face_placement (t.shortShape 0).1 (t.shortShape 0).2.1
    _ _ (t.inside 0) t.origin
  have hr := right_corner_placement (t.shortShape 1).1 (t.shortShape 1).2.1
    _ _ (t.inside 1) t.right
  have hp := top_corner_placement (t.shortShape 2).1 (t.shortShape 2).2.1
    _ _ (t.inside 2) t.top
  have face (d : Fin 2) (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y)
      (hsum : x + y ≤ (n : ℤ) - d.val - 1) :
      ∃ j, covers (t.shape j) (t.turn j) (t.shift j)
        (3 * x + d.val + 1, 3 * y + d.val + 1) := by
    obtain ⟨j, hj, _⟩ := t.uniqueCover _ (boardFace_iff_index.mpr ⟨d, x, y, hx, hy, hsum, rfl⟩)
    exact ⟨j, hj⟩
  rcases t.cyclic_side_lengths with ⟨⟨a, b, c⟩, h₁, h₂, h₃⟩ | ⟨⟨a, b, c⟩, h₁, h₂, h₃⟩
  · obtain ⟨_, so⟩ := ho.resolve_right (by simp [a])
    obtain ⟨_, sr⟩ := hr.resolve_right (by simp [b])
    obtain ⟨_, st⟩ := hp.resolve_right (by simp [c])
    have hc : (t.shape 0).1 = (t.shape 0).2 + (t.shape 2).2 :=
      central_junction (t.shortShape 0).1 (t.shortShape 0).2.1 (t.shortShape 0).2.2 (by
        intro d x y hx hy hsum
        obtain ⟨j, hj⟩ := face d y x hy hx (by omega)
        fin_cases j
        · change covers (t.shape 0) (t.turn 0) (t.shift 0) _ at hj
          rw [a, so] at hj
          have hf := face_zero_bounds (t.shortShape 0).1 (t.shortShape 0).2.1 _ _ _ _ _ hj
          omega
        · change covers (t.shape 1) (t.turn 1) (t.shift 1) _ at hj
          rw [b, sr] at hj
          have hf := face_two_bounds (t.shortShape 1).1 (t.shortShape 1).2.1 _ _ _ _ _ hj
          omega
        · change covers (t.shape 2) (t.turn 2) (t.shift 2) _ at hj
          rw [c, st] at hj
          have hf := face_four_bounds (t.shortShape 2).1 (t.shortShape 2).2.1 _ _ _ _ _ hj
          omega)
    omega
  · obtain ⟨_, so⟩ := ho.resolve_left (by simp [a])
    obtain ⟨_, sr⟩ := hr.resolve_left (by simp [b])
    obtain ⟨_, st⟩ := hp.resolve_left (by simp [c])
    have hc : (t.shape 0).1 = (t.shape 0).2 + (t.shape 1).2 :=
      central_junction (t.shortShape 0).1 (t.shortShape 0).2.1 (t.shortShape 0).2.2 (by
        intro d x y hx hy hsum
        obtain ⟨j, hj⟩ := face d x y hx hy hsum
        fin_cases j
        · change covers (t.shape 0) (t.turn 0) (t.shift 0) _ at hj
          rw [a, so] at hj
          have hf := face_four_bounds (t.shortShape 0).1 (t.shortShape 0).2.1 _ _ _ _ _ hj
          omega
        · change covers (t.shape 1) (t.turn 1) (t.shift 1) _ at hj
          rw [b, sr] at hj
          have hf := face_zero_bounds (t.shortShape 1).1 (t.shortShape 1).2.1 _ _ _ _ _ hj
          omega
        · change covers (t.shape 2) (t.turn 2) (t.shift 2) _ at hj
          rw [c, st] at hj
          have hf := face_two_bounds (t.shortShape 2).1 (t.shortShape 2).2.1 _ _ _ _ _ hj
          omega)
    omega

/-- A short three-tile cover has the shapes of the three-leg construction. -/
theorem shape_family {n : ℕ} (t : ThreeCornerCover n) :
    ∃ h k l : ℕ, 0 < h ∧ 0 < k ∧ 0 < l ∧ n = h + k + l ∧
      Finset.univ.image t.shape = {(h + k, h), (k + l, k), (l + h, l)} := by
  let h := (t.shape 0).2
  let k := (t.shape 1).2
  let l := (t.shape 2).2
  have hsum : h + k + l = n := t.leg_sum
  have hmem (s : Shape) : s ∈ Finset.univ.image t.shape ↔
      s = t.shape 0 ∨ s = t.shape 1 ∨ s = t.shape 2 := by
    simp [Fin.exists_fin_succ, eq_comm]
  rcases t.cyclic_side_lengths with ⟨_, h₁, h₂, h₃⟩ | ⟨_, h₁, h₂, h₃⟩
  · have h₀ : t.shape 0 = (h + l, h) := Prod.ext (by dsimp [h, k, l] at *; omega) rfl
    have h₁' : t.shape 1 = (k + h, k) := Prod.ext (by dsimp [h, k, l] at *; omega) rfl
    have h₂' : t.shape 2 = (l + k, l) := Prod.ext (by dsimp [h, k, l] at *; omega) rfl
    refine ⟨h, l, k, (t.shortShape 0).1, (t.shortShape 2).1, (t.shortShape 1).1,
      by omega, ?_⟩
    ext s
    rw [hmem, h₀, h₁', h₂']
    simp; tauto
  · have h₀ : t.shape 0 = (h + k, h) := Prod.ext (by dsimp [h, k, l] at *; omega) rfl
    have h₁' : t.shape 1 = (k + l, k) := Prod.ext (by dsimp [h, k, l] at *; omega) rfl
    have h₂' : t.shape 2 = (l + h, l) := Prod.ext (by dsimp [h, k, l] at *; omega) rfl
    refine ⟨h, k, l, (t.shortShape 0).1, (t.shortShape 1).1, (t.shortShape 2).1,
      hsum.symm, ?_⟩
    ext s
    rw [hmem, h₀, h₁', h₂']
    simp

end ThreeCornerCover

/-- Every exact three-tile cover is a three-leg construction. -/
theorem any_three_tile_shape_family {n : ℕ} {shape : Fin 3 → Shape}
    {turn : Fin 3 → Fin 6} {shift : Fin 3 → Point}
    (hshape : ∀ j, 0 < (shape j).2 ∧ (shape j).2 < (shape j).1)
    (hin : ∀ j i, inBoard n (place (turn j) (shift j) (corners (shape j) i)))
    (hcover : ∀ p, BoardFace n p → ∃! j, covers (shape j) (turn j) (shift j) p) :
    ∃ h k l : ℕ, 0 < h ∧ 0 < k ∧ 0 < l ∧ n = h + k + l ∧
      Finset.univ.image shape = {(h + k, h), (k + l, k), (l + h, l)} := by
  classical
  have hshort a := three_tile_bases_short hshape hin hcover a
  have hn : 0 < n := Nat.zero_lt_of_lt (hshort 0)
  obtain ⟨hzero, hright, htop⟩ := board_corner_faces hn
  obtain ⟨i, hi, _⟩ := hcover _ hzero
  obtain ⟨j, hj, _⟩ := hcover _ hright
  obtain ⟨k, hk, _⟩ := hcover _ htop
  have htwo (a : Fin 3) := two_corner_faces_imply_full_base
    (hshape a).1 (hshape a).2 (turn a) (shift a) (hin a)
  have hij : i ≠ j := by
    rintro rfl
    exact (hshort i).ne (htwo i (Or.inl ⟨hi, hj⟩))
  have hjk : j ≠ k := by
    rintro rfl
    exact (hshort j).ne (htwo j (Or.inr (Or.inl ⟨hj, hk⟩)))
  have hki : k ≠ i := by
    rintro rfl
    exact (hshort k).ne (htwo k (Or.inr (Or.inr ⟨hk, hi⟩)))
  let reorder : Fin 3 → Fin 3 := ![i, j, k]
  have hreorder : Function.Injective reorder := by
    intro a b he
    fin_cases a <;> fin_cases b <;> norm_num [reorder] at he ⊢
    all_goals first
      | exact (hij he).elim
      | exact (hij he.symm).elim
      | exact (hjk he).elim
      | exact (hjk he.symm).elim
      | exact (hki he).elim
      | exact (hki he.symm).elim
  let e := Equiv.ofBijective reorder ((Fintype.bijective_iff_injective_and_card reorder).mpr
    ⟨hreorder, rfl⟩)
  have hc (p : Point) (hp : BoardFace n p) :
      ∃! a, covers (shape (e a)) (turn (e a)) (shift (e a)) p := by
    obtain ⟨a, ha, hu⟩ := hcover p hp
    refine ⟨e.symm a, ?_, fun b hb => ?_⟩
    · simpa only [Equiv.apply_symm_apply] using ha
    · apply e.injective
      simpa only [Equiv.apply_symm_apply] using hu (e b) hb
  let t : ThreeCornerCover n :=
    ⟨shape ∘ e, turn ∘ e, shift ∘ e, fun a => ⟨(hshape _).1, (hshape _).2, hshort _⟩,
      fun a b => hin (e a) b, hc, hi, hj, hk⟩
  obtain ⟨a, b, c, ha, hb, hc, hn', hfamily⟩ := t.shape_family
  refine ⟨a, b, c, ha, hb, hc, hn', ?_⟩
  rw [← hfamily]
  ext s
  simp only [Finset.mem_image, Finset.mem_univ, true_and, t, Function.comp_apply]
  exact ⟨fun ⟨a, ha⟩ => ⟨e.symm a, by simpa using ha⟩, fun ⟨a, ha⟩ => ⟨e a, ha⟩⟩

/-- A four-tile cover containing a full-side tile has the full-side
construction's shape set. -/
theorem full_side_shape_family {n : ℕ} {shape : Fin 4 → Shape}
    {turn : Fin 4 → Fin 6} {shift : Fin 4 → Point}
    (hshape : ∀ j, 0 < (shape j).2 ∧ (shape j).2 < (shape j).1)
    (hin : ∀ j i, inBoard n (place (turn j) (shift j) (corners (shape j) i)))
    (hcover : ∀ p, BoardFace n p → ∃! j, covers (shape j) (turn j) (shift j) p)
    (pivot : Fin 4) (hfull : (shape pivot).1 = n) :
    ∃ h k l t : ℕ, 0 < h ∧ 0 < k ∧ 0 < l ∧ 0 < t ∧ n = t + (h + k + l) ∧
      Finset.univ.image shape = {(n, t), (h + k, h), (k + l, k), (l + h, l)} := by
  obtain ⟨_, _, hi, hc⟩ := remove_full_tile hshape hin hcover pivot hfull
  obtain ⟨h, k, l, hh, hk, hl, hsum, hfamily⟩ :=
    any_three_tile_shape_family (fun j => hshape (pivot.succAbove j)) hi hc
  let t := (shape pivot).2
  have ht : 0 < t := (hshape pivot).1
  have htn : t < n := hfull ▸ (hshape pivot).2
  have htile : shape pivot = (n, t) := Prod.ext hfull rfl
  refine ⟨h, k, l, t, hh, hk, hl, ht, by omega, ?_⟩
  rw [← hfamily, ← htile]
  ext s
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    by_cases he : j = pivot
    · exact Or.inl (congrArg shape he)
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq he
      exact Or.inr ⟨k, rfl⟩
  · rintro (he | ⟨j, he⟩)
    · exact ⟨pivot, he.symm⟩
    · exact ⟨pivot.succAbove j, he⟩

end A389392

open OMA.S_oeis_a389392

namespace A389392

def upFace (x y : ℤ) : Point := (3 * x + 1, 3 * y + 1)

/-- A four-tile cover with short bases and the corner tiles indexed first. -/
structure CornerIndexedTiling (n : ℕ) where
  shape : Fin 4 → Shape
  turn : Fin 4 → Fin 6
  shift : Fin 4 → Point
  shortShape : ∀ j, 0 < (shape j).2 ∧ (shape j).2 < (shape j).1 ∧ (shape j).1 < n
  inside : ∀ j i, inBoard n (place (turn j) (shift j) (corners (shape j) i))
  uniqueCover : ∀ p, BoardFace n p → ∃! j, covers (shape j) (turn j) (shift j) p
  origin : covers (shape 0) (turn 0) (shift 0) (upFace 0 0)
  right : covers (shape 1) (turn 1) (shift 1) (upFace ((n : ℤ) - 1) 0)
  top : covers (shape 2) (turn 2) (shift 2) (upFace 0 ((n : ℤ) - 1))

private def cornerFace (n : ℕ) (j : Fin 3) : Point :=
  if j.val = 0 then upFace 0 0 else
    if j.val = 1 then upFace ((n : ℤ) - 1) 0 else upFace 0 ((n : ℤ) - 1)

private theorem cornerFace_inBoard {n : ℕ} (hn : 0 < n) (j : Fin 3) :
    BoardFace n (cornerFace n j) := by
  fin_cases j
  · exact boardFace_iff_index.mpr ⟨0, 0, 0, by omega, by omega, by simp; omega, rfl⟩
  · exact boardFace_iff_index.mpr ⟨0, (n : ℤ) - 1, 0, by omega, by omega, by simp, by norm_num [cornerFace, upFace]⟩
  · exact boardFace_iff_index.mpr ⟨0, 0, (n : ℤ) - 1, by omega, by omega, by simp, by norm_num [cornerFace, upFace]⟩

/-- Every indexed four-tile cover with short bases admits a reindexing
that places the three corner tiles first. -/
theorem corner_reindex {n : ℕ} {shape : Fin 4 → Shape}
    {turn : Fin 4 → Fin 6} {shift : Fin 4 → Point}
    (hshape : ∀ j, 0 < (shape j).2 ∧ (shape j).2 < (shape j).1 ∧ (shape j).1 < n)
    (hin : ∀ j i, inBoard n (place (turn j) (shift j) (corners (shape j) i)))
    (hcover : ∀ p, BoardFace n p → ∃! j, covers (shape j) (turn j) (shift j) p) :
    ∃ (e : Fin 4 ≃ Fin 4) (t : CornerIndexedTiling n),
      t.shape = shape ∘ e ∧ t.turn = turn ∘ e ∧ t.shift = shift ∘ e := by
  classical
  have hn : 0 < n := by have := (hshape 0).2.2; omega
  let choice (i : Fin 3) := Classical.choose (hcover _ (cornerFace_inBoard hn i))
  have hchoice (i : Fin 3) : covers (shape (choice i)) (turn (choice i))
      (shift (choice i)) (cornerFace n i) :=
    (Classical.choose_spec (hcover _ (cornerFace_inBoard hn i))).1
  have hinj : Function.Injective choice := by
    intro i j he
    by_contra hne
    have hi := hchoice i
    have hj := hchoice j
    rw [← he] at hj
    let a := choice i
    change covers (shape a) (turn a) (shift a) (cornerFace n i) at hi
    change covers (shape a) (turn a) (shift a) (cornerFace n j) at hj
    have hpair :
        let A := covers (shape a) (turn a) (shift a) (1, 1)
        let B := covers (shape a) (turn a) (shift a) (3 * ((n : ℤ) - 1) + 1, 1)
        let C := covers (shape a) (turn a) (shift a) (1, 3 * ((n : ℤ) - 1) + 1)
        (A ∧ B) ∨ (B ∧ C) ∨ (C ∧ A) := by
      dsimp only
      fin_cases i <;> fin_cases j
      all_goals try contradiction
      all_goals norm_num [cornerFace, upFace] at hi hj
      all_goals tauto
    exact (hshape a).2.2.ne
      (two_corner_faces_imply_full_base (hshape a).1 (hshape a).2.1 _ _ (hin a) hpair)
  have hcard : (Finset.univ.image choice).card < (Finset.univ : Finset (Fin 4)).card := by
    rw [Finset.card_image_of_injective _ hinj]
    decide
  obtain ⟨last, _, hlast⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have hrest (i : Fin 3) : choice i ≠ last := by
    intro he
    exact hlast (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, he⟩)
  let reorder := Fin.snoc (α := fun _ => Fin 4) choice last
  have hreorder : Function.Injective reorder := by
    intro i j he
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · rfl
    · change Fin.snoc (α := fun _ => Fin 4) choice last (Fin.last 3) =
        Fin.snoc (α := fun _ => Fin 4) choice last (Fin.castSucc _) at he
      rw [Fin.snoc_last, Fin.snoc_castSucc] at he
      exact (hrest _ he.symm).elim
    · change Fin.snoc (α := fun _ => Fin 4) choice last (Fin.castSucc _) =
        Fin.snoc (α := fun _ => Fin 4) choice last (Fin.last 3) at he
      rw [Fin.snoc_castSucc, Fin.snoc_last] at he
      exact (hrest _ he).elim
    · exact congrArg Fin.castSucc (hinj (by simpa [reorder] using he))
  let e := Equiv.ofBijective reorder ((Fintype.bijective_iff_injective_and_card reorder).mpr
    ⟨hreorder, rfl⟩)
  have hc (p : Point) (hp : BoardFace n p) :
      ∃! j, covers (shape (e j)) (turn (e j)) (shift (e j)) p := by
    obtain ⟨j, hj, hu⟩ := hcover p hp
    refine ⟨e.symm j, ?_, fun k hk => ?_⟩
    · simpa only [Equiv.apply_symm_apply] using hj
    · apply e.injective
      simpa only [Equiv.apply_symm_apply] using hu (e k) hk
  let t : CornerIndexedTiling n :=
    ⟨shape ∘ e, turn ∘ e, shift ∘ e, fun j => hshape (e j), fun j i => hin (e j) i,
      hc, hchoice 0, hchoice 1, hchoice 2⟩
  exact ⟨e, t, rfl, rfl, rfl⟩

/-- A shape-set tiling can be indexed by its cardinality. -/
theorem shape_set_indexed {n count : ℕ} {shapes : Finset Shape}
    (hcard : shapes.card = count) (htile : tiles n shapes) :
    ∃ (shape : Fin count → Shape) (turn : Fin count → Fin 6) (shift : Fin count → Point),
      Finset.univ.image shape = shapes ∧
      (∀ j i, inBoard n (place (turn j) (shift j) (corners (shape j) i))) ∧
      ∀ p, BoardFace n p → ∃! j, covers (shape j) (turn j) (shift j) p := by
  classical
  obtain ⟨turn, shift, hin, hcover⟩ := htile
  let label : Fin count ≃ shapes :=
    (Fintype.equivFinOfCardEq (by simpa using hcard)).symm
  let shape (j : Fin count) := (label j).val
  refine ⟨shape, turn ∘ label, shift ∘ label, ?_, fun j i => hin (label j) i, ?_⟩
  · ext s
    rw [Finset.mem_image]
    constructor
    · rintro ⟨j, _, rfl⟩
      exact (label j).property
    · intro hs
      exact ⟨label.symm ⟨s, hs⟩, Finset.mem_univ _, by simp [shape]⟩
  · intro p hp
    obtain ⟨s, hs, hu⟩ := hcover p hp
    refine ⟨label.symm s, ?_, fun j hj => label.injective ?_⟩
    · simpa only [shape, Function.comp_apply, Equiv.apply_symm_apply] using hs
    · simpa only [Equiv.apply_symm_apply] using hu (label j) hj

/-- The statement's short-base shape-set tilings admit a corner indexing. -/
theorem short_shape_set_corner_indexed {n : ℕ} {shapes : Finset Shape}
    (hcard : shapes.card = 4)
    (hshape : ∀ s ∈ shapes, 0 < s.2 ∧ s.2 < s.1 ∧ s.1 < n)
    (htile : tiles n shapes) :
    ∃ t : CornerIndexedTiling n, Finset.univ.image t.shape = shapes := by
  classical
  obtain ⟨shape, turn, shift, himage, hin, hon⟩ := shape_set_indexed hcard htile
  have hbound (j : Fin 4) : 0 < (shape j).2 ∧ (shape j).2 < (shape j).1 ∧ (shape j).1 < n := by
    apply hshape
    rw [← himage]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  obtain ⟨e, t, ht, _, _⟩ := corner_reindex hbound hin hon
  refine ⟨t, ?_⟩
  rw [ht, ← himage]
  ext s
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
  exact ⟨fun ⟨j, hj⟩ => ⟨e j, hj⟩, fun ⟨j, hj⟩ => ⟨e.symm j, by simpa using hj⟩⟩

namespace CornerIndexedTiling

def bottom {n : ℕ} (t : CornerIndexedTiling n) : Prop :=
  ∃ x, covers (t.shape 3) (t.turn 3) (t.shift 3) (upFace x 0)

def left {n : ℕ} (t : CornerIndexedTiling n) : Prop :=
  ∃ y, covers (t.shape 3) (t.turn 3) (t.shift 3) (upFace 0 y)

def diagonal {n : ℕ} (t : CornerIndexedTiling n) : Prop :=
  ∃ x y : ℤ, x + y = (n : ℤ) - 1 ∧
    covers (t.shape 3) (t.turn 3) (t.shift 3) (upFace x y)

private def cornerPermutation : Fin 4 ≃ Fin 4 :=
  (Equiv.swap 0 1).trans (Equiv.swap 1 2)

private theorem rotate_upFace (n x y : ℤ) :
    rotateBoard (3 * n) (upFace x y) = upFace (n - x - y - 1) x := by
  simpa [upFace] using rotateBoard_face_indices n x y 0

def rotate {n : ℕ} (t : CornerIndexedTiling n) : CornerIndexedTiling n := by
  let e := cornerPermutation
  have inside (j i) : inBoard n (place (t.turn (e j)) (t.shift (e j)) (corners (t.shape (e j)) i)) :=
    t.inside _ _
  have uniqueCover (p : Point) (hp : BoardFace n p) :
      ∃! j, covers (t.shape (e j)) (t.turn (e j)) (t.shift (e j)) p := by
    obtain ⟨j, hj, hu⟩ := t.uniqueCover p hp
    refine ⟨e.symm j, ?_, fun k hk => ?_⟩
    · simpa only [Equiv.apply_symm_apply] using hj
    · apply e.injective
      simpa only [Equiv.apply_symm_apply] using hu (e k) hk
  have hrot := rotate_indexed_tiling inside uniqueCover
  have e₀ : e 0 = 2 := by decide
  have e₁ : e 1 = 0 := by decide
  have e₂ : e 2 = 1 := by decide
  refine ⟨t.shape ∘ e, fun j => t.turn (e j) + 2, fun j => rotateBoard n (t.shift (e j)),
    fun j => t.shortShape (e j), hrot.1, hrot.2, ?_, ?_, ?_⟩
  · have h := (board_rotation_preserves_coverage (n : ℤ)
      (t.shape 2) (t.turn 2) (t.shift 2) (upFace 0 ((n : ℤ) - 1))).mpr t.top
    rw [rotate_upFace, show (n : ℤ) - 0 - ((n : ℤ) - 1) - 1 = 0 by omega] at h
    simpa only [Function.comp_apply, e₀] using h
  · have h := (board_rotation_preserves_coverage (n : ℤ)
      (t.shape 0) (t.turn 0) (t.shift 0) (upFace 0 0)).mpr t.origin
    rw [rotate_upFace, sub_zero, sub_zero] at h
    simpa only [Function.comp_apply, e₁] using h
  · have h := (board_rotation_preserves_coverage (n : ℤ)
      (t.shape 1) (t.turn 1) (t.shift 1) (upFace ((n : ℤ) - 1) 0)).mpr t.right
    rw [rotate_upFace, show (n : ℤ) - ((n : ℤ) - 1) - 0 - 1 = 0 by omega] at h
    simpa only [Function.comp_apply, e₂] using h

/-- Rotation adds two turns and cyclically reindexes the three corner tiles. -/
theorem rotated_corner_turns {n : ℕ} (t : CornerIndexedTiling n) :
    t.rotate.turn 0 = t.turn 2 + 2 ∧
    t.rotate.turn 1 = t.turn 0 + 2 ∧
    t.rotate.turn 2 = t.turn 1 + 2 := by
  have e₀ : cornerPermutation 0 = 2 := by decide
  have e₁ : cornerPermutation 1 = 0 := by decide
  have e₂ : cornerPermutation 2 = 1 := by decide
  simp [rotate, e₀, e₁, e₂]

theorem rotated_corner_shapes {n : ℕ} (t : CornerIndexedTiling n) :
    t.rotate.shape 0 = t.shape 2 ∧ t.rotate.shape 1 = t.shape 0 ∧
    t.rotate.shape 2 = t.shape 1 := by
  have e₀ : cornerPermutation 0 = 2 := by decide
  have e₁ : cornerPermutation 1 = 0 := by decide
  have e₂ : cornerPermutation 2 = 1 := by decide
  simp [rotate, e₀, e₁, e₂]

theorem rotate_fourth_data {n : ℕ} (t : CornerIndexedTiling n) :
    t.rotate.shape 3 = t.shape 3 ∧
    t.rotate.turn 3 = t.turn 3 + 2 ∧
    t.rotate.shift 3 = rotateBoard n (t.shift 3) := by
  have e₃ : cornerPermutation 3 = 3 := by decide
  simp [rotate, e₃]

private theorem rotated_fourth {n : ℕ} (t : CornerIndexedTiling n) (x y : ℤ) :
    covers (t.rotate.shape 3) (t.rotate.turn 3) (t.rotate.shift 3)
      (upFace ((n : ℤ) - x - y - 1) x) ↔
    covers (t.shape 3) (t.turn 3) (t.shift 3) (upFace x y) := by
  have e₃ : cornerPermutation 3 = 3 := by decide
  simpa only [rotate, Function.comp_apply, e₃, rotate_upFace] using
    board_rotation_preserves_coverage (n : ℤ) (t.shape 3) (t.turn 3) (t.shift 3) (upFace x y)

private theorem left_to_bottom {n : ℕ} {t : CornerIndexedTiling n} (h : t.left) :
    t.rotate.bottom := by
  obtain ⟨y, hy⟩ := h
  exact ⟨(n : ℤ) - 0 - y - 1, (t.rotated_fourth 0 y).mpr hy⟩

private theorem bottom_to_diagonal {n : ℕ} {t : CornerIndexedTiling n} (h : t.bottom) :
    t.rotate.diagonal := by
  obtain ⟨x, hx⟩ := h
  exact ⟨(n : ℤ) - x - 0 - 1, x, by omega, (t.rotated_fourth x 0).mpr hx⟩

private theorem diagonal_to_left {n : ℕ} {t : CornerIndexedTiling n} (h : t.diagonal) :
    t.rotate.left := by
  obtain ⟨x, y, he, hc⟩ := h
  exact ⟨x, by simpa only [show (n : ℤ) - x - y - 1 = 0 by omega] using
    (t.rotated_fourth x y).mpr hc⟩

private theorem no_bottom_left {n : ℕ} (t : CornerIndexedTiling n) : ¬ (t.bottom ∧ t.left) := by
  have h₀ := t.origin
  have h₁ := t.right
  have h₂ := t.top
  simp only [upFace, mul_zero, zero_add] at h₀ h₁ h₂
  exact indexed_no_two_origin_sides t.shortShape t.inside t.uniqueCover h₀ h₁ h₂

/-- When the three corner tiles are distinct, the fourth can meet at
most one of the three sides. -/
theorem fourth_meets_at_most_one_side {n : ℕ} (t : CornerIndexedTiling n) :
    ¬ (t.bottom ∧ t.left) ∧ ¬ (t.left ∧ t.diagonal) ∧ ¬ (t.diagonal ∧ t.bottom) := by
  refine ⟨t.no_bottom_left, ?_, ?_⟩
  · rintro ⟨hl, hd⟩
    exact t.rotate.no_bottom_left ⟨left_to_bottom hl, diagonal_to_left hd⟩
  · rintro ⟨hd, hb⟩
    exact t.rotate.rotate.no_bottom_left
      ⟨left_to_bottom (diagonal_to_left hd), diagonal_to_left (bottom_to_diagonal hb)⟩

theorem rotate_bottom_iff_left {n : ℕ} (t : CornerIndexedTiling n) :
    t.rotate.bottom ↔ t.left := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨(n : ℤ) - x - 1, (t.rotated_fourth 0 _).mp ?_⟩
    simpa only [show (n : ℤ) - 0 - ((n : ℤ) - x - 1) - 1 = x by omega] using hx
  · exact left_to_bottom

theorem rotate_left_iff_diagonal {n : ℕ} (t : CornerIndexedTiling n) :
    t.rotate.left ↔ t.diagonal := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, (n : ℤ) - x - 1, by omega, (t.rotated_fourth x _).mp ?_⟩
    simpa only [show (n : ℤ) - x - ((n : ℤ) - x - 1) - 1 = 0 by omega] using hx
  · exact diagonal_to_left

/-- If the fourth tile has no upward face on the bottom side, the
incident corner pieces account for the entire side length. -/
theorem bottom_length_of_no_fourth {n : ℕ} (t : CornerIndexedTiling n) (hfourth : ¬ t.bottom) :
    (if t.turn 0 = 0 then (t.shape 0).1 else (t.shape 0).2) +
      (if t.turn 1 = 0 then (t.shape 1).1 else (t.shape 1).2) = n := by
  let left := if t.turn 0 = 0 then (t.shape 0).1 else (t.shape 0).2
  let right := if t.turn 1 = 0 then (t.shape 1).1 else (t.shape 1).2
  have hl : left < n := by
    dsimp [left]
    split <;> have := t.shortShape 0 <;> omega
  have hr : 0 < right ∧ right ≤ n := by
    dsimp [right]
    split <;> have := t.shortShape 1 <;> omega
  apply ThreeCornerCover.prefix_suffix_fill hl hr.1 hr.2
  intro x hx hxn
  have hp : BoardFace n (3 * x + 1, 1) :=
    boardFace_iff_index.mpr ⟨0, x, 0, hx, by omega, by simp; omega, by simp⟩
  have hc := t.uniqueCover _ hp
  simp [ExistsUnique, Fin.exists_fin_succ, Fin.forall_fin_succ] at hc
  have hleft := ThreeCornerCover.origin_bottom_exact (t.shortShape 0).1 (t.shortShape 0).2.1
    _ _ (t.inside 0) (by simpa [upFace] using t.origin) x hx
  have hright := ThreeCornerCover.right_bottom_exact (t.shortShape 1).1 (t.shortShape 1).2.1
    _ _ (t.inside 1) (by simpa [upFace] using t.right) x hxn
  have htop := (corner_tile_avoids_opposite_side (t.shortShape 2).1 (t.shortShape 2).2.1
    (t.shortShape 2).2.2 _ _ (t.inside 2) x 0).2.2 (by simpa [upFace] using t.top)
  have hnone : ¬ covers (t.shape 3) (t.turn 3) (t.shift 3) (3 * x + 1, 1) := by
    intro h
    exact hfourth ⟨x, by simpa [upFace] using h⟩
  simp only [mul_zero, zero_add] at htop
  change _ ↔ x < left at hleft
  change _ ↔ (n : ℤ) - right ≤ x at hright
  tauto

/-- If the fourth tile meets no side, the three pairs of corner
pieces account for all three side lengths. -/
theorem side_lengths_of_interior_fourth {n : ℕ} (t : CornerIndexedTiling n)
    (hb : ¬ t.bottom) (hl : ¬ t.left) (hd : ¬ t.diagonal) :
    ((if t.turn 0 = 0 then (t.shape 0).1 else (t.shape 0).2) +
      (if t.turn 1 = 0 then (t.shape 1).1 else (t.shape 1).2) = n) ∧
    ((if t.turn 2 + 2 = 0 then (t.shape 2).1 else (t.shape 2).2) +
      (if t.turn 0 + 2 = 0 then (t.shape 0).1 else (t.shape 0).2) = n) ∧
    ((if t.turn 1 + 2 + 2 = 0 then (t.shape 1).1 else (t.shape 1).2) +
      (if t.turn 2 + 2 + 2 = 0 then (t.shape 2).1 else (t.shape 2).2) = n) := by
  have e₀ : cornerPermutation 0 = 2 := by decide
  have e₁ : cornerPermutation 1 = 0 := by decide
  have e₂ : cornerPermutation 2 = 1 := by decide
  have hleft : ¬ t.rotate.bottom := fun h => hl ((t.rotate_bottom_iff_left).mp h)
  have hdiag : ¬ t.rotate.rotate.bottom :=
    fun h => hd ((t.rotate_left_iff_diagonal).mp ((t.rotate.rotate_bottom_iff_left).mp h))
  refine ⟨t.bottom_length_of_no_fourth hb, ?_, ?_⟩
  · simpa only [rotate, Function.comp_apply, e₀, e₁] using t.rotate.bottom_length_of_no_fourth hleft
  · simpa only [rotate, Function.comp_apply, e₀, e₁, e₂] using
      t.rotate.rotate.bottom_length_of_no_fourth hdiag

end CornerIndexedTiling
end A389392

open OMA.S_oeis_a389392

namespace A389392

/-- A lattice face covered by a contained trapezoid belongs to the board. -/
theorem covered_index_in_board {n b s : ℕ} (hs : 0 < s) (hb : s < b)
    (turn : Fin 6) (shift : Point)
    (hin : ∀ i, inBoard n (place turn shift (corners (b, s) i)))
    (d : Fin 2) (x y : ℤ)
    (hc : covers (b, s) turn shift (3 * x + d.val + 1, 3 * y + d.val + 1)) :
    BoardFace n (3 * x + d.val + 1, 3 * y + d.val + 1) := by
  have hv := (tile_vertices_inBoard_iff hb.le turn shift).mp hin
  have hf := (covers_iff_face_region hs hb turn shift d x y).mp hc
  unfold IndexRegion.contains tileFaceRegion at hf
  dsimp only at hv hf
  exact boardFace_iff_index.mpr ⟨d, x, y, by omega, by omega, by omega, rfl⟩

/-- The portion left uncovered by the three cyclic regions is one
of two oppositely oriented triangles, according to the diagonal cut. -/
theorem cyclic_uncovered_regions (h k c : ℤ) (d : Fin 2) (x y : ℤ) :
    (¬ ((x < h ∧ x + y ≤ c - d.val - 1) ∨
      (h ≤ x ∧ y < k) ∨ (k ≤ y ∧ c - d.val ≤ x + y))) ↔
      (h ≤ x ∧ k ≤ y ∧ x + y ≤ c - d.val - 1) ∨
      (x < h ∧ y < k ∧ c - d.val ≤ x + y) := by
  omega

/-- Above the center threshold, translation identifies the gap with
the board faces of a smaller upright triangle. -/
theorem upright_gap_as_board {h k c : ℤ} (hcut : h + k ≤ c)
    (d : Fin 2) (x y : ℤ) :
    (¬ ((x < h ∧ x + y ≤ c - d.val - 1) ∨
      (h ≤ x ∧ y < k) ∨ (k ≤ y ∧ c - d.val ≤ x + y))) ↔
      (boardIndexRegion (c - h - k).toNat d).contains (x - h) (y - k) := by
  rw [cyclic_uncovered_regions, boardIndexRegion_contains]
  have hs : 0 ≤ c - h - k := by omega
  rw [Int.toNat_of_nonneg hs]
  omega

def oppositeFaceOrientation (d : Fin 2) : Fin 2 := ⟨1 - d.val, by omega⟩

/-- Below the center threshold, central reflection and an orientation
swap identify the gap with a smaller upright board. -/
theorem inverted_gap_as_board {h k c : ℤ} (hcut : c ≤ h + k)
    (d : Fin 2) (x y : ℤ) :
    (¬ ((x < h ∧ x + y ≤ c - d.val - 1) ∨
      (h ≤ x ∧ y < k) ∨ (k ≤ y ∧ c - d.val ≤ x + y))) ↔
      (boardIndexRegion (h + k - c).toNat (oppositeFaceOrientation d)).contains
        (h - x - 1) (k - y - 1) := by
  rw [cyclic_uncovered_regions, boardIndexRegion_contains]
  have hs : 0 ≤ h + k - c := by omega
  rw [Int.toNat_of_nonneg hs]
  fin_cases d <;> norm_num [oppositeFaceOrientation] <;> omega

/-- Each board-containment bound is witnessed by an actual tile face.
Both orientations are needed at the extremal rows. -/
theorem vertex_bounds_have_face_witnesses {b s : ℕ} (hs : 0 < s) (hb : s < b)
    (turn : Fin 6) (shift : Point) :
    let r := tileVertexRegion (b, s) turn shift
    (∃ (d : Fin 2) (y : ℤ), (tileFaceRegion (b, s) turn shift d).contains r.lx y) ∧
    (∃ (d : Fin 2) (x : ℤ), (tileFaceRegion (b, s) turn shift d).contains x r.ly) ∧
    (∃ (d : Fin 2) (x y : ℤ), (tileFaceRegion (b, s) turn shift d).contains x y ∧
      x + y = r.usum - d.val - 1) := by
  let u := shift.1
  let v := shift.2
  fin_cases turn
  · refine ⟨⟨0, v, ?_⟩, ⟨0, u, ?_⟩, ⟨0, u + b - 1, v, ?_, ?_⟩⟩
    all_goals norm_num [u, v, tileVertexRegion, tileFaceRegion, IndexRegion.contains]
    all_goals omega
  · refine ⟨⟨0, v + s, ?_⟩, ⟨1, u - 1, ?_⟩, ⟨1, u - 1, v + b - 1, ?_, ?_⟩⟩
    all_goals norm_num [u, v, tileVertexRegion, tileFaceRegion, IndexRegion.contains]
    all_goals omega
  · refine ⟨⟨0, v + b - s, ?_⟩, ⟨0, u - s, ?_⟩, ⟨0, u - 1, v, ?_, ?_⟩⟩
    all_goals norm_num [u, v, tileVertexRegion, tileFaceRegion, IndexRegion.contains]
    all_goals omega
  · refine ⟨⟨1, v - 1, ?_⟩, ⟨0, u - b + s, ?_⟩, ⟨1, u - 1, v - 1, ?_, ?_⟩⟩
    all_goals norm_num [u, v, tileVertexRegion, tileFaceRegion, IndexRegion.contains]
    all_goals omega
  · refine ⟨⟨0, v - b, ?_⟩, ⟨0, u, ?_⟩, ⟨0, u, v - 1, ?_, ?_⟩⟩
    all_goals norm_num [u, v, tileVertexRegion, tileFaceRegion, IndexRegion.contains]
    all_goals omega
  · refine ⟨⟨1, v - 1, ?_⟩, ⟨1, u + b - 1, ?_⟩, ⟨0, u + s, v - 1, ?_, ?_⟩⟩
    all_goals norm_num [u, v, tileVertexRegion, tileFaceRegion, IndexRegion.contains]
    all_goals omega

/-- A tile all of whose faces lie in the board also has all vertices
in the board. -/
theorem face_containment_implies_vertices {n b s : ℕ} (hs : 0 < s) (hb : s < b)
    (turn : Fin 6) (shift : Point)
    (h : ∀ (d : Fin 2) (x y : ℤ), (tileFaceRegion (b, s) turn shift d).contains x y →
      (boardIndexRegion n d).contains x y) :
    ∀ i, inBoard n (place turn shift (corners (b, s) i)) := by
  obtain ⟨⟨d₁, y₁, h₁⟩, ⟨d₂, x₂, h₂⟩, ⟨d₃, x₃, y₃, h₃, he⟩⟩ :=
    vertex_bounds_have_face_witnesses hs hb turn shift
  apply (tile_vertices_inBoard_iff hb.le turn shift).mpr
  have hx := (boardIndexRegion_contains _ _ _ _).mp (h d₁ _ _ h₁)
  have hy := (boardIndexRegion_contains _ _ _ _).mp (h d₂ _ _ h₂)
  have hz := (boardIndexRegion_contains _ _ _ _).mp (h d₃ _ _ h₃)
  exact ⟨hx.1, hy.2.1, by omega⟩

/-- A trapezoid cannot have exactly the faces of a positive triangle,
even if containment was only stated in terms of faces. -/
theorem no_tile_has_triangle_faces {n b s : ℕ} (hn : 0 < n) (hs : 0 < s) (hb : s < b)
    (turn : Fin 6) (shift : Point)
    (h : ∀ (d : Fin 2) (x y : ℤ),
      (tileFaceRegion (b, s) turn shift d).contains x y ↔
      (boardIndexRegion n d).contains x y) : False := by
  have hin := face_containment_implies_vertices hs hb turn shift (fun d x y => (h d x y).mp)
  have owns (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hsum : x + y ≤ (n : ℤ) - 1) :
      covers (b, s) turn shift (3 * x + 1, 3 * y + 1) := by
    have hi := (boardIndexRegion_contains n 0 x y).mpr ⟨hx, hy, by simpa using hsum⟩
    simpa using (covers_iff_face_region hs hb turn shift 0 x y).mpr ((h 0 x y).mpr hi)
  apply tile_cannot_cover_three_corners hs hb turn shift hin
  · simpa using owns 0 0 (by omega) (by omega) (by omega)
  · simpa using owns ((n : ℤ) - 1) 0 (by omega) (by omega) (by omega)
  · simpa using owns 0 ((n : ℤ) - 1) (by omega) (by omega) (by omega)

private theorem translate_face_region (shape : Shape) (turn : Fin 6) (shift : Point)
    (d : Fin 2) (x y h k : ℤ) :
    (tileFaceRegion shape turn shift d).contains x y ↔
      (tileFaceRegion shape turn (shift.1 - h, shift.2 - k) d).contains (x - h) (y - k) := by
  fin_cases turn <;>
    norm_num [tileFaceRegion, tileVertexRegion, IndexRegion.contains] <;> omega

/-- A nonempty upright gap between the three cyclic regions cannot
be filled exactly by one trapezoid. -/
theorem upright_cyclic_gap_not_tile {b s : ℕ} (hs : 0 < s) (hb : s < b)
    (turn : Fin 6) (shift : Point) {h k c : ℤ} (hgap : h + k < c)
    (he : ∀ (d : Fin 2) (x y : ℤ),
      (tileFaceRegion (b, s) turn shift d).contains x y ↔
      ¬ ((x < h ∧ x + y ≤ c - d.val - 1) ∨
        (h ≤ x ∧ y < k) ∨ (k ≤ y ∧ c - d.val ≤ x + y))) : False := by
  apply no_tile_has_triangle_faces (n := (c - h - k).toNat) (by omega) hs hb
    turn (shift.1 - h, shift.2 - k)
  intro d x y
  have ht := translate_face_region (b, s) turn shift d (x + h) (y + k) h k
  have hboard := upright_gap_as_board hgap.le d (x + h) (y + k)
  simpa only [add_sub_cancel_right] using ht.symm.trans ((he d _ _).trans hboard)

private theorem invert_face_region (shape : Shape) (turn : Fin 6) (shift : Point)
    (d : Fin 2) (x y h k : ℤ) :
    (tileFaceRegion shape turn shift d).contains x y ↔
      (tileFaceRegion shape (turn + 3) (h - shift.1, k - shift.2)
        (oppositeFaceOrientation d)).contains (h - x - 1) (k - y - 1) := by
  fin_cases turn <;> fin_cases d <;>
    norm_num [tileFaceRegion, tileVertexRegion, IndexRegion.contains,
      oppositeFaceOrientation, Fin.add_def, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.vecHead, Matrix.vecTail] <;> omega

/-- A nonempty inverted gap between the three cyclic regions cannot
be filled exactly by one trapezoid. -/
theorem inverted_cyclic_gap_not_tile {b s : ℕ} (hs : 0 < s) (hb : s < b)
    (turn : Fin 6) (shift : Point) {h k c : ℤ} (hgap : c < h + k)
    (he : ∀ (d : Fin 2) (x y : ℤ),
      (tileFaceRegion (b, s) turn shift d).contains x y ↔
      ¬ ((x < h ∧ x + y ≤ c - d.val - 1) ∨
        (h ≤ x ∧ y < k) ∨ (k ≤ y ∧ c - d.val ≤ x + y))) : False := by
  apply no_tile_has_triangle_faces (n := (h + k - c).toNat) (by omega) hs hb
    (turn + 3) (h - shift.1, k - shift.2)
  intro d x y
  let e := oppositeFaceOrientation d
  have he' : oppositeFaceOrientation e = d := by fin_cases d <;> decide
  have hx : h - (h - x - 1) - 1 = x := by omega
  have hy : k - (k - y - 1) - 1 = y := by omega
  have ht := invert_face_region (b, s) turn shift e (h - x - 1) (k - y - 1) h k
  have hboard := inverted_gap_as_board hgap.le e (h - x - 1) (k - y - 1)
  simpa only [he', hx, hy] using ht.symm.trans ((he e _ _).trans hboard)

/-- Under the cyclic side-length conditions, no fourth trapezoid can
occupy precisely the uncovered board faces of the three corner regions. -/
theorem cyclic_interior_gap_not_tile {n b s : ℕ} (hs : 0 < s) (hb : s < b)
    (turn : Fin 6) (shift : Point)
    (hin : ∀ i, inBoard n (place turn shift (corners (b, s) i)))
    {h k c : ℤ} (hh : 0 ≤ h) (hk : 0 ≤ k) (hhc : h < c) (hkc : k < c)
    (hcn : c < n) (hkn : h + k < n)
    (he : ∀ (d : Fin 2) (x y : ℤ), (boardIndexRegion n d).contains x y →
      ((tileFaceRegion (b, s) turn shift d).contains x y ↔
      ¬ ((x < h ∧ x + y ≤ c - d.val - 1) ∨
        (h ≤ x ∧ y < k) ∨ (k ≤ y ∧ c - d.val ≤ x + y)))) : False := by
  classical
  have he' (d : Fin 2) (x y : ℤ) :
      (tileFaceRegion (b, s) turn shift d).contains x y ↔
      ¬ ((x < h ∧ x + y ≤ c - d.val - 1) ∨
        (h ≤ x ∧ y < k) ∨ (k ≤ y ∧ c - d.val ≤ x + y)) := by
    by_cases hboard : (boardIndexRegion n d).contains x y
    · exact he d x y hboard
    · have hnot : ¬ (tileFaceRegion (b, s) turn shift d).contains x y := by
        intro htile
        have hv := (tile_vertices_inBoard_iff hb.le turn shift).mp hin
        unfold IndexRegion.contains tileFaceRegion at htile
        dsimp only at htile hv
        exact hboard ((boardIndexRegion_contains _ _ _ _).mpr (by omega))
      rw [cyclic_uncovered_regions, iff_false_left hnot]
      rw [boardIndexRegion_contains] at hboard
      omega
  rcases lt_trichotomy c (h + k) with hlt | heq | hgt
  · exact inverted_cyclic_gap_not_tile hs hb turn shift hlt he'
  · obtain ⟨⟨d, y, hy⟩, _, _⟩ := vertex_bounds_have_face_witnesses hs hb turn shift
    have hgap := (he' d _ y).mp hy
    rw [cyclic_uncovered_regions] at hgap
    omega
  · exact upright_cyclic_gap_not_tile hs hb turn shift hgt he'

end A389392

open OMA.S_oeis_a389392

namespace A389392
namespace CornerIndexedTiling

theorem zero_footprint (shape : Shape) (u v x y : ℤ) (d : Fin 2) :
    (tileFaceRegion shape 0 (u, v) d).contains x y ↔
      u ≤ x ∧ x ≤ u + shape.1 - 1 ∧ v ≤ y ∧ y ≤ v + shape.2 - 1 ∧
      u + v - d.val ≤ x + y ∧ x + y ≤ u + v + shape.1 - d.val - 1 := Iff.rfl

theorem two_footprint (shape : Shape) (u v x y : ℤ) (d : Fin 2) :
    (tileFaceRegion shape 2 (u, v) d).contains x y ↔
      u - shape.1 ≤ x ∧ x ≤ u - 1 ∧ v ≤ y ∧ y ≤ v + shape.1 - 1 ∧
      u + v - shape.2 - d.val ≤ x + y ∧ x + y ≤ u + v - d.val - 1 := Iff.rfl

theorem four_footprint (shape : Shape) (u v x y : ℤ) (d : Fin 2) :
    (tileFaceRegion shape 4 (u, v) d).contains x y ↔
      u ≤ x ∧ x ≤ u + shape.2 - 1 ∧ v - shape.1 ≤ y ∧ y ≤ v - 1 ∧
      u + v - shape.1 - d.val ≤ x + y ∧ x + y ≤ u + v - d.val - 1 := Iff.rfl

private theorem fourth_complement {n : ℕ} (t : CornerIndexedTiling n)
    (d : Fin 2) (x y : ℤ) (hb : (boardIndexRegion n d).contains x y) :
    let R (j : Fin 4) := (tileFaceRegion (t.shape j) (t.turn j) (t.shift j) d).contains x y
    R 3 ↔ ¬ (R 0 ∨ R 1 ∨ R 2) := by
  let R (j : Fin 4) := (tileFaceRegion (t.shape j) (t.turn j) (t.shift j) d).contains x y
  obtain ⟨hx, hy, hs⟩ := (boardIndexRegion_contains _ _ _ _).mp hb
  have hc := t.uniqueCover _ (boardFace_iff_index.mpr ⟨d, x, y, hx, hy, hs, rfl⟩)
  have he (j : Fin 4) :
      covers (t.shape j) (t.turn j) (t.shift j) (3 * x + d.val + 1, 3 * y + d.val + 1) ↔ R j :=
    covers_iff_face_region (t.shortShape j).1 (t.shortShape j).2.1 _ _ _ _ _
  simp only [he] at hc
  simp [ExistsUnique, Fin.exists_fin_succ, Fin.forall_fin_succ] at hc
  change R 3 ↔ ¬ (R 0 ∨ R 1 ∨ R 2)
  tauto

/-- A short cover with cyclic corner turns 4, 0, 2 cannot have an
interior fourth tile. -/
theorem no_interior_fourth_402 {n : ℕ} (t : CornerIndexedTiling n)
    (h₀ : t.turn 0 = 4) (h₁ : t.turn 1 = 0) (h₂ : t.turn 2 = 2)
    (hb : ¬ t.bottom) (hl : ¬ t.left) (hd : ¬ t.diagonal) : False := by
  have hvals := t.side_lengths_of_interior_fourth hb hl hd
  simp [h₀, h₁, h₂] at hvals
  obtain ⟨hlen0, hlen1, hlen2⟩ := hvals
  obtain ⟨_, hs₀⟩ := (origin_face_placement (t.shortShape 0).1 (t.shortShape 0).2.1
    _ _ (t.inside 0) (by simpa [upFace] using t.origin)).resolve_left (by simp [h₀])
  obtain ⟨_, hs₁⟩ := (right_corner_placement (t.shortShape 1).1 (t.shortShape 1).2.1
    _ _ (t.inside 1) (by simpa [upFace] using t.right)).resolve_left (by simp [h₁])
  obtain ⟨_, hs₂⟩ := (top_corner_placement (t.shortShape 2).1 (t.shortShape 2).2.1
    _ _ (t.inside 2) (by simpa [upFace] using t.top)).resolve_left (by simp [h₂])
  let h : ℤ := (t.shape 0).2
  let k : ℤ := (t.shape 1).2
  let c : ℤ := (t.shape 0).1
  have ht0 := t.shortShape 0
  have ht1 := t.shortShape 1
  have ht2 := t.shortShape 2
  apply cyclic_interior_gap_not_tile (t.shortShape 3).1 (t.shortShape 3).2.1 _ _ (t.inside 3)
    (h := h) (k := k) (c := c)
    (by dsimp [h]; omega) (by dsimp [k]; omega) (by dsimp [h, c]; omega)
    (by dsimp [k, c]; omega) (by dsimp [c]; omega) (by dsimp [h, k]; omega)
  intro d x y hboard
  have ⟨hx, hy, hsum⟩ := (boardIndexRegion_contains _ _ _ _).mp hboard
  have hcomplement := t.fourth_complement d x y hboard
  dsimp only at hcomplement
  rw [hcomplement]
  rw [h₀, h₁, h₂, hs₀, hs₁, hs₂, four_footprint, zero_footprint, two_footprint]
  dsimp [h, k, c]
  omega

def transposeTurn (turn : Fin 6) : Fin 6 := ![4, 3, 2, 1, 0, 5] turn

def transposeShift (shape : Shape) (turn : Fin 6) (shift : Point) : Point :=
  let p := place turn shift (shape.1, 0)
  (p.2, p.1)

private theorem vec_six_last {α : Type*} (a b c d e f : α) :
    (![a, b, c, d, e, f] : Fin 6 → α) 5 = f := rfl

theorem transpose_face_region (shape : Shape) (turn : Fin 6) (shift : Point)
    (d : Fin 2) (x y : ℤ) :
    (tileFaceRegion shape (transposeTurn turn) (transposeShift shape turn shift) d).contains x y ↔
      (tileFaceRegion shape turn shift d).contains y x := by
  fin_cases turn <;>
    norm_num [transposeTurn, transposeShift, place, OMA.S_oeis_a389392.rotate, Function.iterate_succ_apply',
      tileFaceRegion, tileVertexRegion, IndexRegion.contains, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead, Matrix.vecTail, vec_six_last] <;>
    omega

/-- The reverse cyclic order also excludes an interior fourth tile. -/
theorem no_interior_fourth_024 {n : ℕ} (t : CornerIndexedTiling n)
    (h₀ : t.turn 0 = 0) (h₁ : t.turn 1 = 2) (h₂ : t.turn 2 = 4)
    (hb : ¬ t.bottom) (hl : ¬ t.left) (hd : ¬ t.diagonal) : False := by
  have hvals := t.side_lengths_of_interior_fourth hb hl hd
  simp [h₀, h₁, h₂] at hvals
  obtain ⟨hlen0, hlen1, hlen2⟩ := hvals
  obtain ⟨_, hs₀⟩ := (origin_face_placement (t.shortShape 0).1 (t.shortShape 0).2.1
    _ _ (t.inside 0) (by simpa [upFace] using t.origin)).resolve_right (by simp [h₀])
  obtain ⟨_, hs₁⟩ := (right_corner_placement (t.shortShape 1).1 (t.shortShape 1).2.1
    _ _ (t.inside 1) (by simpa [upFace] using t.right)).resolve_right (by simp [h₁])
  obtain ⟨_, hs₂⟩ := (top_corner_placement (t.shortShape 2).1 (t.shortShape 2).2.1
    _ _ (t.inside 2) (by simpa [upFace] using t.top)).resolve_right (by simp [h₂])
  let h : ℤ := (t.shape 0).2
  let k : ℤ := (t.shape 2).2
  let c : ℤ := (t.shape 0).1
  let r := transposeTurn (t.turn 3)
  let s := transposeShift (t.shape 3) (t.turn 3) (t.shift 3)
  have ht0 := t.shortShape 0
  have ht1 := t.shortShape 1
  have ht2 := t.shortShape 2
  have tr (d : Fin 2) (x y : ℤ) :
      (tileFaceRegion (t.shape 3) r s d).contains x y ↔
      (tileFaceRegion (t.shape 3) (t.turn 3) (t.shift 3) d).contains y x :=
    transpose_face_region (t.shape 3) (t.turn 3) (t.shift 3) d x y
  have hin := face_containment_implies_vertices (t.shortShape 3).1 (t.shortShape 3).2.1 r s (by
    intro d x y hx
    have hp := (covers_iff_face_region (t.shortShape 3).1 (t.shortShape 3).2.1 _ _ _ _ _).mpr
      ((tr d x y).mp hx)
    have hboard := covered_index_in_board (t.shortShape 3).1 (t.shortShape 3).2.1
      _ _ (t.inside 3) d y x hp
    obtain ⟨e, a, b, ha, hb, hsum, he⟩ := boardFace_iff_index.mp hboard
    rw [Prod.mk.injEq] at he
    exact (boardIndexRegion_contains n d x y).mpr (by omega))
  apply cyclic_interior_gap_not_tile (t.shortShape 3).1 (t.shortShape 3).2.1 r s hin
    (h := h) (k := k) (c := c)
    (by dsimp [h]; omega) (by dsimp [k]; omega) (by dsimp [h, c]; omega)
    (by dsimp [k, c]; omega) (by dsimp [c]; omega) (by dsimp [h, k]; omega)
  intro d x y hboard
  have ⟨hx, hy, hsum⟩ := (boardIndexRegion_contains _ _ _ _).mp hboard
  have hcomplement := t.fourth_complement d y x
    ((boardIndexRegion_contains _ _ _ _).mpr ⟨hy, hx, by omega⟩)
  dsimp only at hcomplement
  rw [tr, hcomplement, h₀, h₁, h₂, hs₀, hs₁, hs₂, zero_footprint, two_footprint, four_footprint]
  dsimp [h, k, c]
  omega

/-- Two short legs meeting along the bottom overlap on the downward
face at their join. -/
theorem no_two_bottom_legs {n : ℕ} (t : CornerIndexedTiling n)
    (hbottom : ¬ t.bottom) : ¬ (t.turn 0 = 4 ∧ t.turn 1 = 2) := by
  rintro ⟨h₀, h₁⟩
  have hlen := t.bottom_length_of_no_fourth hbottom
  simp [h₀, h₁] at hlen
  have hshort0 := t.shortShape 0
  have hshort1 := t.shortShape 1
  obtain ⟨_, hs₀⟩ := (origin_face_placement hshort0.1 hshort0.2.1
    _ _ (t.inside 0) (by simpa [upFace] using t.origin)).resolve_left (by simp [h₀])
  obtain ⟨_, hs₁⟩ := (right_corner_placement hshort1.1 hshort1.2.1
    _ _ (t.inside 1) (by simpa [upFace] using t.right)).resolve_right (by simp [h₁])
  let x : ℤ := ((t.shape 0).2 : ℤ) - 1
  let d : Fin 2 := 1
  let p : Point := (3 * x + d.val + 1, 3 * (0 : ℤ) + d.val + 1)
  have hp : BoardFace n p :=
    boardFace_iff_index.mpr ⟨d, x, 0, by dsimp [x]; omega, by omega,
      by norm_num [d, x]; omega, rfl⟩
  have ha : covers (t.shape 0) (t.turn 0) (t.shift 0) p := by
    dsimp only [p]
    rw [h₀, hs₀, covers_iff_face_region hshort0.1 hshort0.2.1, four_footprint]
    norm_num [d, x]
    omega
  have hb : covers (t.shape 1) (t.turn 1) (t.shift 1) p := by
    dsimp only [p]
    rw [h₁, hs₁, covers_iff_face_region hshort1.1 hshort1.2.1, two_footprint]
    norm_num [d, x]
    omega
  obtain ⟨j, _, hj⟩ := t.uniqueCover p hp
  exact (by decide : (0 : Fin 4) ≠ 1) ((hj 0 ha).trans (hj 1 hb).symm)

/-- The fourth tile of any short four-tile cover must meet a side. -/
theorem fourth_meets_some_side {n : ℕ} (t : CornerIndexedTiling n) :
    t.bottom ∨ t.left ∨ t.diagonal := by
  classical
  by_contra! hnone
  obtain ⟨hb, hl, hd⟩ := hnone
  have hrb : ¬ t.rotate.bottom := fun h => hl ((t.rotate_bottom_iff_left).mp h)
  have hrrb : ¬ t.rotate.rotate.bottom := fun h =>
    hd ((t.rotate_left_iff_diagonal).mp ((t.rotate.rotate_bottom_iff_left).mp h))
  have hbottom := t.no_two_bottom_legs hb
  have hleft : ¬ (t.turn 2 = 2 ∧ t.turn 0 = 0) := by
    rintro ⟨h₂, h₀⟩
    apply t.rotate.no_two_bottom_legs hrb
    rw [t.rotated_corner_turns.1, t.rotated_corner_turns.2.1, h₂, h₀]
    decide
  have hdiag : ¬ (t.turn 1 = 0 ∧ t.turn 2 = 4) := by
    rintro ⟨h₁, h₂⟩
    apply t.rotate.rotate.no_two_bottom_legs hrrb
    rw [t.rotate.rotated_corner_turns.1, t.rotate.rotated_corner_turns.2.1,
      t.rotated_corner_turns.2.2, t.rotated_corner_turns.1, h₁, h₂]
    decide
  have h₀ : t.turn 0 = 0 ∨ t.turn 0 = 4 :=
    (origin_face_placement (t.shortShape 0).1 (t.shortShape 0).2.1
      _ _ (t.inside 0) (by simpa [upFace] using t.origin)).imp And.left And.left
  have h₁ : t.turn 1 = 2 ∨ t.turn 1 = 0 :=
    (right_corner_placement (t.shortShape 1).1 (t.shortShape 1).2.1
      _ _ (t.inside 1) (by simpa [upFace] using t.right)).imp
        (fun h => Fin.ext h.1) (fun h => Fin.ext h.1)
  have h₂ : t.turn 2 = 4 ∨ t.turn 2 = 2 :=
    (top_corner_placement (t.shortShape 2).1 (t.shortShape 2).2.1
      _ _ (t.inside 2) (by simpa [upFace] using t.top)).imp
        (fun h => Fin.ext h.1) (fun h => Fin.ext h.1)
  have hcyclic : (t.turn 0 = 0 ∧ t.turn 1 = 2 ∧ t.turn 2 = 4) ∨
      (t.turn 0 = 4 ∧ t.turn 1 = 0 ∧ t.turn 2 = 2) := by tauto
  rcases hcyclic with ⟨a, b, c⟩ | ⟨a, b, c⟩
  · exact t.no_interior_fourth_024 a b c hb hl hd
  · exact t.no_interior_fourth_402 a b c hb hl hd

/-- The fourth tile meets exactly one board side. -/
theorem fourth_meets_exactly_one_side {n : ℕ} (t : CornerIndexedTiling n) :
    exactlyOneOfThree t.bottom t.left t.diagonal := by
  have hsome := t.fourth_meets_some_side
  have hmost := t.fourth_meets_at_most_one_side
  unfold exactlyOneOfThree
  tauto

end CornerIndexedTiling
end A389392

open OMA.S_oeis_a389392

namespace A389392

/-- The upward interval and the downward endpoint offsets of a tile
touching the bottom of the board. -/
structure BottomContact where
  start : ℤ
  finish : ℤ
  leftOffset : ℤ
  rightOffset : ℤ

def bottomContact (shape : Shape) (turn : Fin 6) (u : ℤ) : BottomContact :=
  let b : ℤ := shape.1
  let s : ℤ := shape.2
  ![⟨u, u + b, 0, 1⟩, ⟨0, 0, 0, 0⟩, ⟨u - s, u, 1, 1⟩,
    ⟨u - b + s, u, 1, 0⟩, ⟨u, u + s, 0, 0⟩, ⟨0, 0, 0, 0⟩] turn

/-- The bottom-row footprint is an exact interval for either face
orientation. Turns one and five cannot cover an upward bottom face. -/
theorem bottom_contact_footprint {n b s : ℕ} (hs : 0 < s) (hb : s < b)
    (turn : Fin 6) (shift : Point)
    (hin : ∀ i, inBoard n (place turn shift (corners (b, s) i)))
    (x : ℤ) (hx : (tileFaceRegion (b, s) turn shift 0).contains x 0) :
    let contact := bottomContact (b, s) turn shift.1
    (turn.val = 0 ∧ shift.2 = 0 ∨ turn.val = 2 ∧ shift.2 = 0 ∨
      turn.val = 3 ∧ shift.2 = s ∨ turn.val = 4 ∧ shift.2 = b) ∧
    ∀ z : ℤ,
      ((tileFaceRegion (b, s) turn shift 0).contains z 0 ↔ contact.start ≤ z ∧ z < contact.finish) ∧
      ((tileFaceRegion (b, s) turn shift 1).contains z 0 ↔
        contact.start - contact.leftOffset ≤ z ∧ z < contact.finish - contact.rightOffset) := by
  have hsInt : (0 : ℤ) < s := by exact_mod_cast hs
  have hv := (tile_vertices_inBoard_iff hb.le turn shift).mp hin
  fin_cases turn <;>
    norm_num [tileVertexRegion, tileFaceRegion, IndexRegion.contains, bottomContact] at hx hv ⊢
  all_goals first | exact False.elim (by omega) | skip
  all_goals exact ⟨by omega, fun z => ⟨by omega, by omega⟩⟩

/-- Exact coverage fixes both endpoints of the middle upward interval. -/
theorem bottom_middle_endpoints (n a c lo hi : ℤ)
    (ha : 0 ≤ a) (hc : c ≤ n) (hlo : 0 ≤ lo) (hne : lo < hi) (hhi : hi ≤ n)
    (hcover : ∀ x : ℤ, 0 ≤ x → x < n →
      exactlyOneOfThree (x < a) (lo ≤ x ∧ x < hi) (c ≤ x)) :
    lo = a ∧ hi = c := by
  have hstart := middle_interval_starts_after_prefix n a c lo hi ha hlo hne hhi hcover
  have hend := hcover (hi - 1) (by omega) (by omega)
  unfold exactlyOneOfThree at hend
  have hp : hi ≤ c := by omega
  have hsuffix := hcover (c - 1) (by omega) (by omega)
  unfold exactlyOneOfThree at hsuffix
  exact ⟨hstart, by omega⟩

/-- At each downward join the endpoint offsets on the two incident
tiles must agree. -/
theorem bottom_join_offsets (n a c leftLoss middleGain middleLoss rightGain : ℤ)
    (ha : 0 < a) (hac : a < c) (hc : c < n)
    (hL : 0 ≤ leftLoss ∧ leftLoss ≤ 1)
    (hM₁ : 0 ≤ middleGain ∧ middleGain ≤ 1)
    (hM₂ : 0 ≤ middleLoss ∧ middleLoss ≤ 1)
    (hR : 0 ≤ rightGain ∧ rightGain ≤ 1)
    (hcover : ∀ x : ℤ, 0 ≤ x → x < n - 1 →
      exactlyOneOfThree (x < a - leftLoss)
        (a - middleGain ≤ x ∧ x < c - middleLoss) (c - rightGain ≤ x)) :
    middleGain = leftLoss ∧ middleLoss = rightGain := by
  have hleft := hcover (a - 1) (by omega) (by omega)
  have hright := hcover (c - 1) (by omega) (by omega)
  unfold exactlyOneOfThree at hleft hright
  exact ⟨by omega, by omega⟩

private theorem bottomContact_offsets (shape : Shape) (turn : Fin 6) (u : ℤ) :
    ((bottomContact shape turn u).leftOffset = if turn = 2 ∨ turn = 3 then 1 else 0) ∧
    ((bottomContact shape turn u).rightOffset = if turn = 0 ∨ turn = 2 then 1 else 0) := by
  fin_cases turn <;> norm_num [bottomContact, Fin.ext_iff]

namespace CornerIndexedTiling

/-- Exact coverage determines the joins and limits the turns of
the origin tile, fourth tile and right tile to four triples. -/
theorem bottom_joins {n : ℕ} (t : CornerIndexedTiling n) (hbottom : t.bottom) :
    let C (j : Fin 4) := bottomContact (t.shape j) (t.turn j) (t.shift j).1
    ((C 0).start = 0 ∧ (C 1).finish = n ∧
      (C 3).start = (C 0).finish ∧ (C 3).finish = (C 1).start) ∧
    ((t.turn 0 = 4 ∧ t.turn 3 = 0 ∧ t.turn 1 = 2) ∨
      (t.turn 0 = 0 ∧ t.turn 3 = 2 ∧ t.turn 1 = 2) ∨
      (t.turn 0 = 0 ∧ t.turn 3 = 3 ∧ t.turn 1 = 0) ∨
      (t.turn 0 = 4 ∧ t.turn 3 = 4 ∧ t.turn 1 = 0)) := by
  let C (j : Fin 4) := bottomContact (t.shape j) (t.turn j) (t.shift j).1
  let R (j : Fin 4) (d : Fin 2) (x : ℤ) :=
    (tileFaceRegion (t.shape j) (t.turn j) (t.shift j) d).contains x 0
  have owns (j : Fin 4) (d : Fin 2) (x : ℤ) :
      covers (t.shape j) (t.turn j) (t.shift j) (3 * x + d.val + 1, d.val + 1) ↔ R j d x := by
    simpa using covers_iff_face_region (t.shortShape j).1 (t.shortShape j).2.1
      (t.turn j) (t.shift j) d x 0
  have h0 : R 0 0 0 := (owns 0 0 0).mp (by simpa [upFace] using t.origin)
  have h1 : R 1 0 (n - 1) := (owns 1 0 (n - 1)).mp (by simpa [upFace] using t.right)
  obtain ⟨x₃, hx₃⟩ := hbottom
  have h3 : R 3 0 x₃ := (owns 3 0 x₃).mp (by simpa [upFace] using hx₃)
  have footprint (j : Fin 4) (x : ℤ) (hx : R j 0 x) :
      (t.turn j).val = 0 ∨ (t.turn j).val = 2 ∨ (t.turn j).val = 3 ∨ (t.turn j).val = 4 := by
    have h := bottom_contact_footprint (t.shortShape j).1 (t.shortShape j).2.1 _ _ (t.inside j) x hx
    dsimp only at h
    omega
  have rows (j : Fin 4) (x : ℤ) (hx : R j 0 x) (z : ℤ) :
      (R j 0 z ↔ (C j).start ≤ z ∧ z < (C j).finish) ∧
      (R j 1 z ↔ (C j).start - (C j).leftOffset ≤ z ∧ z < (C j).finish - (C j).rightOffset) :=
    (bottom_contact_footprint (t.shortShape j).1 (t.shortShape j).2.1 _ _ (t.inside j) x hx).2 z
  have bounds (j : Fin 4) (x : ℤ) (hx : R j 0 x) :
      0 ≤ (C j).start ∧ (C j).start < (C j).finish ∧ (C j).finish ≤ n := by
    obtain ⟨ha, hb⟩ := ((rows j x hx x).1).mp hx
    have bound (z : ℤ) (hz : R j 0 z) : 0 ≤ z ∧ z < n := by
      have hp := covered_index_in_board (t.shortShape j).1 (t.shortShape j).2.1
        _ _ (t.inside j) 0 z 0
        ((covers_iff_face_region (t.shortShape j).1 (t.shortShape j).2.1 _ _ _ _ _).mpr hz)
      obtain ⟨d, a, b, ha, hb, hs, he⟩ := boardFace_iff_index.mp hp
      simp only [Prod.mk.injEq, Fin.val_zero, Nat.cast_zero, add_zero, mul_zero, zero_add] at he
      omega
    have hs := bound (C j).start (((rows j x hx _).1).mpr ⟨le_rfl, by omega⟩)
    have he := bound ((C j).finish - 1) (((rows j x hx _).1).mpr ⟨by omega, by omega⟩)
    exact ⟨hs.1, by omega, by omega⟩
  have contact0 := bounds 0 0 h0
  have contact1 := bounds 1 (n - 1) h1
  have contact3 := bounds 3 x₃ h3
  have start0 : (C 0).start = 0 := by
    have := ((rows 0 0 h0 0).1).mp h0
    omega
  have finish1 : (C 1).finish = n := by
    have := ((rows 1 (n - 1) h1 (n - 1)).1).mp h1
    omega
  have exactRow (d : Fin 2) (z : ℤ) (hz : 0 ≤ z) (hn : z + 0 ≤ (n : ℤ) - d.val - 1) :
      exactlyOneOfThree (R 0 d z) (R 3 d z) (R 1 d z) := by
    have hface : BoardFace n (3 * z + d.val + 1, d.val + 1) :=
      boardFace_iff_index.mpr ⟨d, z, 0, hz, by omega, hn, by simp⟩
    have hc := t.uniqueCover _ hface
    simp only [owns] at hc
    simp [ExistsUnique, Fin.exists_fin_succ, Fin.forall_fin_succ] at hc
    have htop : ¬ R 2 d z := fun h => top_corner_avoids_bottom_row
      (t.shortShape 2).1 (t.shortShape 2).2.1 (t.shortShape 2).2.2 _ _
      (t.inside 2) (by simpa [upFace] using t.top) z d ((owns 2 d z).mpr h)
    unfold exactlyOneOfThree
    tauto
  have endpoints := bottom_middle_endpoints n (C 0).finish (C 1).start (C 3).start (C 3).finish
    (by omega) (by omega) contact3.1 contact3.2.1 contact3.2.2 (by
      intro z hz hn
      have h := exactRow 0 z hz (by norm_num; omega)
      rw [(rows 0 0 h0 z).1, (rows 1 (n - 1) h1 z).1, (rows 3 x₃ h3 z).1, start0, finish1] at h
      simpa [hz, hn] using h)
  have off (j : Fin 4) := bottomContact_offsets (t.shape j) (t.turn j) (t.shift j).1
  have nonneg (j : Fin 4) :
      (0 ≤ (C j).leftOffset ∧ (C j).leftOffset ≤ 1) ∧
      (0 ≤ (C j).rightOffset ∧ (C j).rightOffset ≤ 1) := by
    dsimp only [C]
    rw [(off j).1, (off j).2]
    split <;> split <;> norm_num
  have join := bottom_join_offsets n (C 0).finish (C 1).start (C 0).rightOffset
    (C 3).leftOffset (C 3).rightOffset (C 1).leftOffset (by omega) (by omega) (by omega)
    (nonneg 0).2 (nonneg 3).1 (nonneg 3).2 (nonneg 1).1 (by
      intro z hz hn
      have h := exactRow 1 z hz (by norm_num; omega)
      rw [(rows 0 0 h0 z).2, (rows 1 (n - 1) h1 z).2, (rows 3 x₃ h3 z).2,
        start0, finish1, endpoints.1, endpoints.2] at h
      have hleft : -(C 0).leftOffset ≤ z := by have := (nonneg 0).1; omega
      have hright : z < (n : ℤ) - (C 1).rightOffset := by have := (nonneg 1).2; omega
      simpa [hleft, hright] using h)
  refine ⟨⟨start0, finish1, endpoints.1, endpoints.2⟩, ?_⟩
  have turn0 : t.turn 0 = 0 ∨ t.turn 0 = 4 :=
    (origin_face_placement (t.shortShape 0).1 (t.shortShape 0).2.1
      _ _ (t.inside 0) (by simpa [upFace] using t.origin)).imp And.left And.left
  have turn1 : t.turn 1 = 2 ∨ t.turn 1 = 0 :=
    (right_corner_placement (t.shortShape 1).1 (t.shortShape 1).2.1
      _ _ (t.inside 1) (by simpa [upFace] using t.right)).imp
        (fun h => Fin.ext h.1) (fun h => Fin.ext h.1)
  have turn3 : t.turn 3 = 0 ∨ t.turn 3 = 2 ∨ t.turn 3 = 3 ∨ t.turn 3 = 4 :=
    (footprint 3 x₃ h3).imp (fun h => Fin.ext h) (fun h =>
      h.imp (fun h => Fin.ext h) (fun h => h.imp (fun h => Fin.ext h) (fun h => Fin.ext h)))
  simp only [C, (off 0).2, (off 1).1, (off 3).1, (off 3).2] at join
  rcases turn0 with h₀ | h₀ <;> rcases turn1 with h₁ | h₁ <;>
    rcases turn3 with h₃ | h₃ | h₃ | h₃ <;>
    simp [h₀, h₁, h₃] at join ⊢

private theorem long_bottom_bases_require_fourth {n : ℕ} (t : CornerIndexedTiling n)
    (h₀ : t.turn 0 = 0) (h₁ : t.turn 1 = 0) :
    ∃ x : ℤ, covers (t.shape 3) (t.turn 3) (t.shift 3) (3 * x + 2, 2) := by
  have hshort0 := t.shortShape 0
  have hshort1 := t.shortShape 1
  obtain ⟨_, hs₀⟩ := (origin_face_placement hshort0.1 hshort0.2.1 _ _ (t.inside 0)
    (by simpa [upFace] using t.origin)).resolve_right (by simp [h₀])
  obtain ⟨_, hs₁⟩ := (right_corner_placement hshort1.1 hshort1.2.1 _ _ (t.inside 1)
    (by simpa [upFace] using t.right)).resolve_left (by simp [h₁])
  let x : ℤ := ((t.shape 0).1 : ℤ) - 1
  have hx : 0 ≤ x := by dsimp [x]; omega
  have hsmall (d : Fin 2) : x + 0 ≤ (n : ℤ) - d.val - 1 := by dsimp [x]; omega
  have hface (d : Fin 2) : BoardFace n (3 * x + d.val + 1, d.val + 1) :=
    boardFace_iff_index.mpr ⟨d, x, 0, hx, by omega, hsmall d, by simp⟩
  have hA (d : Fin 2) :
      covers (t.shape 0) (t.turn 0) (t.shift 0) (3 * x + d.val + 1, d.val + 1) ↔
        0 ≤ x ∧ x ≤ (t.shape 0).1 - (d.val : ℤ) - 1 := by
    rw [h₀, hs₀]
    simpa only [zero_add] using bottom_row_tile hshort0.1 hshort0.2.1 0 x d
  have hB (d : Fin 2) :
      covers (t.shape 1) (t.turn 1) (t.shift 1) (3 * x + d.val + 1, d.val + 1) ↔
        (n : ℤ) - (t.shape 1).1 ≤ x ∧ x ≤ n - (d.val : ℤ) - 1 := by
    rw [h₁, hs₁, bottom_row_tile hshort1.1 hshort1.2.1]
    omega
  obtain ⟨i, _, hu⟩ := t.uniqueCover _ (hface 0)
  have hgap : x < (n : ℤ) - (t.shape 1).1 := by
    by_contra! hc
    have hfirst := (hA 0).mpr ⟨hx, by simp [x]⟩
    have hsecond := (hB 0).mpr ⟨hc, by simpa using hsmall 0⟩
    exact (by decide : (0 : Fin 4) ≠ 1) ((hu 0 hfirst).trans (hu 1 hsecond).symm)
  obtain ⟨j, hj, _⟩ := t.uniqueCover _ (hface 1)
  fin_cases j
  · have hf := (hA 1).mp hj
    norm_num [x] at hf
  · exact (hgap.not_ge ((hB 1).mp hj).1).elim
  · exact (top_corner_avoids_bottom_row (t.shortShape 2).1 (t.shortShape 2).2.1
      (t.shortShape 2).2.2 _ _ (t.inside 2) (by simpa [upFace] using t.top) x 1 hj).elim
  · change covers (t.shape 3) (t.turn 3) (t.shift 3) _ at hj
    exact ⟨x, by simpa [add_assoc] using hj⟩

private theorem fourth_bottom_absent_of_positive_min {n : ℕ} (t : CornerIndexedTiling n)
    (hmin : 0 < (tileVertexRegion (t.shape 3) (t.turn 3) (t.shift 3)).ly)
    (x : ℤ) : ¬ covers (t.shape 3) (t.turn 3) (t.shift 3) (3 * x + 2, 2) := by
  intro h
  have hh := (covers_iff_face_region (t.shortShape 3).1 (t.shortShape 3).2.1 _ _ 1 x 0).mp
    (by simpa [add_assoc] using h)
  exact hmin.not_ge hh.2.2.1

private theorem zero_fourth_interior_other_rows {n : ℕ} (t : CornerIndexedTiling n)
    (hbottom : t.bottom) (h₀ : t.turn 0 = 4) (h₁ : t.turn 1 = 2) (h₃ : t.turn 3 = 0) :
    (0 < (tileVertexRegion (t.rotate.shape 3) (t.rotate.turn 3) (t.rotate.shift 3)).ly) ∧
    (0 < (tileVertexRegion (t.rotate.rotate.shape 3) (t.rotate.rotate.turn 3)
      (t.rotate.rotate.shift 3)).ly) := by
  have hjoin := t.bottom_joins hbottom
  dsimp only at hjoin
  obtain ⟨_, _, hstart, hend⟩ := hjoin.1
  have hshort0 := t.shortShape 0
  have hshort1 := t.shortShape 1
  obtain ⟨_, hs₀⟩ := (origin_face_placement hshort0.1 hshort0.2.1 _ _ (t.inside 0)
    (by simpa [upFace] using t.origin)).resolve_left (by simp [h₀])
  obtain ⟨_, hs₁⟩ := (right_corner_placement hshort1.1 hshort1.2.1 _ _ (t.inside 1)
    (by simpa [upFace] using t.right)).resolve_right (by simp [h₁])
  rw [h₃, h₀, hs₀] at hstart
  rw [h₃, h₁, hs₁] at hend
  change (t.shift 3).1 = 0 + (t.shape 0).2 at hstart
  change (t.shift 3).1 + (t.shape 3).1 = (n : ℤ) - (t.shape 1).2 at hend
  obtain ⟨x, hx⟩ := hbottom
  have hregion := (covers_iff_face_region (t.shortShape 3).1 (t.shortShape 3).2.1 _ _ 0 x 0).mp
    (by simpa [upFace] using hx)
  have hy := (bottom_contact_footprint (t.shortShape 3).1 (t.shortShape 3).2.1
    _ _ (t.inside 3) x hregion).1
  simp [h₃] at hy
  simp only [t.rotate_fourth_data.1, t.rotate_fourth_data.2.1, t.rotate_fourth_data.2.2,
    t.rotate.rotate_fourth_data.1, t.rotate.rotate_fourth_data.2.1,
    t.rotate.rotate_fourth_data.2.2, h₃]
  change (0 : ℤ) < (rotateBoard n (t.shift 3)).2 ∧
    (0 : ℤ) < (rotateBoard n (rotateBoard n (t.shift 3))).2 - (t.shape 3).1
  simp only [rotateBoard]
  omega

/-- If the fourth tile meets the bottom, the two surviving join patterns
are the split construction and its reflection. -/
theorem split_bottom_turns {n : ℕ} (t : CornerIndexedTiling n) (hbottom : t.bottom) :
    (t.turn 0 = 0 ∧ t.turn 3 = 2 ∧ t.turn 1 = 2) ∨
    (t.turn 0 = 4 ∧ t.turn 3 = 4 ∧ t.turn 1 = 0) := by
  have hh := t.bottom_joins hbottom
  dsimp only at hh
  have htop : t.turn 2 = 4 ∨ t.turn 2 = 2 :=
    (top_corner_placement (t.shortShape 2).1 (t.shortShape 2).2.1
      _ _ (t.inside 2) (by simpa [upFace] using t.top)).imp
        (fun h => Fin.ext h.1) (fun h => Fin.ext h.1)
  have hmost := t.fourth_meets_at_most_one_side
  have hleft : ¬ t.rotate.bottom := fun h =>
    hmost.1 ⟨hbottom, t.rotate_bottom_iff_left.mp h⟩
  have hdiag : ¬ t.rotate.rotate.bottom := fun h =>
    hmost.2.2 ⟨t.rotate_left_iff_diagonal.mp (t.rotate.rotate_bottom_iff_left.mp h), hbottom⟩
  rcases hh.2 with ⟨a, b, c⟩ | h | ⟨a, b, c⟩ | h
  · obtain ⟨hmin₁, hmin₂⟩ := t.zero_fourth_interior_other_rows hbottom a c b
    rcases htop with hd | hd
    · have ht₀ : t.rotate.turn 0 = 0 := by rw [t.rotated_corner_turns.1, hd]; decide
      have ht₁ : t.rotate.turn 1 = 0 := by rw [t.rotated_corner_turns.2.1, a]; decide
      obtain ⟨x, hx⟩ := t.rotate.long_bottom_bases_require_fourth ht₀ ht₁
      exact (t.rotate.fourth_bottom_absent_of_positive_min hmin₁ x hx).elim
    · have ht₀ : t.rotate.rotate.turn 0 = 0 := by
        rw [t.rotate.rotated_corner_turns.1, t.rotated_corner_turns.2.2, c]
        decide
      have ht₁ : t.rotate.rotate.turn 1 = 0 := by
        rw [t.rotate.rotated_corner_turns.2.1, t.rotated_corner_turns.1, hd]
        decide
      obtain ⟨x, hx⟩ := t.rotate.rotate.long_bottom_bases_require_fourth ht₀ ht₁
      exact (t.rotate.rotate.fourth_bottom_absent_of_positive_min hmin₂ x hx).elim
  · exact Or.inl h
  · exfalso
    rcases htop with hd | hd
    · apply t.rotate.rotate.no_two_bottom_legs hdiag
      rw [t.rotate.rotated_corner_turns.1, t.rotate.rotated_corner_turns.2.1,
        t.rotated_corner_turns.2.2, t.rotated_corner_turns.1, c, hd]
      decide
    · apply t.rotate.no_two_bottom_legs hleft
      rw [t.rotated_corner_turns.1, t.rotated_corner_turns.2.1, hd, a]
      decide
  · exact Or.inr h

end CornerIndexedTiling

end A389392

open OMA.S_oeis_a389392

namespace A389392
namespace CornerIndexedTiling

private theorem split_diagonal_lengths {n a b k c e : ℤ}
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hn : a + b + k < n)
    (hcover : ∀ (d : Fin 2) (x y : ℤ), 0 ≤ x → 0 ≤ y → x + y ≤ n - d.val - 1 →
      let A := x < a ∧ x + y ≤ c - d.val - 1
      let B := a ≤ x ∧ x < a + b ∧ x + y ≤ e - d.val - 1
      let C := a + b ≤ x ∧ y < k
      let D := k ≤ y ∧ c - d.val ≤ x + y
      (A ∨ B ∨ C ∨ D) ∧ ¬ (B ∧ D)) :
    c = a + b + k ∧ e = a + b + k := by
  have hbelow := hcover 1 (a + b - 1) (k - 1) (by omega) (by omega) (by norm_num; omega)
  have hright := hcover 0 (a + b) k (by omega) (by omega) (by norm_num; omega)
  have hleftUp := hcover 0 (a + b - 1) k (by omega) (by omega) (by norm_num; omega)
  have hleftDown := hcover 1 (a + b - 1) k (by omega) (by omega) (by norm_num; omega)
  norm_num at hbelow hright hleftUp hleftDown
  omega

set_option maxHeartbeats 1000000 in
/-- In the unreflected bottom orientation, the four shapes come from
splitting one tile in the three-leg construction. -/
theorem split_family_of_440 {n : ℕ} (t : CornerIndexedTiling n)
    (hbottom : t.bottom) (h₀ : t.turn 0 = 4) (h₃ : t.turn 3 = 4) (h₁ : t.turn 1 = 0) :
    ∃ a b k l : ℕ, 0 < a ∧ 0 < b ∧ 0 < k ∧ 0 < l ∧ n = a + b + k + l ∧
      Finset.univ.image t.shape =
        {(a + b + k, a), (b + k, b), (k + l, k), (l + a + b, l)} := by
  have hmost := t.fourth_meets_at_most_one_side
  have hleft : ¬ t.rotate.bottom := fun h => hmost.1 ⟨hbottom, t.rotate_bottom_iff_left.mp h⟩
  have hdiag : ¬ t.rotate.rotate.bottom := fun h =>
    hmost.2.2 ⟨t.rotate_left_iff_diagonal.mp (t.rotate.rotate_bottom_iff_left.mp h), hbottom⟩
  have ho := origin_face_placement (t.shortShape 0).1 (t.shortShape 0).2.1
    _ _ (t.inside 0) (by simpa [upFace] using t.origin)
  have hr := right_corner_placement (t.shortShape 1).1 (t.shortShape 1).2.1
    _ _ (t.inside 1) (by simpa [upFace] using t.right)
  have ht := top_corner_placement (t.shortShape 2).1 (t.shortShape 2).2.1
    _ _ (t.inside 2) (by simpa [upFace] using t.top)
  obtain ⟨_, hs₀⟩ := ho.resolve_left (by simp [h₀])
  obtain ⟨_, hs₁⟩ := hr.resolve_left (by simp [h₁])
  obtain ⟨h₂val, hs₂⟩ := ht.resolve_left (by
    rintro ⟨h₂val, _⟩
    have h₂ : t.turn 2 = 4 := Fin.ext h₂val
    apply t.rotate.rotate.no_two_bottom_legs hdiag
    rw [t.rotate.rotated_corner_turns.1, t.rotate.rotated_corner_turns.2.1,
      t.rotated_corner_turns.2.2, t.rotated_corner_turns.1, h₁, h₂]
    decide)
  have h₂ : t.turn 2 = 2 := Fin.ext h₂val
  have heLeft := t.rotate.bottom_length_of_no_fourth hleft
  have heDiag := t.rotate.rotate.bottom_length_of_no_fourth hdiag
  simp only [t.rotated_corner_turns.1, t.rotated_corner_turns.2.1, t.rotated_corner_turns.2.2,
    t.rotate.rotated_corner_turns.1, t.rotate.rotated_corner_turns.2.1,
    t.rotated_corner_shapes.1, t.rotated_corner_shapes.2.1, t.rotated_corner_shapes.2.2,
    t.rotate.rotated_corner_shapes.1, t.rotate.rotated_corner_shapes.2.1] at heLeft heDiag
  simp [h₀, h₁, h₂] at heLeft heDiag
  have hjoin := t.bottom_joins hbottom
  dsimp only at hjoin
  obtain ⟨_, _, hstart, hend⟩ := hjoin.1
  rw [h₃, h₀, hs₀] at hstart
  rw [h₃, h₁, hs₁] at hend
  change (t.shift 3).1 = 0 + (t.shape 0).2 at hstart
  change (t.shift 3).1 + (t.shape 3).2 = (n : ℤ) - (t.shape 1).1 at hend
  obtain ⟨x₃, hx₃⟩ := hbottom
  have hregion := (covers_iff_face_region (t.shortShape 3).1 (t.shortShape 3).2.1 _ _ 0 x₃ 0).mp
    (by simpa [upFace] using hx₃)
  have hshift := (bottom_contact_footprint (t.shortShape 3).1 (t.shortShape 3).2.1
    _ _ (t.inside 3) x₃ hregion).1
  simp [h₃] at hshift
  have hs₃ : t.shift 3 = (((t.shape 0).2 : ℤ), ((t.shape 3).1 : ℤ)) :=
    Prod.ext (by omega) hshift
  let a := (t.shape 0).2
  let b := (t.shape 3).2
  let k := (t.shape 1).2
  let l := (t.shape 2).2
  let c := (t.shape 0).1
  let e : ℤ := (a : ℤ) + (t.shape 3).1
  have hshort0 := t.shortShape 0
  have hshort1 := t.shortShape 1
  have hshort2 := t.shortShape 2
  have hshort3 := t.shortShape 3
  have hlength : (c : ℤ) = (a : ℤ) + b + k ∧ e = (a : ℤ) + b + k := by
    apply split_diagonal_lengths (n := n)
      (by dsimp [a]; omega) (by dsimp [b]; omega) (by dsimp [k]; omega)
      (by dsimp [a, b, k]; omega)
    intro d x y hx hy hsum
    have hp := boardFace_iff_index.mpr ⟨d, x, y, hx, hy, hsum, rfl⟩
    have hc := t.uniqueCover _ hp
    have he (j : Fin 4) := covers_iff_face_region (t.shortShape j).1
      (t.shortShape j).2.1 (t.turn j) (t.shift j) d x y
    simp only [he] at hc
    have ha : (tileFaceRegion (t.shape 0) (t.turn 0) (t.shift 0) d).contains x y ↔
        (x < a ∧ x + y ≤ (c : ℤ) - d.val - 1) := by
      rw [h₀, hs₀, four_footprint]
      dsimp [a, c]
      omega
    have hb : (tileFaceRegion (t.shape 3) (t.turn 3) (t.shift 3) d).contains x y ↔
        ((a : ℤ) ≤ x ∧ x < (a : ℤ) + b ∧ x + y ≤ e - d.val - 1) := by
      rw [h₃, hs₃, four_footprint]
      dsimp [a, b, e]
      omega
    have hk : (tileFaceRegion (t.shape 1) (t.turn 1) (t.shift 1) d).contains x y ↔
        ((a : ℤ) + b ≤ x ∧ y < k) := by
      rw [h₁, hs₁, zero_footprint]
      dsimp [a, b, k]
      omega
    have hl : (tileFaceRegion (t.shape 2) (t.turn 2) (t.shift 2) d).contains x y ↔
        ((k : ℤ) ≤ y ∧ (c : ℤ) - d.val ≤ x + y) := by
      rw [h₂, hs₂, two_footprint]
      dsimp [k, c]
      omega
    obtain ⟨j, hj, hu⟩ := hc
    dsimp only
    constructor
    · fin_cases j
      · exact Or.inl (ha.mp hj)
      · exact Or.inr (Or.inr (Or.inl (hk.mp hj)))
      · exact Or.inr (Or.inr (Or.inr (hl.mp hj)))
      · exact Or.inr (Or.inl (hb.mp hj))
    · rintro ⟨hb', hl'⟩
      exact (by decide : (3 : Fin 4) ≠ 2) ((hu 3 (hb.mpr hb')).trans (hu 2 (hl.mpr hl')).symm)
  have hsum : n = a + b + k + l := by
    dsimp [c, a, b, k, l] at hlength ⊢
    clear * - hlength heLeft
    omega
  have hshape0 : t.shape 0 = (a + b + k, a) :=
    Prod.ext (by dsimp [c] at hlength; exact_mod_cast hlength.1) rfl
  have hshape3 : t.shape 3 = (b + k, b) :=
    Prod.ext (by dsimp [e] at hlength; omega) rfl
  have hshape1 : t.shape 1 = (k + l, k) :=
    Prod.ext (by
      dsimp [a, b, k, l] at hsum ⊢
      clear * - hsum hstart hend
      omega) rfl
  have hshape2 : t.shape 2 = (l + a + b, l) :=
    Prod.ext (by
      dsimp [a, b, k, l] at hsum ⊢
      clear * - hsum heDiag
      omega) rfl
  refine ⟨a, b, k, l, hshort0.1, hshort3.1, hshort1.1, hshort2.1, hsum, ?_⟩
  ext p
  simp [Fin.exists_fin_succ, eq_comm, hshape0, hshape1, hshape2, hshape3]
  clear * - p
  tauto

end CornerIndexedTiling
end A389392

open OMA.S_oeis_a389392

namespace A389392
namespace CornerIndexedTiling

private theorem transpose_cover {b s : ℕ} (hs : 0 < s) (hb : s < b)
    (turn : Fin 6) (shift : Point) (d : Fin 2) (x y : ℤ) :
    covers (b, s) (transposeTurn turn) (transposeShift (b, s) turn shift)
        (3 * x + d.val + 1, 3 * y + d.val + 1) ↔
      covers (b, s) turn shift (3 * y + d.val + 1, 3 * x + d.val + 1) :=
  (covers_iff_face_region hs hb _ _ _ _ _).trans
    ((transpose_face_region (b, s) turn shift d x y).trans
      (covers_iff_face_region hs hb _ _ _ _ _).symm)

private def transposeIndex : Fin 4 ≃ Fin 4 := Equiv.swap 1 2

/-- Swapping the board coordinates exchanges the right and top corners. -/
def transpose {n : ℕ} (t : CornerIndexedTiling n) : CornerIndexedTiling n := by
  let e := transposeIndex
  let shape j := t.shape (e j)
  let turn j := transposeTurn (t.turn (e j))
  let shift j := transposeShift (shape j) (t.turn (e j)) (t.shift (e j))
  have short j := t.shortShape (e j)
  have cover (j : Fin 4) (d : Fin 2) (x y : ℤ) :
      covers (shape j) (turn j) (shift j) (3*x+d.val+1, 3*y+d.val+1) ↔
        covers (t.shape (e j)) (t.turn (e j)) (t.shift (e j))
          (3*y+d.val+1, 3*x+d.val+1) :=
    transpose_cover (short j).1 (short j).2.1 _ _ d x y
  have e₀ : e 0 = 0 := by decide
  have e₁ : e 1 = 2 := by decide
  have e₂ : e 2 = 1 := by decide
  refine ⟨shape, turn, shift, short, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    apply face_containment_implies_vertices (short j).1 (short j).2.1
    intro d x y h
    have hcover := (cover j d x y).mp ((covers_iff_face_region (short j).1 (short j).2.1 _ _ _ _ _).mpr h)
    have hboard := covered_index_in_board (short j).1 (short j).2.1 _ _ (t.inside (e j)) d y x hcover
    obtain ⟨f, a, b, ha, hb, hs, he⟩ := boardFace_iff_index.mp hboard
    rw [Prod.mk.injEq] at he
    exact (boardIndexRegion_contains n d x y).mpr (by omega)
  · intro p hp
    obtain ⟨d, x, y, hx, hy, hsum, rfl⟩ := boardFace_iff_index.mp hp
    have hswap : BoardFace n (3 * y + d.val + 1, 3 * x + d.val + 1) := boardFace_iff_index.mpr ⟨d, y, x, hy, hx, by omega, rfl⟩
    obtain ⟨j, hj, hu⟩ := t.uniqueCover _ hswap
    refine ⟨e.symm j, (cover _ _ _ _).mpr ?_, fun k hk => e.injective ?_⟩
    · simpa only [Equiv.apply_symm_apply] using hj
    · simpa only [Equiv.apply_symm_apply] using hu (e k) ((cover _ _ _ _).mp hk)
  · simpa [upFace, e₀] using (cover 0 0 0 0).mpr (by simpa [upFace, e₀] using t.origin)
  · simpa [upFace] using (cover 1 0 ((n : ℤ) - 1) 0).mpr (by simpa [upFace, e₁] using t.top)
  · simpa [upFace] using (cover 2 0 0 ((n : ℤ) - 1)).mpr (by simpa [upFace, e₂] using t.right)

private theorem transpose_data {n : ℕ} (t : CornerIndexedTiling n) :
    t.transpose.turn 0 = transposeTurn (t.turn 0) ∧
    t.transpose.turn 2 = transposeTurn (t.turn 1) ∧
    t.transpose.turn 3 = transposeTurn (t.turn 3) ∧
    t.transpose.shape 3 = t.shape 3 ∧
    t.transpose.shift 3 = transposeShift (t.shape 3) (t.turn 3) (t.shift 3) := by
  have e₀ : transposeIndex 0 = 0 := by decide
  have e₂ : transposeIndex 2 = 1 := by decide
  have e₃ : transposeIndex 3 = 3 := by decide
  simp [transpose, e₀, e₂, e₃]

private theorem transpose_left_of_bottom {n : ℕ} (t : CornerIndexedTiling n)
    (h : t.bottom) : t.transpose.left := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨_, _, hr, hs, hp⟩ := t.transpose_data
  refine ⟨x, ?_⟩
  rw [hs, hr, hp]
  simpa [upFace] using (transpose_cover (t.shortShape 3).1 (t.shortShape 3).2.1
    (t.turn 3) (t.shift 3) 0 0 x).mpr (by simpa [upFace] using hx)

private theorem same_shape_image (f g : Fin 4 → Shape)
    (h : ∀ s, (∃ j, f j = s) ↔ ∃ j, g j = s) :
    Finset.univ.image f = Finset.univ.image g := by
  ext s
  simpa using h s

private theorem transpose_shape_image {n : ℕ} (t : CornerIndexedTiling n) :
    Finset.univ.image t.transpose.shape = Finset.univ.image t.shape := by
  apply same_shape_image
  intro s
  change (∃ j, t.shape (transposeIndex j) = s) ↔ ∃ j, t.shape j = s
  exact ⟨fun ⟨j, hj⟩ => ⟨transposeIndex j, hj⟩,
    fun ⟨j, hj⟩ => ⟨transposeIndex.symm j, by simpa using hj⟩⟩

private theorem rotate_shape_image {n : ℕ} (t : CornerIndexedTiling n) :
    Finset.univ.image t.rotate.shape = Finset.univ.image t.shape := by
  obtain ⟨h₀, h₁, h₂⟩ := t.rotated_corner_shapes
  have h₃ := t.rotate_fourth_data.1
  apply same_shape_image
  intro s
  simp only [Fin.exists_fin_succ, Fin.exists_fin_zero, or_false]
  change (t.rotate.shape 0 = s ∨ t.rotate.shape 1 = s ∨
    t.rotate.shape 2 = s ∨ t.rotate.shape 3 = s) ↔ _
  rw [h₀, h₁, h₂, h₃]
  tauto

private theorem split_family_of_bottom {n : ℕ} (t : CornerIndexedTiling n) (hb : t.bottom) :
    ∃ a b k l : ℕ, 0 < a ∧ 0 < b ∧ 0 < k ∧ 0 < l ∧ n = a + b + k + l ∧
      Finset.univ.image t.shape =
        {(a + b + k, a), (b + k, b), (k + l, k), (l + a + b, l)} := by
  rcases t.split_bottom_turns hb with ⟨h₀, h₃, h₁⟩ | ⟨h₀, h₃, h₁⟩
  · have hbottom := t.transpose.rotate_bottom_iff_left.mpr (t.transpose_left_of_bottom hb)
    obtain ⟨ht₀, ht₂, ht₃, _, _⟩ := t.transpose_data
    obtain ⟨hr₀, hr₁, _⟩ := t.transpose.rotated_corner_turns
    have hr₃ := t.transpose.rotate_fourth_data.2.1
    have h440 : t.transpose.rotate.turn 0 = 4 ∧ t.transpose.rotate.turn 3 = 4 ∧
        t.transpose.rotate.turn 1 = 0 := by
      rw [hr₀, hr₁, hr₃, ht₀, ht₂, ht₃, h₀, h₁, h₃]
      decide
    simpa only [rotate_shape_image, transpose_shape_image] using
      t.transpose.rotate.split_family_of_440 hbottom h440.1 h440.2.1 h440.2.2
  · exact t.split_family_of_440 hb h₀ h₃ h₁

/-- Every short four-tile cover has a shape set from the split construction. -/
theorem split_family {n : ℕ} (t : CornerIndexedTiling n) :
    ∃ a b k l : ℕ, 0 < a ∧ 0 < b ∧ 0 < k ∧ 0 < l ∧ n = a + b + k + l ∧
      Finset.univ.image t.shape =
        {(a + b + k, a), (b + k, b), (k + l, k), (l + a + b, l)} := by
  rcases t.fourth_meets_some_side with hb | hl | hd
  · exact t.split_family_of_bottom hb
  · simpa only [rotate_shape_image] using
      t.rotate.split_family_of_bottom (t.rotate_bottom_iff_left.mpr hl)
  · simpa only [rotate_shape_image] using t.rotate.rotate.split_family_of_bottom
      (t.rotate.rotate_bottom_iff_left.mpr (t.rotate_left_iff_diagonal.mpr hd))

end CornerIndexedTiling
end A389392

open OMA.S_oeis_a389392

namespace A389392

private theorem cover_zero {h k l : ℕ} (hk : 0 < k) (hl : 0 < l) (p : Point) :
    covers (k + l, k) 0 (h, 0) p ↔
      3 * (h : ℤ) ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 3 * (k : ℤ) ∧
        p.1 + p.2 ≤ 3 * ((h : ℤ) + k + l) := by
  rw [covers, Fin.forall_fin_succ]
  simp [Fin.forall_fin_succ, corners, place, leftOf]
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  have hl' : (0 : ℤ) < l := by exact_mod_cast hl
  constructor <;> rintro ⟨h₁, h₂, h₃, h₄⟩ <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

private theorem cover_four_shift {b c : ℕ} (hb : 0 < b) (hc : 0 < c)
    (a : ℤ) (p : Point) :
    covers (b + c, b) 4 (a, (b : ℤ) + c) p ↔
      3 * a ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 ≤ 3 * (a + b) ∧
        p.1 + p.2 ≤ 3 * (a + b + c) := by
  rw [covers, Fin.forall_fin_succ]
  simp [Fin.forall_fin_succ, corners, place, rotate, leftOf, Function.iterate_succ_apply']
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  have hc' : (0 : ℤ) < c := by exact_mod_cast hc
  constructor <;> rintro ⟨h₁, h₂, h₃, h₄⟩ <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

private theorem cover_four {h k : ℕ} (hh : 0 < h) (hk : 0 < k) (p : Point) :
    covers (h + k, h) 4 (0, (h : ℤ) + k) p ↔
      0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 ≤ 3 * (h : ℤ) ∧ p.1 + p.2 ≤ 3 * ((h : ℤ) + k) := by
  simpa using cover_four_shift hh hk 0 p

private theorem cover_two {h k l : ℕ} (hh : 0 < h) (hl : 0 < l) (p : Point) :
    covers (l + h, l) 2 ((l : ℤ) + h, k) p ↔
      0 ≤ p.1 ∧ 3 * (k : ℤ) ≤ p.2 ∧
        3 * ((h : ℤ) + k) ≤ p.1 + p.2 ∧
        p.1 + p.2 ≤ 3 * ((h : ℤ) + k + l) := by
  rw [covers, Fin.forall_fin_succ]
  simp [Fin.forall_fin_succ, corners, place, rotate, leftOf, Function.iterate_succ_apply']
  have hh' : (0 : ℤ) < h := by exact_mod_cast hh
  have hl' : (0 : ℤ) < l := by exact_mod_cast hl
  constructor <;> rintro ⟨h₁, h₂, h₃, h₄⟩ <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-- All vertices of the three placements lie inside the board. -/
theorem three_tiles_inBoard (h k l : ℕ) (i : Fin 4) :
    inBoard (h + k + l) (place 4 (0, (h : ℤ) + k) (corners (h + k, h) i)) ∧
    inBoard (h + k + l) (place 0 (h, 0) (corners (k + l, k) i)) ∧
    inBoard (h + k + l) (place 2 ((l : ℤ) + h, k) (corners (l + h, l) i)) := by
  fin_cases i <;>
    norm_num [inBoard, place, corners, rotate, Function.iterate_succ_apply'] <;> omega

/-- The three placements cover every board face exactly once. -/
theorem three_tiles {h k l : ℕ} (hh : 0 < h) (hk : 0 < k) (hl : 0 < l)
    (p : Point) (hp : BoardFace (h + k + l) p) :
    let A := covers (h + k, h) 4 (0, (h : ℤ) + k) p
    let B := covers (k + l, k) 0 (h, 0) p
    let C := covers (l + h, l) 2 ((l : ℤ) + h, k) p
    (A ∧ ¬ B ∧ ¬ C) ∨ (B ∧ ¬ A ∧ ¬ C) ∨ (C ∧ ¬ A ∧ ¬ B) := by
  dsimp only
  rw [cover_four hh hk, cover_zero hk hl, cover_two hh hl]
  obtain ⟨x, y, d, rfl, hx, hy, hsum⟩ := hp
  fin_cases d <;> norm_num at hx hy hsum ⊢ <;> omega

/-- After a split, all four placements still lie inside the board. -/
theorem split_tiles_inBoard (a b c d : ℕ) (i : Fin 4) :
    inBoard (a + b + c + d)
      (place 4 (0, (a : ℤ) + b + c) (corners (a + b + c, a) i)) ∧
    inBoard (a + b + c + d)
      (place 4 (a, (b : ℤ) + c) (corners (b + c, b) i)) ∧
    inBoard (a + b + c + d)
      (place 0 ((a : ℤ) + b, 0) (corners (c + d, c) i)) ∧
    inBoard (a + b + c + d)
      (place 2 ((d : ℤ) + (a + b), c) (corners (d + (a + b), d) i)) := by
  fin_cases i <;>
    norm_num [inBoard, place, corners, rotate, Function.iterate_succ_apply'] <;> omega

/-- Splitting the first tile divides its face set into two parts
while preserving the coverage of the other two placements. -/
theorem split_tiles {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (p : Point) (hp : BoardFace (a + b + c + d) p) :
    let A := covers (a + b + c, a) 4 (0, (a : ℤ) + b + c) p
    let B := covers (b + c, b) 4 (a, (b : ℤ) + c) p
    let C := covers (c + d, c) 0 ((a : ℤ) + b, 0) p
    let D := covers (d + (a + b), d) 2 ((d : ℤ) + (a + b), c) p
    (A ∧ ¬ B ∧ ¬ C ∧ ¬ D) ∨ (B ∧ ¬ A ∧ ¬ C ∧ ¬ D) ∨
      (C ∧ ¬ A ∧ ¬ B ∧ ¬ D) ∨ (D ∧ ¬ A ∧ ¬ B ∧ ¬ C) := by
  dsimp only
  have hab : 0 < a + b := by omega
  have hbc : 0 < b + c := by omega
  rw [show a + b + c = a + (b + c) by omega,
    show (a : ℤ) + b + c = (a : ℤ) + ((b + c : ℕ) : ℤ) by push_cast; ring,
    show (a : ℤ) + b = ((a + b : ℕ) : ℤ) by push_cast; rfl,
    cover_four ha hbc, cover_four_shift hb hc, cover_zero hc hd, cover_two hab hd]
  obtain ⟨x, y, e, rfl, hx, hy, hsum⟩ := hp
  fin_cases e <;> norm_num at hx hy hsum ⊢ <;> omega

private theorem tiles_of_indexed {n count : ℕ} (shape : Fin count → Shape)
    (turn : Fin count → Fin 6) (shift : Fin count → Point)
    (hinj : Function.Injective shape)
    (hboard : ∀ j i, inBoard n (place (turn j) (shift j) (corners (shape j) i)))
    (hcover : ∀ p, BoardFace n p → ∃! j, covers (shape j) (turn j) (shift j) p) :
    tiles n (Finset.univ.image shape) := by
  classical
  let index (s : Finset.univ.image shape) := Classical.choose (Finset.mem_image.mp s.property)
  have hindex (s : Finset.univ.image shape) : shape (index s) = s.val :=
    (Classical.choose_spec (Finset.mem_image.mp s.property)).2
  refine ⟨fun s => turn (index s), fun s => shift (index s), ?_, ?_⟩
  · intro s i
    rw [← hindex s]
    exact hboard (index s) i
  · intro p hp
    obtain ⟨j, hj, hunique⟩ := hcover p hp
    let s : Finset.univ.image shape := ⟨shape j, Finset.mem_image.mpr ⟨j, by simp, rfl⟩⟩
    have hs : index s = j := hinj (hindex s)
    refine ⟨s, ?_, ?_⟩
    · simpa only [hs] using hj
    · intro t ht
      have h' : covers (shape (index t)) (turn (index t)) (shift (index t)) p := by
        simpa only [hindex t] using ht
      apply Subtype.ext
      exact (hindex t).symm.trans (congrArg shape (hunique _ h'))

/-- The split family gives a tiling in the exact shape-set definition. -/
theorem split_family_tiles {a b c d : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hcard : ({(a + b + c, a), (b + c, b), (c + d, c), (d + (a + b), d)} :
      Finset Shape).card = 4) :
    tiles (a + b + c + d) {(a + b + c, a), (b + c, b), (c + d, c), (d + (a + b), d)} := by
  let shape : Fin 4 → Shape := ![(a + b + c, a), (b + c, b), (c + d, c), (d + (a + b), d)]
  let turn : Fin 4 → Fin 6 := ![4, 4, 0, 2]
  let shift : Fin 4 → Point := ![(0, (a : ℤ) + b + c), (a, (b : ℤ) + c),
    ((a : ℤ) + b, 0), ((d : ℤ) + (a + b), c)]
  have himage : Finset.univ.image shape =
      {(a + b + c, a), (b + c, b), (c + d, c), (d + (a + b), d)} := by
    ext s
    simp [shape, Fin.exists_fin_succ, eq_comm]
  have hinj : Function.Injective shape := by
    have h : (Finset.univ.image shape).card = (Finset.univ : Finset (Fin 4)).card := by
      simpa only [himage, Finset.card_univ, Fintype.card_fin] using hcard
    intro i j hij
    exact (Finset.card_image_iff.mp h) (by simp) (by simp) hij
  rw [← himage]
  apply tiles_of_indexed shape turn shift hinj
  · intro j i
    have h := split_tiles_inBoard a b c d i
    fin_cases j <;> norm_num [shape, turn, shift] <;> tauto
  · intro p hp
    have h := split_tiles ha hb hc hd p hp
    dsimp only at h
    simp [shape, turn, shift, ExistsUnique, Fin.exists_fin_succ, Fin.forall_fin_succ]
    tauto

private theorem covers_translate_up (shape : Shape) (turn : Fin 6)
    (x y t : ℤ) (p : Point) :
    covers shape turn (x, y + t) p ↔ covers shape turn (x, y) (p.1, p.2 - 3 * t) := by
  unfold covers
  apply forall_congr'
  intro i
  simp only [place, leftOf]
  ring_nf

/-- Adding a bottom trapezoid and translating the three inner tiles
covers the larger board exactly once. -/
theorem full_side_tiles {h k l t : ℕ}
    (hh : 0 < h) (hk : 0 < k) (hl : 0 < l) (ht : 0 < t)
    (p : Point) (hp : BoardFace (t + (h + k + l)) p) :
    let A := covers (h + k, h) 4 (0, (h : ℤ) + k + t) p
    let B := covers (k + l, k) 0 (h, t) p
    let C := covers (l + h, l) 2 ((l : ℤ) + h, (k : ℤ) + t) p
    let D := covers (t + (h + k + l), t) 0 (0, 0) p
    (A ∧ ¬ B ∧ ¬ C ∧ ¬ D) ∨ (B ∧ ¬ A ∧ ¬ C ∧ ¬ D) ∨
      (C ∧ ¬ A ∧ ¬ B ∧ ¬ D) ∨ (D ∧ ¬ A ∧ ¬ B ∧ ¬ C) := by
  dsimp only
  have hm : 0 < h + k + l := by omega
  have hbase := cover_zero (h := 0) ht hm p
  simp only [Nat.cast_zero] at hbase
  have hbottom := covers_translate_up (k + l, k) 0 h 0 t p
  simp only [zero_add] at hbottom
  rw [covers_translate_up (h + k, h) 4 0 ((h : ℤ) + k) t p, hbottom,
    covers_translate_up (l + h, l) 2 ((l : ℤ) + h) k t p,
    cover_four hh hk, cover_zero hk hl, cover_two hh hl, hbase]
  obtain ⟨x, y, e, rfl, hx, hy, hsum⟩ := hp
  fin_cases e <;> norm_num at hx hy hsum ⊢ <;> omega

private theorem full_side_inBoard (h k l t : ℕ) (i : Fin 4) :
    inBoard (t + (h + k + l))
      (place 4 (0, (h : ℤ) + k + t) (corners (h + k, h) i)) ∧
    inBoard (t + (h + k + l))
      (place 0 (h, t) (corners (k + l, k) i)) ∧
    inBoard (t + (h + k + l))
      (place 2 ((l : ℤ) + h, (k : ℤ) + t) (corners (l + h, l) i)) ∧
    inBoard (t + (h + k + l))
      (place 0 (0, 0) (corners (t + (h + k + l), t) i)) := by
  fin_cases i <;>
    norm_num [inBoard, place, corners, rotate, Function.iterate_succ_apply'] <;> omega

/-- The full-side family gives a tiling in the exact shape-set definition. -/
theorem full_side_family_tiles {h k l t : ℕ}
    (hh : 0 < h) (hk : 0 < k) (hl : 0 < l) (ht : 0 < t)
    (hcard : ({(h + k, h), (k + l, k), (l + h, l), (t + (h + k + l), t)} :
      Finset Shape).card = 4) :
    tiles (t + (h + k + l)) {(h + k, h), (k + l, k), (l + h, l), (t + (h + k + l), t)} := by
  let shape : Fin 4 → Shape := ![(h + k, h), (k + l, k), (l + h, l), (t + (h + k + l), t)]
  let turn : Fin 4 → Fin 6 := ![4, 0, 2, 0]
  let shift : Fin 4 → Point := ![(0, (h : ℤ) + k + t), (h, t),
    ((l : ℤ) + h, (k : ℤ) + t), (0, 0)]
  have himage : Finset.univ.image shape =
      {(h + k, h), (k + l, k), (l + h, l), (t + (h + k + l), t)} := by
    ext s
    simp [shape, Fin.exists_fin_succ, eq_comm]
  have hinj : Function.Injective shape := by
    have h : (Finset.univ.image shape).card = (Finset.univ : Finset (Fin 4)).card := by
      simpa only [himage, Finset.card_univ, Fintype.card_fin] using hcard
    intro i j hij
    exact (Finset.card_image_iff.mp h) (by simp) (by simp) hij
  rw [← himage]
  apply tiles_of_indexed shape turn shift hinj
  · intro j i
    have h := full_side_inBoard h k l t i
    fin_cases j <;> norm_num [shape, turn, shift] <;> tauto
  · intro p hp
    have h := full_side_tiles hh hk hl ht p hp
    dsimp only at h
    simp [shape, turn, shift, ExistsUnique, Fin.exists_fin_succ, Fin.forall_fin_succ]
    tauto

end A389392

namespace A389392

/-- Shapes obtained by splitting the tile with leg a+b into legs a and b. -/
def splitShapes (a b c d : ℕ) : Finset (ℕ × ℕ) :=
  {(a + b + c, a), (b + c, b), (c + d, c), (d + a + b, d)}

def degenerate (a b c d : ℕ) : Prop :=
  (a = c ∧ d = a + b) ∨ (a = d ∧ a = c) ∨ (b = c ∧ b = d) ∨
    (b = d ∧ c = a + b) ∨ (c = d ∧ c = a + b)

/-- Precisely the listed equalities cause fewer than four distinct shapes. -/
theorem split_card_four_iff {a b c d : ℕ} (ha : 0 < a) :
    (splitShapes a b c d).card = 4 ↔ ¬ degenerate a b c d := by
  let entries : List (ℕ × ℕ) := [(a + b + c, a), (b + c, b),
    (c + d, c), (d + a + b, d)]
  have hentries : splitShapes a b c d = (entries : Multiset (ℕ × ℕ)).toFinset := by
    ext p
    simp [splitShapes, entries]
  rw [hentries]
  change ((entries : Multiset (ℕ × ℕ)).toFinset.card =
    (entries : Multiset (ℕ × ℕ)).card) ↔ ¬ degenerate a b c d
  rw [Multiset.toFinset_card_eq_card_iff_nodup]
  change entries.Nodup ↔ _
  simp [entries, degenerate, List.nodup_cons]
  omega

theorem split_alternating (a b : ℕ) :
    splitShapes a b a b = splitShapes b a b a := by
  ext p
  simp [splitShapes, Nat.add_comm, Nat.add_left_comm,
    or_comm, or_left_comm, or_assoc]

set_option maxHeartbeats 2000000 in
/-- A collision between different positive descriptions exchanges the
alternating parameters of the form (a,b,a,b). -/
theorem split_collision {a b c d A B C D : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hA : 0 < A) (hB : 0 < B) (hD : 0 < D)
    (hvalid : ¬ degenerate a b c d)
    (hn : a + b + c + d = A + B + C + D)
    (he : splitShapes a b c d = splitShapes A B C D) :
    (a = A ∧ b = B ∧ c = C ∧ d = D) ∨
      (a = c ∧ b = d ∧ A = b ∧ B = a ∧ C = b ∧ D = a) := by
  have hmem (p : ℕ × ℕ) (hp : p ∈ splitShapes a b c d) :
      p = (A + B + C, A) ∨ p = (B + C, B) ∨ p = (C + D, C) ∨
        p = (D + A + B, D) := by
    rw [he] at hp
    simpa [splitShapes] using hp
  have h₁ := hmem (a + b + c, a) (by simp [splitShapes])
  have h₂ := hmem (b + c, b) (by simp [splitShapes])
  have h₃ := hmem (c + d, c) (by simp [splitShapes])
  have h₄ := hmem (d + a + b, d) (by simp [splitShapes])
  simp only [Prod.mk.injEq] at h₁ h₂ h₃ h₄
  unfold degenerate at hvalid
  rcases h₁ with h₁ | h₁ | h₁ | h₁ <;>
    rcases h₂ with h₂ | h₂ | h₂ | h₂ <;>
    rcases h₃ with h₃ | h₃ | h₃ | h₃ <;>
    rcases h₄ with h₄ | h₄ | h₄ | h₄ <;> omega

end A389392

open OMA.S_oeis_a389392

namespace A389392

def fullShapes (n h k l t : ℕ) : Finset Shape :=
  {(n, t), (h + k, h), (k + l, k), (l + h, l)}

def SplitFamily (n : ℕ) (shapes : Finset Shape) : Prop :=
  ∃ a b k l : ℕ, 0 < a ∧ 0 < b ∧ 0 < k ∧ 0 < l ∧ n = a + b + k + l ∧
    shapes = splitShapes a b k l

def FullFamily (n : ℕ) (shapes : Finset Shape) : Prop :=
  ∃ h k l t : ℕ, 0 < h ∧ 0 < k ∧ 0 < l ∧ 0 < t ∧ n = t + (h + k + l) ∧
    shapes = fullShapes n h k l t

theorem families_disjoint {n : ℕ} {shapes : Finset Shape} :
    SplitFamily n shapes → ¬ FullFamily n shapes := by
  rintro ⟨a, b, k, l, ha, hb, hk, hl, hn, rfl⟩ ⟨h, i, j, t, _, _, _, _, _, he⟩
  have hm : (n, t) ∈ splitShapes a b k l := by rw [he]; simp [fullShapes]
  simp only [splitShapes, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hm
  omega

private theorem shape_bounds {n : ℕ} {s : Shape} :
    s ∈ shapesUpTo n ↔ s.1 ≤ n ∧ 0 < s.2 ∧ s.2 < s.1 := by
  simp [shapesUpTo]
  omega

/-- The exact shape-set predicate in the counting problem is the disjoint
union of the two geometric families, restricted to four distinct shapes. -/
theorem mem_tiling_shapes_iff {n : ℕ} {shapes : Finset Shape} [DecidablePred (tiles n)] :
    shapes ∈ ((shapesUpTo n).powersetCard 4).filter (tiles n) ↔
      shapes.card = 4 ∧ (SplitFamily n shapes ∨ FullFamily n shapes) := by
  classical
  simp only [Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨hsub, hcard⟩, htile⟩
    refine ⟨hcard, ?_⟩
    have hb s (hs : s ∈ shapes) := shape_bounds.mp (hsub hs)
    by_cases hfull : ∃ s ∈ shapes, s.1 = n
    · right
      obtain ⟨shape, turn, shift, himage, hin, hon⟩ := shape_set_indexed hcard htile
      have hmem j : shape j ∈ shapes := by
        rw [← himage]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      obtain ⟨s, hs, hsn⟩ := hfull
      rw [← himage, Finset.mem_image] at hs
      obtain ⟨j, _, rfl⟩ := hs
      obtain ⟨h, k, l, t, hh, hk, hl, ht, hn, he⟩ :=
        full_side_shape_family (fun i => (hb _ (hmem i)).2) hin hon j hsn
      exact ⟨h, k, l, t, hh, hk, hl, ht, hn, himage.symm.trans he⟩
    · left
      have hshort s (hs : s ∈ shapes) : 0 < s.2 ∧ s.2 < s.1 ∧ s.1 < n :=
        ⟨(hb s hs).2.1, (hb s hs).2.2, lt_of_le_of_ne (hb s hs).1 (fun he => hfull ⟨s, hs, he⟩)⟩
      obtain ⟨tiling, hset⟩ := short_shape_set_corner_indexed hcard hshort htile
      obtain ⟨a, b, k, l, ha, hb, hk, hl, hn, he⟩ := tiling.split_family
      exact ⟨a, b, k, l, ha, hb, hk, hl, hn, hset.symm.trans he⟩
  · rintro ⟨hcard, ⟨a, b, k, l, ha, hb, hk, hl, hn, rfl⟩ | ⟨h, k, l, t, hh, hk, hl, ht, hn, rfl⟩⟩
    · refine ⟨⟨?_, hcard⟩, ?_⟩
      · intro s hs
        simp only [splitShapes, Finset.mem_insert, Finset.mem_singleton] at hs
        apply shape_bounds.mpr
        rcases hs with rfl | rfl | rfl | rfl <;> dsimp <;> omega
      · subst n
        simpa only [splitShapes, Nat.add_assoc] using split_family_tiles ha hb hk hl
          (by simpa only [splitShapes, Nat.add_assoc] using hcard)
    · refine ⟨⟨?_, hcard⟩, ?_⟩
      · intro s hs
        simp only [fullShapes, Finset.mem_insert, Finset.mem_singleton] at hs
        apply shape_bounds.mpr
        rcases hs with rfl | rfl | rfl | rfl <;> dsimp <;> omega
      · subst n
        have he : fullShapes (t + (h + k + l)) h k l t =
            {(h + k, h), (k + l, k), (l + h, l), (t + (h + k + l), t)} := by
          ext s
          simp only [fullShapes, Finset.mem_insert, Finset.mem_singleton]
          tauto
        rw [he] at hcard ⊢
        exact full_side_family_tiles hh hk hl ht hcard

noncomputable def splitShapeSets (n : ℕ) : Finset (Finset Shape) := by
  classical
  exact ((shapesUpTo n).powersetCard 4).filter (SplitFamily n)

noncomputable def fullShapeSets (n : ℕ) : Finset (Finset Shape) := by
  classical
  exact ((shapesUpTo n).powersetCard 4).filter (FullFamily n)

/-- The counts of the two families add because only the full-side family
contains a shape whose long base is the side of the board. -/
theorem count_by_family (n : ℕ) :
    a n = (splitShapeSets n).card + (fullShapeSets n).card := by
  classical
  have hu : ((shapesUpTo n).powersetCard 4).filter (tiles n) =
      splitShapeSets n ∪ fullShapeSets n := by
    ext shapes
    rw [mem_tiling_shapes_iff]
    simp only [splitShapeSets, fullShapeSets, Finset.mem_union, Finset.mem_filter,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨hcard, hs | hf⟩
      · have hmem := (mem_tiling_shapes_iff (n := n)).mpr ⟨hcard, Or.inl hs⟩
        exact Or.inl ⟨(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hmem).1), hs⟩
      · have hmem := (mem_tiling_shapes_iff (n := n)).mpr ⟨hcard, Or.inr hf⟩
        exact Or.inr ⟨(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hmem).1), hf⟩
    · tauto
  have hd : Disjoint (splitShapeSets n) (fullShapeSets n) := by
    rw [Finset.disjoint_left]
    intro shapes hs hf
    exact families_disjoint (Finset.mem_filter.mp hs).2 (Finset.mem_filter.mp hf).2
  rw [a, hu, Finset.card_union_of_disjoint hd]

end A389392

open OMA.S_oeis_a389392

namespace A389392

/-- A full-side description contains four different shapes precisely
when the three inner legs are not all equal. -/
theorem full_card_four_iff {n h k l t : ℕ}
    (hh : 0 < h) (hk : 0 < k) (hl : 0 < l) (ht : 0 < t)
    (hn : n = t + (h + k + l)) :
    (fullShapes n h k l t).card = 4 ↔ ¬ (h = k ∧ k = l) := by
  let entries : List Shape := [(n, t), (h + k, h), (k + l, k), (l + h, l)]
  have he : fullShapes n h k l t = (entries : Multiset Shape).toFinset := by
    ext p
    simp [fullShapes, entries]
  rw [he]
  change ((entries : Multiset Shape).toFinset.card = (entries : Multiset Shape).card) ↔ _
  rw [Multiset.toFinset_card_eq_card_iff_nodup]
  change entries.Nodup ↔ _
  simp [entries, List.nodup_cons]
  omega

/-- The only changes of full-side parameters that preserve the set are
cyclic rotations of its three inner legs. -/
theorem full_shape_collision {n h k l t H K L T : ℕ}
    (hh : 0 < h) (hk : 0 < k) (hl : 0 < l) (ht : 0 < t)
    (hH : 0 < H) (_hK : 0 < K) (_hL : 0 < L) (hT : 0 < T)
    (hn : n = t + (h + k + l)) (hN : n = T + (H + K + L))
    (he : fullShapes n h k l t = fullShapes n H K L T) :
    t = T ∧ ((h = H ∧ k = K ∧ l = L) ∨ (h = K ∧ k = L ∧ l = H) ∨
      (h = L ∧ k = H ∧ l = K)) := by
  have hm (p : Shape) (hp : p ∈ fullShapes n h k l t) :
      p = (n, T) ∨ p = (H + K, H) ∨ p = (K + L, K) ∨ p = (L + H, L) := by
    rw [he] at hp
    simpa [fullShapes] using hp
  have ht' := hm (n, t) (by simp [fullShapes])
  have hh' := hm (h + k, h) (by simp [fullShapes])
  simp only [Prod.mk.injEq, true_and] at ht' hh'
  have htT : t = T := by omega
  exact ⟨htT, by omega⟩

theorem full_cyclic (n h k l t : ℕ) :
    fullShapes n h k l t = fullShapes n k l h t := by
  ext p
  simp only [fullShapes, Finset.mem_insert, Finset.mem_singleton]
  tauto

abbrev FourLengths := ℕ × ℕ × ℕ × ℕ

/-- Ordered positive compositions of the board side into four lengths. -/
def positiveLengths (n : ℕ) : Finset FourLengths :=
  let r := Finset.range (n + 1)
  (r ×ˢ r ×ˢ r ×ˢ r).filter fun (h, k, l, t) =>
    0 < h ∧ 0 < k ∧ 0 < l ∧ 0 < t ∧ n = t + (h + k + l)

theorem mem_positiveLengths {n h k l t : ℕ} :
    (h, k, l, t) ∈ positiveLengths n ↔
      0 < h ∧ 0 < k ∧ 0 < l ∧ 0 < t ∧ n = t + (h + k + l) := by
  simp only [positiveLengths, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact And.right
  · intro hp
    have hn := hp.2.2.2.2
    exact ⟨⟨by omega, by omega, by omega, by omega⟩, hp⟩

def fullLengths (n : ℕ) : Finset FourLengths :=
  (positiveLengths n).filter fun (h, k, l, _) => ¬ (h = k ∧ k = l)

theorem mem_fullLengths {n h k l t : ℕ} :
    (h, k, l, t) ∈ fullLengths n ↔
      (0 < h ∧ 0 < k ∧ 0 < l ∧ 0 < t ∧ n = t + (h + k + l)) ∧ ¬ (h = k ∧ k = l) := by
  simp only [fullLengths, Finset.mem_filter, mem_positiveLengths]

def fullLengthShapes (n : ℕ) (p : FourLengths) : Finset Shape :=
  fullShapes n p.1 p.2.1 p.2.2.1 p.2.2.2

theorem fullShapeSets_eq_image (n : ℕ) :
    fullShapeSets n = (fullLengths n).image (fullLengthShapes n) := by
  classical
  ext s
  rw [Finset.mem_image]
  change s ∈ (((shapesUpTo n).powersetCard 4).filter (FullFamily n)) ↔ _
  rw [Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨_, hc⟩, h, k, l, t, hh, hk, hl, ht, hn, rfl⟩
    exact ⟨(h, k, l, t), mem_fullLengths.mpr
      ⟨⟨hh, hk, hl, ht, hn⟩, (full_card_four_iff hh hk hl ht hn).mp hc⟩, rfl⟩
  · rintro ⟨⟨h, k, l, t⟩, hp, rfl⟩
    obtain ⟨⟨hh, hk, hl, ht, hn⟩, hv⟩ := mem_fullLengths.mp hp
    have hcard := (full_card_four_iff hh hk hl ht hn).mpr hv
    have hf : FullFamily n (fullLengthShapes n (h, k, l, t)) :=
      ⟨h, k, l, t, hh, hk, hl, ht, hn, rfl⟩
    have hmem := (mem_tiling_shapes_iff (n := n)).mpr ⟨hcard, Or.inr hf⟩
    exact ⟨Finset.mem_powersetCard.mp (Finset.mem_filter.mp hmem).1, hf⟩

set_option maxHeartbeats 1000000 in
private theorem full_fiber_three {n : ℕ} {s : Finset Shape}
    (hs : s ∈ (fullLengths n).image (fullLengthShapes n)) :
    ((fullLengths n).filter fun p => fullLengthShapes n p = s).card = 3 := by
  classical
  obtain ⟨⟨h, k, l, t⟩, hp, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨⟨hh, hk, hl, ht, hn⟩, hv⟩ := mem_fullLengths.mp hp
  have he₁ := full_cyclic n h k l t
  have he₂ := full_cyclic n k l h t
  have hf : ((fullLengths n).filter fun p => fullLengthShapes n p =
        fullLengthShapes n (h, k, l, t)) =
      {(h, k, l, t), (k, l, h, t), (l, h, k, t)} := by
    ext ⟨H, K, L, T⟩
    simp only [Finset.mem_filter, mem_fullLengths, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨⟨hH, hK, hL, hT, hN⟩, _⟩, he⟩
      have hc := full_shape_collision hh hk hl ht hH hK hL hT hn hN he.symm
      simp only [Prod.mk.injEq]
      obtain ⟨htT, hrot'⟩ := hc
      rcases hrot' with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
      · exact Or.inl ⟨h₁.symm, h₂.symm, h₃.symm, htT.symm⟩
      · exact Or.inr (Or.inr ⟨h₃.symm, h₁.symm, h₂.symm, htT.symm⟩)
      · exact Or.inr (Or.inl ⟨h₂.symm, h₃.symm, h₁.symm, htT.symm⟩)
    · rintro (he | he | he)
      all_goals cases he
      · exact ⟨mem_fullLengths.mp hp, rfl⟩
      · exact ⟨⟨⟨hk, hl, hh, ht, by omega⟩, by omega⟩, he₁.symm⟩
      · exact ⟨⟨⟨hl, hh, hk, ht, by omega⟩, by omega⟩, (he₁.trans he₂).symm⟩
  rw [hf]
  have h₁ : (h, k, l, t) ≠ (k, l, h, t) := by simp only [ne_eq, Prod.mk.injEq]; omega
  have h₂ : (h, k, l, t) ≠ (l, h, k, t) := by simp only [ne_eq, Prod.mk.injEq]; omega
  have h₃ : (k, l, h, t) ≠ (l, h, k, t) := by simp only [ne_eq, Prod.mk.injEq]; omega
  simp [Finset.card_insert_of_notMem, h₁, h₂, h₃]

/-- Each valid full-side shape set has exactly three ordered descriptions. -/
theorem full_shape_count (n : ℕ) :
    (fullLengths n).card = 3 * (fullShapeSets n).card := by
  classical
  rw [fullShapeSets_eq_image, Finset.card_eq_sum_card_image (f := fullLengthShapes n)]
  rw [Finset.sum_congr rfl (fun _ hs => full_fiber_three hs)]
  simp [Nat.mul_comm]

/-- The excluded descriptions have three copies of a positive inner leg. -/
def equalInnerLengths (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter fun (h, t) =>
    0 < h ∧ 0 < t ∧ 3 * h + t = n

theorem full_lengths_count (n : ℕ) :
    (positiveLengths n).card = 3 * (fullShapeSets n).card + (equalInnerLengths n).card := by
  classical
  let expand (p : ℕ × ℕ) : FourLengths := (p.1, p.1, p.1, p.2)
  have he : ((positiveLengths n).filter fun (h, k, l, _) => h = k ∧ k = l) =
      (equalInnerLengths n).image expand := by
    ext ⟨h, k, l, t⟩
    simp only [Finset.mem_filter, mem_positiveLengths, Finset.mem_image]
    constructor
    · intro hp
      obtain ⟨⟨hh, hk, hl, ht, hn⟩, hhk, hkl⟩ := hp
      refine ⟨(h, t), ?_, ?_⟩
      · simp only [equalInnerLengths, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨by omega, by omega⟩, hh, ht, by omega⟩
      · simp [expand, ← hhk, ← hkl]
    · rintro ⟨⟨h', t'⟩, hp, he⟩
      simp only [expand, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl⟩ := he
      simp only [equalInnerLengths, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      obtain ⟨_, hh, ht, hn⟩ := hp
      exact ⟨⟨hh, hh, hh, ht, by omega⟩, rfl, rfl⟩
  have hinj : Function.Injective expand := by
    rintro ⟨h, t⟩ ⟨k, u⟩ he
    simp only [expand, Prod.mk.injEq] at he ⊢
    exact ⟨he.1, he.2.2.2⟩
  have hpartition := Finset.card_filter_add_card_filter_not
    (s := positiveLengths n) (p := fun (h, k, l, _) => h = k ∧ k = l)
  change _ + (fullLengths n).card = _ at hpartition
  rw [he, Finset.card_image_of_injective _ hinj, full_shape_count] at hpartition
  omega

theorem equal_inner_count (n : ℕ) :
    (equalInnerLengths n).card = (n - 1) / 3 := by
  let lengths (i : ℕ) : ℕ × ℕ := (i + 1, n - 3 * (i + 1))
  have he : equalInnerLengths n = (Finset.range ((n - 1) / 3)).image lengths := by
    ext ⟨h, t⟩
    simp only [equalInnerLengths, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨_, hh, ht, hn⟩
      exact ⟨h - 1, by omega, by dsimp [lengths]; congr 1 <;> omega⟩
    · rintro ⟨i, hi, he⟩
      simp only [lengths, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact ⟨⟨by omega, by omega⟩, by omega, by omega, by omega⟩
  have hinj : Function.Injective lengths := fun i j h => by
    have he := congrArg Prod.fst h
    dsimp [lengths] at he
    omega
  rw [he, Finset.card_image_of_injective _ hinj, Finset.card_range]

end A389392

open OMA.S_oeis_a389392

namespace A389392

/-- Keep the increasing representative when two alternating tuples
describe the same shape set. -/
def CanonicalSplit (a b c d : ℕ) : Prop :=
  a = c → b = d → a ≤ b

abbrev SplitLengths := ℕ × ℕ × ℕ × ℕ

def splitLengthShapes (p : SplitLengths) : Finset Shape :=
  splitShapes p.1 p.2.1 p.2.2.1 p.2.2.2

noncomputable def splitLengths (n : ℕ) : Finset SplitLengths := by
  classical
  let r := Finset.range (n + 1)
  exact (r ×ˢ r ×ˢ r ×ˢ r).filter fun (a, b, c, d) =>
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a + b + c + d = n ∧
      ¬ degenerate a b c d ∧ CanonicalSplit a b c d

theorem mem_splitLengths {n a b c d : ℕ} :
    (a, b, c, d) ∈ splitLengths n ↔
      0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ a + b + c + d = n ∧
        ¬ degenerate a b c d ∧ CanonicalSplit a b c d := by
  simp only [splitLengths, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact And.right
  · rintro h
    have hn := h.2.2.2.2.1
    exact ⟨⟨by omega, by omega, by omega, by omega⟩, h⟩

private theorem split_shape_injective (n : ℕ) : Set.InjOn splitLengthShapes ↑(splitLengths n) := by
  rintro ⟨a, b, c, d⟩ hp ⟨A, B, C, D⟩ hq h
  obtain ⟨ha, hb, hc, hd, hn, hv, hcan⟩ := mem_splitLengths.mp hp
  obtain ⟨hA, hB, hC, hD, hN, hV, hCan⟩ := mem_splitLengths.mp hq
  rcases split_collision ha hb hc hd hA hB hD hv (hn.trans hN.symm) h with
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨hac, hbd, hAb, hBa, hCb, hDa⟩
  · rfl
  · have hab : a = b := le_antisymm (hcan hac hbd)
      (by simpa [hAb, hBa] using hCan (hAb.trans hCb.symm) (hBa.trans hDa.symm))
    simp [← hac, ← hbd, hAb, hBa, hCb, hDa, hab]

theorem splitShapeSets_eq_image (n : ℕ) :
    splitShapeSets n = (splitLengths n).image splitLengthShapes := by
  classical
  ext s
  rw [Finset.mem_image]
  change s ∈ (((shapesUpTo n).powersetCard 4).filter (SplitFamily n)) ↔ _
  rw [Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨⟨_, hc⟩, a, b, c, d, ha, hb, hpos, hd, hn, rfl⟩
    have hv := (split_card_four_iff ha).mp hc
    by_cases hcan : CanonicalSplit a b c d
    · exact ⟨(a, b, c, d), mem_splitLengths.mpr ⟨ha, hb, hpos, hd, hn.symm, hv, hcan⟩, rfl⟩
    · simp only [CanonicalSplit, Classical.not_imp, not_le] at hcan
      obtain ⟨hac, hbd, hba⟩ := hcan
      subst c
      subst d
      have he := split_alternating b a
      have hv' : ¬ degenerate b a b a := (split_card_four_iff hb).mp (by rw [he]; exact hc)
      exact ⟨(b, a, b, a), mem_splitLengths.mpr
        ⟨hb, ha, hb, ha, by omega, hv', fun _ _ => hba.le⟩, he⟩
  · rintro ⟨⟨a, b, c, d⟩, hp, rfl⟩
    obtain ⟨ha, hb, hc, hd, hn, hv, _⟩ := mem_splitLengths.mp hp
    have hcard := (split_card_four_iff ha).mpr hv
    have hf : SplitFamily n (splitLengthShapes (a, b, c, d)) :=
      ⟨a, b, c, d, ha, hb, hc, hd, hn.symm, rfl⟩
    have hmem := (mem_tiling_shapes_iff (n := n)).mpr ⟨hcard, Or.inl hf⟩
    exact ⟨Finset.mem_powersetCard.mp (Finset.mem_filter.mp hmem).1, hf⟩

theorem split_shape_count (n : ℕ) :
    (splitShapeSets n).card = (splitLengths n).card := by
  rw [splitShapeSets_eq_image, Finset.card_image_of_injOn (split_shape_injective n)]

end A389392

namespace A389392

/-- Positive pairs of a fixed weighted sum. -/
def weightedPairs (u v n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter fun (a, b) =>
    0 < a ∧ 0 < b ∧ u * a + v * b = n

theorem mem_weightedPairs {u v n a b : ℕ} (hu : 0 < u) (hv : 0 < v) :
    (a, b) ∈ weightedPairs u v n ↔ 0 < a ∧ 0 < b ∧ u * a + v * b = n := by
  simp only [weightedPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact And.right
  · intro h
    have ha := Nat.le_mul_of_pos_left a hu
    have hb := Nat.le_mul_of_pos_left b hv
    exact ⟨⟨by omega, by omega⟩, h⟩

private theorem count_weighted_image (n u v : ℕ) (hu : 0 < u) (hv : 0 < v)
    (f : ℕ × ℕ → FourLengths) (hf : Function.Injective f) (P : FourLengths → Prop)
    [DecidablePred P]
    (h : ∀ p, p ∈ (positiveLengths n).filter P ↔
      ∃ a b, 0 < a ∧ 0 < b ∧ u * a + v * b = n ∧ f (a, b) = p) :
    ((positiveLengths n).filter P).card = (weightedPairs u v n).card := by
  have he : (positiveLengths n).filter P = (weightedPairs u v n).image f := by
    ext p
    rw [h, Finset.mem_image]
    constructor
    · rintro ⟨a, b, ha, hb, hn, rfl⟩
      exact ⟨(a, b), (mem_weightedPairs hu hv).mpr ⟨ha, hb, hn⟩, rfl⟩
    · rintro ⟨⟨a, b⟩, hp, rfl⟩
      obtain ⟨ha, hb, hn⟩ := (mem_weightedPairs hu hv).mp hp
      exact ⟨a, b, ha, hb, hn, rfl⟩
  rw [he, Finset.card_image_of_injective _ hf]

private theorem injective_first_two (f : ℕ × ℕ → FourLengths)
    (h : ∀ p, ((f p).1, (f p).2.1) = p) : Function.Injective f := by
  intro p q he
  simpa only [h] using congrArg (fun x : FourLengths => (x.1, x.2.1)) he

theorem count_first_repeat (n : ℕ) :
    ((positiveLengths n).filter fun (a, b, c, d) => a = c ∧ d = a + b).card =
      (weightedPairs 3 2 n).card := by
  let f : ℕ × ℕ → FourLengths := fun (a, b) => (a, b, a, a + b)
  apply count_weighted_image n 3 2 (by decide) (by decide) f (injective_first_two f (fun _ => rfl))
  rintro ⟨a, b, c, d⟩
  simp only [Finset.mem_filter, mem_positiveLengths, f, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨ha, hb, hc, hd, hn⟩, hac, hdab⟩
    exact ⟨a, b, ha, hb, by omega, rfl, rfl, hac, hdab.symm⟩
  · rintro ⟨x, y, hx, hy, hn, rfl, rfl, hc, hd⟩
    exact ⟨⟨hx, hy, by omega, by omega, by omega⟩, hc, hd.symm⟩

theorem count_second_repeat (n : ℕ) :
    ((positiveLengths n).filter fun (a, _, c, d) => a = d ∧ a = c).card =
      (weightedPairs 3 1 n).card := by
  let f : ℕ × ℕ → FourLengths := fun (a, b) => (a, b, a, a)
  apply count_weighted_image n 3 1 (by decide) (by decide) f (injective_first_two f (fun _ => rfl))
  rintro ⟨a, b, c, d⟩
  simp only [Finset.mem_filter, mem_positiveLengths, f, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨ha, hb, hc, hd, hn⟩, had, hac⟩
    exact ⟨a, b, ha, hb, by omega, rfl, rfl, hac, had⟩
  · rintro ⟨x, y, hx, hy, hn, rfl, rfl, hc, hd⟩
    exact ⟨⟨hx, hy, by omega, by omega, by omega⟩, hd, hc⟩

theorem count_third_repeat (n : ℕ) :
    ((positiveLengths n).filter fun (_, b, c, d) => b = c ∧ b = d).card =
      (weightedPairs 1 3 n).card := by
  let f : ℕ × ℕ → FourLengths := fun (a, b) => (a, b, b, b)
  apply count_weighted_image n 1 3 (by decide) (by decide) f (injective_first_two f (fun _ => rfl))
  rintro ⟨a, b, c, d⟩
  simp only [Finset.mem_filter, mem_positiveLengths, f, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨ha, hb, hc, hd, hn⟩, hbc, hbd⟩
    exact ⟨a, b, ha, hb, by omega, rfl, rfl, hbc, hbd⟩
  · rintro ⟨x, y, hx, hy, hn, rfl, rfl, hc, hd⟩
    exact ⟨⟨hx, hy, by omega, by omega, by omega⟩, hc, hd⟩

theorem count_fourth_repeat (n : ℕ) :
    ((positiveLengths n).filter fun (a, b, c, d) => b = d ∧ c = a + b).card =
      (weightedPairs 2 3 n).card := by
  let f : ℕ × ℕ → FourLengths := fun (a, b) => (a, b, a + b, b)
  apply count_weighted_image n 2 3 (by decide) (by decide) f (injective_first_two f (fun _ => rfl))
  rintro ⟨a, b, c, d⟩
  simp only [Finset.mem_filter, mem_positiveLengths, f, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨ha, hb, hc, hd, hn⟩, hbd, hcab⟩
    exact ⟨a, b, ha, hb, by omega, rfl, rfl, hcab.symm, hbd⟩
  · rintro ⟨x, y, hx, hy, hn, rfl, rfl, hc, hd⟩
    exact ⟨⟨hx, hy, by omega, by omega, by omega⟩, hd, hc.symm⟩

theorem count_fifth_repeat (n : ℕ) :
    ((positiveLengths n).filter fun (a, b, c, d) => c = d ∧ c = a + b).card =
      (weightedPairs 3 3 n).card := by
  let f : ℕ × ℕ → FourLengths := fun (a, b) => (a, b, a + b, a + b)
  apply count_weighted_image n 3 3 (by decide) (by decide) f (injective_first_two f (fun _ => rfl))
  rintro ⟨a, b, c, d⟩
  simp only [Finset.mem_filter, mem_positiveLengths, f, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨ha, hb, hc, hd, hn⟩, hcd, hcab⟩
    exact ⟨a, b, ha, hb, by omega, rfl, rfl, hcab.symm, hcab.symm.trans hcd⟩
  · rintro ⟨x, y, hx, hy, hn, rfl, rfl, hc, hd⟩
    exact ⟨⟨hx, hy, by omega, by omega, by omega⟩, hc.symm.trans hd, hc.symm⟩

theorem count_alternating_duplicates (n : ℕ) :
    ((positiveLengths n).filter fun (a, b, c, d) => a = c ∧ b = d ∧ b < a).card =
      (weightedPairs 4 2 n).card := by
  let f : ℕ × ℕ → FourLengths := fun (b, t) => (b + t, b, b + t, b)
  have hf : Function.Injective f := by
    rintro ⟨b, t⟩ ⟨c, u⟩ h
    simp only [f, Prod.mk.injEq] at h ⊢
    omega
  apply count_weighted_image n 4 2 (by decide) (by decide) f hf
  rintro ⟨a, b, c, d⟩
  simp only [Finset.mem_filter, mem_positiveLengths, f, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨ha, hb, hc, hd, hn⟩, hac, hbd, hba⟩
    exact ⟨b, a - b, hb, by omega, by omega, by omega, rfl, by omega, hbd⟩
  · rintro ⟨x, y, hx, hy, hn, rfl, rfl, hc, hd⟩
    exact ⟨⟨by omega, hx, by omega, by omega, by omega⟩, hc, hd, by omega⟩

def equalSplitLengths (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun a => 0 < a ∧ 4 * a = n

private theorem count_repeat_intersection (n : ℕ) :
    ((positiveLengths n).filter fun (a, b, c, d) => a = b ∧ b = c ∧ c = d).card =
      (equalSplitLengths n).card := by
  let f (a : ℕ) : FourLengths := (a, a, a, a)
  have he : ((positiveLengths n).filter fun (a, b, c, d) => a = b ∧ b = c ∧ c = d) =
      (equalSplitLengths n).image f := by
    ext ⟨a, b, c, d⟩
    simp only [Finset.mem_filter, mem_positiveLengths, Finset.mem_image, equalSplitLengths,
      Finset.mem_range, f, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, hb, hc, hd, hn⟩, hab, hbc, hcd⟩
      exact ⟨a, ⟨by omega, ha, by omega⟩, rfl, hab, hab.trans hbc, hab.trans (hbc.trans hcd)⟩
    · rintro ⟨x, ⟨_, hx, hn⟩, rfl, rfl, rfl, rfl⟩
      exact ⟨⟨hx, hx, hx, hx, by omega⟩, rfl, rfl, rfl⟩
  rw [he, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]

set_option maxHeartbeats 1200000 in
/-- Inclusion-exclusion for the five ways split shapes can repeat, followed
by removal of the second description of each alternating shape set. -/
theorem split_lengths_count (n : ℕ) :
    (positiveLengths n).card + (equalSplitLengths n).card =
      (splitShapeSets n).card + (weightedPairs 3 2 n).card + (weightedPairs 3 1 n).card +
      (weightedPairs 1 3 n).card + (weightedPairs 2 3 n).card + (weightedPairs 3 3 n).card +
      (weightedPairs 4 2 n).card := by
  classical
  let A := (positiveLengths n).filter fun (a, b, c, d) => a = c ∧ d = a + b
  let B := (positiveLengths n).filter fun (a, _, c, d) => a = d ∧ a = c
  let C := (positiveLengths n).filter fun (_, b, c, d) => b = c ∧ b = d
  let D := (positiveLengths n).filter fun (a, b, c, d) => b = d ∧ c = a + b
  let E := (positiveLengths n).filter fun (a, b, c, d) => c = d ∧ c = a + b
  let F := (positiveLengths n).filter fun (a, b, c, d) => a = c ∧ b = d ∧ b < a
  have hpart : positiveLengths n = (((((B ∪ C) ∪ A) ∪ D) ∪ E) ∪ F) ∪ splitLengths n := by
    ext ⟨a, b, c, d⟩
    simp only [Finset.mem_union, A, B, C, D, E, F, Finset.mem_filter, mem_positiveLengths,
      mem_splitLengths, degenerate, CanonicalSplit]
    omega
  have hdA : Disjoint (B ∪ C) A := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b, c, d⟩
    simp only [Finset.mem_union, A, B, C, Finset.mem_filter, mem_positiveLengths]
    omega
  have hdD : Disjoint ((B ∪ C) ∪ A) D := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b, c, d⟩
    simp only [Finset.mem_union, A, B, C, D, Finset.mem_filter, mem_positiveLengths]
    omega
  have hdE : Disjoint (((B ∪ C) ∪ A) ∪ D) E := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b, c, d⟩
    simp only [Finset.mem_union, A, B, C, D, E, Finset.mem_filter, mem_positiveLengths]
    omega
  have hdF : Disjoint ((((B ∪ C) ∪ A) ∪ D) ∪ E) F := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b, c, d⟩
    simp only [Finset.mem_union, A, B, C, D, E, F, Finset.mem_filter, mem_positiveLengths]
    omega
  have hdS : Disjoint (((((B ∪ C) ∪ A) ∪ D) ∪ E) ∪ F) (splitLengths n) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b, c, d⟩
    simp only [Finset.mem_union, A, B, C, D, E, F, Finset.mem_filter, mem_positiveLengths,
      mem_splitLengths, degenerate, CanonicalSplit]
    omega
  have hi : B ∩ C = (positiveLengths n).filter fun (a, b, c, d) => a = b ∧ b = c ∧ c = d := by
    ext ⟨a, b, c, d⟩
    simp only [Finset.mem_inter, B, C, Finset.mem_filter, mem_positiveLengths]
    omega
  have hbc := Finset.card_union_add_card_inter B C
  rw [hi, count_repeat_intersection] at hbc
  have hp := congrArg Finset.card hpart
  rw [Finset.card_union_of_disjoint hdS, Finset.card_union_of_disjoint hdF,
    Finset.card_union_of_disjoint hdE, Finset.card_union_of_disjoint hdD,
    Finset.card_union_of_disjoint hdA] at hp
  have hA : A.card = _ := count_first_repeat n
  have hB : B.card = _ := count_second_repeat n
  have hC : C.card = _ := count_third_repeat n
  have hD : D.card = _ := count_fourth_repeat n
  have hE : E.card = _ := count_fifth_repeat n
  have hF : F.card = _ := count_alternating_duplicates n
  have hs := split_shape_count n
  omega

end A389392

open Finset PowerSeries

namespace A389392

/-- The coefficient at a positive multiple of the weight is one. -/
noncomputable def positiveSeries (R : Type*) [Semiring R] (w : ℕ) : PowerSeries R := by
  classical
  exact PowerSeries.mk fun n => if ∃ k : ℕ, 0 < k ∧ w * k = n then 1 else 0

theorem coeff_positiveSeries {R : Type*} [Semiring R] (w n : ℕ)
    [Decidable (∃ k : ℕ, 0 < k ∧ w * k = n)] :
    coeff n (positiveSeries R w) = if ∃ k : ℕ, 0 < k ∧ w * k = n then 1 else 0 := by
  unfold positiveSeries
  rw [coeff_mk]
  congr

theorem positiveSeries_mul_denominator {R : Type*} [CommRing R] {w : ℕ} (hw : 0 < w) :
    positiveSeries R w * (1 - X ^ w) = X ^ w := by
  classical
  have hshift (n : ℕ) (hn : w ≤ n) :
      (∃ k : ℕ, 0 < k ∧ w * k = n - w) ↔
        (∃ k : ℕ, 1 < k ∧ w * k = n) := by
    constructor
    · rintro ⟨k, hk, he⟩
      exact ⟨k + 1, by omega, by rw [Nat.mul_succ]; omega⟩
    · rintro ⟨k, hk, he⟩
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      rw [Nat.mul_succ] at he
      exact ⟨i, by omega, by omega⟩
  ext n
  simp only [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_positiveSeries, coeff_X_pow]
  by_cases h : n = w
  · subst n
    have hpos : ∃ k : ℕ, 0 < k ∧ w * k = w := ⟨1, by decide, by simp⟩
    have hz : ¬ ∃ k : ℕ, 0 < k ∧ w * k = 0 := by
      rintro ⟨k, hk, he⟩
      exact (Nat.ne_of_gt (Nat.mul_pos hw hk)) he
    rw [if_pos hpos, if_pos (le_refl w), Nat.sub_self, if_neg hz, if_pos rfl, sub_zero]
  · by_cases hn : w ≤ n
    · rw [if_pos hn, hshift n hn, if_neg h]
      have he : (∃ k : ℕ, 0 < k ∧ w * k = n) ↔ (∃ k : ℕ, 1 < k ∧ w * k = n) := by
        constructor
        · rintro ⟨k, hk, he⟩
          refine ⟨k, ?_, he⟩
          by_contra! hle
          have hk1 : k = 1 := by omega
          subst k
          exact h (by simpa using he.symm)
        · rintro ⟨k, hk, he⟩
          exact ⟨k, by omega, he⟩
      simp [he]
    · have hp : ¬ ∃ k : ℕ, 0 < k ∧ w * k = n := by
        rintro ⟨k, hk, he⟩
        exact hn (he ▸ Nat.le_mul_of_pos_right w hk)
      simp [hn, hp, h]

open scoped Classical in
private theorem weightedPairs_image {u v n : ℕ} (hu : 0 < u) (hv : 0 < v) :
    (weightedPairs u v n).image (fun (a, b) => (u * a, v * b)) =
      (antidiagonal n).filter (fun (i, j) =>
        (∃ a : ℕ, 0 < a ∧ u * a = i) ∧ (∃ b : ℕ, 0 < b ∧ v * b = j)) := by
  classical
  ext ⟨i, j⟩
  simp only [mem_image, mem_filter, mem_antidiagonal]
  constructor
  · rintro ⟨⟨a, b⟩, hab, he⟩
    obtain ⟨ha, hb, hn⟩ := (mem_weightedPairs hu hv).mp hab
    simp only [Prod.mk.injEq] at he
    exact ⟨by omega, ⟨a, ha, he.1⟩, ⟨b, hb, he.2⟩⟩
  · rintro ⟨hn, ⟨a, ha, hi⟩, ⟨b, hb, hj⟩⟩
    exact ⟨(a, b), (mem_weightedPairs hu hv).mpr ⟨ha, hb, by omega⟩, Prod.ext hi hj⟩

/-- Multiplying two positive geometric series counts the weighted pairs. -/
theorem weightedPairs_series (R : Type*) [CommSemiring R] {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    PowerSeries.mk (fun n => ((weightedPairs u v n).card : R)) =
      positiveSeries R u * positiveSeries R v := by
  classical
  have hinj : Function.Injective (fun p : ℕ × ℕ => (u * p.1, v * p.2)) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨Nat.eq_of_mul_eq_mul_left hu h.1, Nat.eq_of_mul_eq_mul_left hv h.2⟩
  ext n
  rw [coeff_mk, coeff_mul, ← card_image_of_injective (weightedPairs u v n) hinj,
    weightedPairs_image hu hv]
  have card_as_sum (S : Finset (ℕ × ℕ)) (P : ℕ × ℕ → Prop) [DecidablePred P] :
      ((S.filter P).card : R) = ∑ p ∈ S, if P p then 1 else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const]
    simp
  refine (card_as_sum _ _).trans ?_
  apply Finset.sum_congr rfl
  rintro ⟨i, j⟩ _
  simp only [coeff_positiveSeries]
  split_ifs <;> simp_all

theorem equalSplitLengths_series (R : Type*) [Semiring R] :
    PowerSeries.mk (fun n => ((equalSplitLengths n).card : R)) = positiveSeries R 4 := by
  classical
  ext n
  rw [coeff_mk, coeff_positiveSeries]
  split_ifs with h
  · obtain ⟨a, ha, hn⟩ := h
    have he : equalSplitLengths n = {a} := by
      ext b
      simp only [equalSplitLengths, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      omega
    simp [he]
  · have he : equalSplitLengths n = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro b hb
      simp only [equalSplitLengths, Finset.mem_filter, Finset.mem_range] at hb
      exact h ⟨b, hb.2.1, hb.2.2⟩
    simp [he]

theorem equalInnerLengths_series (R : Type*) [CommSemiring R] :
    PowerSeries.mk (fun n => ((equalInnerLengths n).card : R)) =
      positiveSeries R 3 * positiveSeries R 1 := by
  have he (n : ℕ) : equalInnerLengths n = weightedPairs 3 1 n := by
    simp [equalInnerLengths, weightedPairs]
  simpa only [he] using (weightedPairs_series R (u := 3) (v := 1) (by decide) (by decide))

private def pairSums (p : FourLengths) : ℕ × ℕ :=
  (p.1 + p.2.1, p.2.2.1 + p.2.2.2)

private def joinPairs (p : (ℕ × ℕ) × (ℕ × ℕ)) : FourLengths :=
  (p.1.1, p.1.2, p.2.1, p.2.2)

private theorem joinPairs_injective : Function.Injective joinPairs := by
  rintro ⟨⟨a, b⟩, c, d⟩ ⟨⟨e, f⟩, g, h⟩ he
  simpa [joinPairs, Prod.mk.injEq, and_assoc] using he

private theorem pairSums_fiber {n : ℕ} {p : ℕ × ℕ} (hp : p ∈ antidiagonal n) :
    ((positiveLengths n).filter fun q => pairSums q = p).card =
      (weightedPairs 1 1 p.1).card * (weightedPairs 1 1 p.2).card := by
  obtain ⟨i, j⟩ := p
  have hij := mem_antidiagonal.mp hp
  have he : ((positiveLengths n).filter fun q => pairSums q = (i, j)) =
      ((weightedPairs 1 1 i) ×ˢ (weightedPairs 1 1 j)).image joinPairs := by
    ext ⟨a, b, c, d⟩
    simp only [mem_filter, mem_positiveLengths, pairSums, mem_image, mem_product,
      Prod.mk.injEq, Prod.exists, joinPairs, mem_weightedPairs Nat.one_pos Nat.one_pos, one_mul]
    constructor
    · rintro ⟨⟨ha, hb, hc, hd, _⟩, hi, hj⟩
      exact ⟨a, b, c, d, ⟨⟨ha, hb, hi⟩, hc, hd, hj⟩, rfl, rfl, rfl, rfl⟩
    · rintro ⟨_, _, _, _, ⟨⟨ha, hb, hi⟩, hc, hd, hj⟩, rfl, rfl, rfl, rfl⟩
      exact ⟨⟨ha, hb, hc, hd, by simp at hij; omega⟩, hi, hj⟩
  rw [he, card_image_of_injective _ joinPairs_injective, card_product]

theorem positiveLengths_series (R : Type*) [CommSemiring R] :
    PowerSeries.mk (fun n => ((positiveLengths n).card : R)) = positiveSeries R 1 ^ 4 := by
  classical
  have hpair : PowerSeries.mk (fun n => ((weightedPairs 1 1 n).card : R)) =
      positiveSeries R 1 * positiveSeries R 1 :=
    weightedPairs_series R Nat.one_pos Nat.one_pos
  rw [show positiveSeries R 1 ^ 4 = (positiveSeries R 1 * positiveSeries R 1) *
      (positiveSeries R 1 * positiveSeries R 1) by ring, ← hpair]
  ext n
  rw [coeff_mk, coeff_mul]
  have hm : Set.MapsTo pairSums ↑(positiveLengths n) ↑(antidiagonal n) := by
    rintro ⟨a, b, c, d⟩ hp
    have hn := (mem_positiveLengths.mp hp).2.2.2.2
    apply mem_antidiagonal.mpr
    dsimp [pairSums]
    omega
  rw [card_eq_sum_card_fiberwise hm, Nat.cast_sum]
  apply sum_congr rfl
  intro p hp
  rw [pairSums_fiber hp, Nat.cast_mul, coeff_mk, coeff_mk]

noncomputable def fullSeries (R : Type*) [Semiring R] : PowerSeries R :=
  PowerSeries.mk fun n => ((fullShapeSets n).card : R)

noncomputable def splitSeries (R : Type*) [Semiring R] : PowerSeries R :=
  PowerSeries.mk fun n => ((splitShapeSets n).card : R)

theorem fullSeries_count (R : Type*) [CommSemiring R] :
    3 * fullSeries R + positiveSeries R 3 * positiveSeries R 1 = positiveSeries R 1 ^ 4 := by
  rw [← equalInnerLengths_series, ← positiveLengths_series]
  ext n
  simp only [map_add, coeff_mk, fullSeries]
  rw [show (3 : PowerSeries R) = C (3 : R) from (map_natCast (C : R →+* PowerSeries R) 3).symm, coeff_C_mul, coeff_mk]
  simpa using congrArg (fun m : ℕ => (m : R)) (full_lengths_count n).symm

theorem splitSeries_count (R : Type*) [CommSemiring R] :
    positiveSeries R 1 ^ 4 + positiveSeries R 4 =
      splitSeries R + positiveSeries R 3 * positiveSeries R 2 +
        positiveSeries R 3 * positiveSeries R 1 + positiveSeries R 1 * positiveSeries R 3 +
        positiveSeries R 2 * positiveSeries R 3 + positiveSeries R 3 * positiveSeries R 3 +
        positiveSeries R 4 * positiveSeries R 2 := by
  have hp (u v : ℕ) (hu : 0 < u) (hv : 0 < v) := weightedPairs_series R hu hv
  rw [← positiveLengths_series,
    ← hp 3 2 (by decide) (by decide), ← hp 3 1 (by decide) (by decide),
    ← hp 1 3 (by decide) (by decide), ← hp 2 3 (by decide) (by decide),
    ← hp 3 3 (by decide) (by decide), ← hp 4 2 (by decide) (by decide), ← equalSplitLengths_series]
  ext n
  simp only [map_add, coeff_mk, splitSeries]
  simpa using congrArg (fun m : ℕ => (m : R)) (split_lengths_count n)

theorem totalSeries_count (R : Type*) [Semiring R] :
    PowerSeries.mk (fun n => (OMA.S_oeis_a389392.a n : R)) = fullSeries R + splitSeries R := by
  ext n
  simp only [map_add, coeff_mk, fullSeries, splitSeries]
  simpa using congrArg (fun m : ℕ => (m : R)) ((count_by_family n).trans (Nat.add_comm _ _))

end A389392

namespace A389392

/-- The generating function of the full-side and split counts, after
clearing the denominator in the statement. -/
theorem family_series_identity {K : Type*} [Field K] (x : K)
    (h₁ : 1 - x ≠ 0) (h₂ : 1 - x ^ 2 ≠ 0)
    (h₃ : 1 - x ^ 3 ≠ 0) (h₄ : 1 - x ^ 4 ≠ 0) (hthree : (3 : K) ≠ 0) :
    let fullSide := x / (3 * (1 - x)) * (x ^ 3 / (1 - x) ^ 3 - x ^ 3 / (1 - x ^ 3))
    let split := x ^ 4 / (1 - x) ^ 4 - 2 * x ^ 5 / ((1 - x ^ 2) * (1 - x ^ 3)) -
      2 * x ^ 4 / ((1 - x) * (1 - x ^ 3)) - x ^ 6 / (1 - x ^ 3) ^ 2 +
      x ^ 4 / (1 - x ^ 4) - x ^ 6 / ((1 - x ^ 4) * (1 - x ^ 2))
    (fullSide + split) * ((x ^ 2 + 1) * (x + 1) ^ 2 * (x ^ 2 + x + 1) ^ 2 * (x - 1) ^ 4) =
      x ^ 5 * (1 + 9 * x + 19 * x ^ 2 + 29 * x ^ 3 + 27 * x ^ 4 +
        14 * x ^ 5 + 3 * x ^ 6 - 6 * x ^ 7) := by
  dsimp only
  field_simp
  ring

end A389392

open PowerSeries

namespace A389392

private abbrev K := FractionRing (PowerSeries ℤ)

private theorem one_sub_X_pow_ne_zero {w : ℕ} (hw : 0 < w) :
    (1 - (X : PowerSeries ℤ) ^ w) ≠ 0 := by
  intro he
  have hc := congrArg constantCoeff he
  simp [hw.ne', constantCoeff_X] at hc

/-- The ordinary generating function in the statement, with its denominator cleared. -/
theorem tiling_series :
    let x : PowerSeries ℤ := X
    PowerSeries.mk (fun n => (OMA.S_oeis_a389392.a n : ℤ)) *
      ((x ^ 2 + 1) * (x + 1) ^ 2 * (x ^ 2 + x + 1) ^ 2 * (x - 1) ^ 4) =
    x ^ 5 * (1 + 9 * x + 19 * x ^ 2 + 29 * x ^ 3 + 27 * x ^ 4 +
      14 * x ^ 5 + 3 * x ^ 6 - 6 * x ^ 7) := by
  dsimp only
  let f : PowerSeries ℤ →+* K := algebraMap _ _
  have hf : Function.Injective f := IsFractionRing.injective _ _
  let x : K := f X
  have hx {w : ℕ} (hw : 0 < w) : 1 - x ^ w ≠ 0 := by
    simpa [x] using (map_ne_zero_iff f hf).mpr (one_sub_X_pow_ne_zero hw)
  have h₁ : 1 - x ≠ 0 := by simpa using hx Nat.one_pos
  have h₂ := hx (show 0 < (2 : ℕ) by decide)
  have h₃ := hx (show 0 < (3 : ℕ) by decide)
  have h₄ := hx (show 0 < (4 : ℕ) by decide)
  have hthree : (3 : K) ≠ 0 := by
    have h : (3 : PowerSeries ℤ) ≠ 0 := by
      intro he
      have hc := congrArg (constantCoeff (R := ℤ)) he
      change (constantCoeff (R := ℤ)) (3 : ℕ) = 0 at hc
      simp only [map_natCast] at hc
      omega
    simpa only [map_ofNat] using (map_ne_zero_iff f hf).mpr h
  have geom {w : ℕ} (hw : 0 < w) :
      f (positiveSeries ℤ w) = x ^ w / (1 - x ^ w) := by
    apply (eq_div_iff (hx hw)).mpr
    simpa [x] using congrArg f (positiveSeries_mul_denominator (R := ℤ) hw)
  have g₁ : f (positiveSeries ℤ 1) = x / (1 - x) := by simpa using geom Nat.one_pos
  have g₂ := geom (show 0 < (2 : ℕ) by decide)
  have g₃ := geom (show 0 < (3 : ℕ) by decide)
  have g₄ := geom (show 0 < (4 : ℕ) by decide)
  have hfull : f (fullSeries ℤ) =
      x / (3 * (1 - x)) * (x ^ 3 / (1 - x) ^ 3 - x ^ 3 / (1 - x ^ 3)) := by
    have hc := congrArg f (fullSeries_count ℤ)
    simp only [map_add, map_mul, map_ofNat, map_pow, g₁, g₃] at hc
    have he : f (fullSeries ℤ) =
        ((x / (1 - x)) ^ 4 - (x ^ 3 / (1 - x ^ 3)) * (x / (1 - x))) / 3 := by
      apply (eq_div_iff hthree).mpr
      linear_combination hc
    rw [he]
    field_simp
  have hsplit : f (splitSeries ℤ) =
      x ^ 4 / (1 - x) ^ 4 - 2 * x ^ 5 / ((1 - x ^ 2) * (1 - x ^ 3)) -
        2 * x ^ 4 / ((1 - x) * (1 - x ^ 3)) - x ^ 6 / (1 - x ^ 3) ^ 2 +
        x ^ 4 / (1 - x ^ 4) - x ^ 6 / ((1 - x ^ 4) * (1 - x ^ 2)) := by
    have hc := congrArg f (splitSeries_count ℤ)
    simp only [map_add, map_mul, map_pow, g₁, g₂, g₃, g₄] at hc
    have he : f (splitSeries ℤ) =
        (x / (1 - x)) ^ 4 + x ^ 4 / (1 - x ^ 4) -
        (x ^ 3 / (1 - x ^ 3)) * (x ^ 2 / (1 - x ^ 2)) -
        (x ^ 3 / (1 - x ^ 3)) * (x / (1 - x)) -
        (x / (1 - x)) * (x ^ 3 / (1 - x ^ 3)) -
        (x ^ 2 / (1 - x ^ 2)) * (x ^ 3 / (1 - x ^ 3)) -
        (x ^ 3 / (1 - x ^ 3)) * (x ^ 3 / (1 - x ^ 3)) -
        (x ^ 4 / (1 - x ^ 4)) * (x ^ 2 / (1 - x ^ 2)) := by
      linear_combination hc.symm
    rw [he]
    field_simp
    ring
  apply hf
  rw [totalSeries_count]
  simp only [map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, ← show x = f X from rfl,
    hfull, hsplit]
  exact family_series_identity x h₁ h₂ h₃ h₄ hthree


end A389392

theorem OMA.solution : type_of% @OMA.S_oeis_a389392.main :=
  A389392.tiling_series
