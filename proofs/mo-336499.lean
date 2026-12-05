import OMAStatements.S_mo_336499
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
The counterexample adds one exterior tetrahedron to half of each vertical face of a
triangular prism. The uncovered half faces retain cyclic diagonals on the boundary.
Each such diagonal forces a strict height inequality for the four corners of its
rectangle. Adding the inequalities cancels every height.
-/

namespace PrismCounterexample

open Set Geometry AffineMap
open scoped BigOperators

noncomputable section
open OMA.S_mo_336499

abbrev X := Space 3

private def label (f : Fin 14) : Fin 3 → Fin 9 :=
  match f.val with
  | 0 => ![0, 1, 2]
  | 1 => ![3, 4, 5]
  | 2 => ![1, 2, 5]
  | 3 => ![4, 5, 6]
  | 4 => ![1, 5, 6]
  | 5 => ![1, 4, 6]
  | 6 => ![2, 0, 3]
  | 7 => ![5, 3, 7]
  | 8 => ![2, 3, 7]
  | 9 => ![2, 5, 7]
  | 10 => ![0, 1, 4]
  | 11 => ![3, 4, 8]
  | 12 => ![0, 4, 8]
  | _ => ![0, 3, 8]

/- Each entry is an affine separator for two boundary triangles, computed in integer
coordinates scaled by 30. The finite check below certifies its signs at the vertices. -/
private def separators : Array (Array (ℤ × ℤ × ℤ × ℤ)) := #[
  #[(15, 0, 0, -1), (0, 1, 0, -1), (45, 10, 0, -3), (30, 0, -1, -2), (90, 17, -3, -3), (0, 0, 1, -1), (45, 0, 10, -3), (0, 1, 1, -2), (0, 3, 20, -3), (30, -1, -1, -1), (10, 0, 0, -1), (30, -1, 0, -2), (600, -20, 0, -37)],
  #[(-60, 1, 1, 2), (-810, 10, 0, 27), (-150, 1, 1, 5), (0, 9, -1, 1), (-30, -1, 0, 2), (-810, 0, 10, 27), (-30, -1, 10, 2), (-1110, 10, 10, 37), (-30, 0, -1, 2), (30, -1, -1, 0), (270, -10, -11, 2), (270, -10, -9, 1)],
  #[(60, 9, -1, -2), (30, 0, -1, -1), (60, 8, -2, -1), (0, -2, 1, 1), (30, -4, 0, -1), (0, -47, 10, 10), (0, -27, 10, 0), (60, -3, -2, -1), (1035, -30, -23, -23), (45, -2, -1, -1), (23, -2, 0, 0)],
  #[(-60, 1, 1, 2), (0, -1, -1, 1), (-45, -10, 0, 3), (0, -27, 10, 0), (-45, -10, 0, 3), (-90, -17, 3, 3), (0, -11, -1, 1), (0, -11, -1, 1), (0, -11, -1, 1), (0, -10, 0, 3)],
  #[(60, -2, -2, -1), (-15, -1, 1, 1), (0, -27, 10, 0), (-150, -17, 10, 10), (-150, -7, 10, 5), (60, -12, -2, -1), (135, -13, -3, -3), (135, -13, -3, -3), (0, -60, 23, 23)],
  #[(-45, -7, 3, 0), (0, -4, 6, -3), (-45, -7, 3, 0), (-45, -7, 3, 0), (0, -1, 0, 0), (90, -20, 0, -3), (90, -20, 0, -3), (0, -7, 3, 0)],
  #[(30, 1, 10, -2), (0, 1, 0, -1), (0, 2, 10, -1), (30, -1, -3, 1), (30, 0, -4, -1), (300, -10, -57, 10), (300, -10, -37, 0)],
  #[(-30, -1, 0, 2), (-30, 1, 0, 1), (0, -1, -3, 2), (300, -10, -37, 0), (0, -10, -47, 20), (0, -3, -20, 3)],
  #[(0, 2, 0, -1), (15, -1, -2, 1), (90, 0, -20, -3), (150, -10, -27, 10), (150, -10, -17, 5)],
  #[(45, -3, -10, 0), (45, -3, -10, 0), (45, -3, -10, 0), (45, -3, -10, 0)],
  #[(330, -10, -9, -2), (30, -1, 0, -1), (300, -10, -8, -1)],
  #[(0, -10, -23, 23), (-30, 0, 1, 1)],
  #[(0, 0, 2, -1)],
  #[],
]

private def separator (f g : Fin 14) : ℤ × ℤ × ℤ × ℤ :=
  if f < g then (separators[f.val]!)[g.val - f.val - 1]!
  else if g < f then
    let (d, a, b, c) := (separators[g.val]!)[f.val - g.val - 1]!
    (-d, -a, -b, -c)
  else (0, 0, 0, 0)

private def intPoint (k : Fin 9) : Fin 3 → ℤ :=
  match k.val with
  | 0 => ![30, 0, 0]
  | 1 => ![0, 30, 0]
  | 2 => ![0, 0, 0]
  | 3 => ![30, 0, 30]
  | 4 => ![0, 30, 30]
  | 5 => ![0, 0, 30]
  | 6 => ![-3, 23, 20]
  | 7 => ![10, -3, 20]
  | _ => ![23, 10, 20]

private def intEval (p : ℤ × ℤ × ℤ × ℤ) (k : Fin 9) : ℤ :=
  p.1 + p.2.1 * intPoint k 0 + p.2.2.1 * intPoint k 1 + p.2.2.2 * intPoint k 2

private def SeparatorOK (f g : Fin 14) : Prop :=
  ∀ j : Fin 3,
    0 ≤ intEval (separator f g) (label f j) ∧
    intEval (separator f g) (label g j) ≤ 0 ∧
    (0 < intEval (separator f g) (label f j) ∨ ∃ k, label f j = label g k)

private instance (f g : Fin 14) : Decidable (SeparatorOK f g) := by
  unfold SeparatorOK
  infer_instance

set_option maxHeartbeats 1000000 in
private lemma separator_row_0 : ∀ g : Fin 14, SeparatorOK 0 g := by
  decide +kernel

set_option maxHeartbeats 1000000 in
private lemma separator_row_1 : ∀ g : Fin 14, SeparatorOK 1 g := by
  decide +kernel

set_option maxHeartbeats 1000000 in
private lemma separator_row_2 : ∀ g : Fin 14, SeparatorOK 2 g := by
  decide +kernel

set_option maxHeartbeats 1000000 in
private lemma separator_row_3 : ∀ g : Fin 14, SeparatorOK 3 g := by
  decide +kernel

set_option maxHeartbeats 1000000 in
private lemma separator_row_4 : ∀ g : Fin 14, SeparatorOK 4 g := by
  decide +kernel

set_option maxHeartbeats 1000000 in
private lemma separator_row_5 : ∀ g : Fin 14, SeparatorOK 5 g := by
  decide +kernel

set_option maxHeartbeats 1000000 in
private lemma separator_row_6 : ∀ g : Fin 14, SeparatorOK 6 g := by
  decide +kernel

set_option maxHeartbeats 1000000 in
private lemma separator_row_7 : ∀ g : Fin 14, SeparatorOK 7 g := by
  decide +kernel

set_option maxHeartbeats 1000000 in
private lemma separator_row_8 : ∀ g : Fin 14, SeparatorOK 8 g := by
  decide +kernel

set_option maxHeartbeats 1000000 in
private lemma separator_row_9 : ∀ g : Fin 14, SeparatorOK 9 g := by
  decide +kernel

set_option maxHeartbeats 1000000 in
private lemma separator_row_10 : ∀ g : Fin 14, SeparatorOK 10 g := by
  decide +kernel

set_option maxHeartbeats 1000000 in
private lemma separator_row_11 : ∀ g : Fin 14, SeparatorOK 11 g := by
  decide +kernel

set_option maxHeartbeats 1000000 in
private lemma separator_row_12 : ∀ g : Fin 14, SeparatorOK 12 g := by
  decide +kernel

set_option maxHeartbeats 1000000 in
private lemma separator_row_13 : ∀ g : Fin 14, SeparatorOK 13 g := by
  decide +kernel

private lemma separator_ok (f g : Fin 14) : SeparatorOK f g := by
  fin_cases f
  · exact separator_row_0 g
  · exact separator_row_1 g
  · exact separator_row_2 g
  · exact separator_row_3 g
  · exact separator_row_4 g
  · exact separator_row_5 g
  · exact separator_row_6 g
  · exact separator_row_7 g
  · exact separator_row_8 g
  · exact separator_row_9 g
  · exact separator_row_10 g
  · exact separator_row_11 g
  · exact separator_row_12 g
  · exact separator_row_13 g


private def coord (i : Fin 3) (x : X) : ℝ := ![x 0, x 1, 1 - x 0 - x 1] i
private def ht (x : X) : ℝ := x 2

private def next (i : Fin 3) : Fin 3 := ![1, 2, 0] i
private def prev (i : Fin 3) : Fin 3 := ![2, 0, 1] i

private lemma coord_sum (i : Fin 3) (x : X) :
    coord i x + coord (next i) x + coord (prev i) x = 1 := by
  fin_cases i
  · change x 0 + x 1 + (1 - x 0 - x 1) = 1
    ring
  · change x 1 + (1 - x 0 - x 1) + x 0 = 1
    ring
  · change (1 - x 0 - x 1) + x 0 + x 1 = 1
    ring

private lemma coord_line (i : Fin 3) (x y : X) (r : ℝ) :
    coord i (lineMap x y r) = (1-r) * coord i x + r * coord i y := by
  fin_cases i
  all_goals simp [coord, lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma ht_line (x y : X) (r : ℝ) :
    ht (lineMap x y r) = (1-r) * ht x + r * ht y := by
  simp [ht, lineMap_apply_module, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

private lemma continuous_coord (i : Fin 3) : Continuous (coord i) := by
  fin_cases i
  · exact continuous_apply 0
  · exact continuous_apply 1
  · exact (continuous_const.sub (continuous_apply 0)).sub (continuous_apply 1)

private lemma continuous_ht : Continuous ht := continuous_apply 2

private def corner (i : Fin 3) (t : ℝ) : X :=
  ![if i = 0 then 1 else 0, if i = 1 then 1 else 0, t]

private def tip (i : Fin 3) : X :=
  ![if i = 0 then -1/10 else if prev i = 0 then 1/3 else 23/30,
    if i = 1 then -1/10 else if prev i = 1 then 1/3 else 23/30,
    2/3]

private def center : X := ![1/3, 1/3, 1/2]

private def weight (i : Fin 3) (j : Fin 3) (x : X) : ℝ :=
  ![1 - ht x + (10/3) * coord i x,
    ht x - coord (prev i) x + (10/3) * coord i x,
    coord (prev i) x + (10/3) * coord i x] j

private lemma continuous_weight (i j : Fin 3) : Continuous (weight i j) := by
  have hc := continuous_coord i
  have hp := continuous_coord (prev i)
  have hh := continuous_ht
  fin_cases j
  · exact (continuous_const.sub hh).add (continuous_const.mul hc)
  · exact (hh.sub hp).add (continuous_const.mul hc)
  · exact hp.add (continuous_const.mul hc)

private lemma weight_line (i j : Fin 3) (x y : X) (r : ℝ) :
    weight i j (lineMap x y r) = (1-r) * weight i j x + r * weight i j y := by
  fin_cases j <;> simp [weight, coord_line, ht_line] <;> ring

private def core : Set X :=
  {x | (∀ i, 0 ≤ coord i x) ∧ 0 ≤ ht x ∧ ht x ≤ 1}

private def bump (i : Fin 3) : Set X :=
  {x | coord i x ≤ 0 ∧ ∀ j, 0 ≤ weight i j x}

private def solid : Set X := core ∪ ⋃ i, bump i

private lemma mem_solid {x : X} : x ∈ solid ↔ x ∈ core ∨ ∃ i, x ∈ bump i := by
  simp [solid]

private lemma bump_bounds {i : Fin 3} {x : X} (h : x ∈ bump i) :
    0 ≤ ht x ∧ ht x ≤ 1 ∧
      (-23/3) * coord i x ≤ coord (next i) x ∧
      (-10/3) * coord i x ≤ coord (prev i) x := by
  obtain ⟨hi, hw⟩ := h
  have ha := hw 0
  have hb := hw 1
  have hc := hw 2
  have hs := coord_sum i x
  simp [weight] at ha hb hc
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

private lemma other_positions (i j : Fin 3) (h : j ≠ i) :
    j = next i ∨ j = prev i := by
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | decide

private lemma coord_other_nonneg {i j : Fin 3} (hji : j ≠ i) {x : X}
    (hx : x ∈ bump i) : 0 ≤ coord j x := by
  have hi : coord i x ≤ 0 := hx.1
  obtain ⟨_, _, hn, hp⟩ := bump_bounds hx
  rcases other_positions i j hji with rfl | rfl <;> linarith

private def coreOpen : Set X :=
  {x | (∀ i, 0 < coord i x) ∧ 0 < ht x ∧ ht x < 1}

private def bumpOpen (i : Fin 3) : Set X :=
  {x | (∀ j, 0 < weight i j x) ∧
    0 < coord (next i) x ∧ 0 < coord (prev i) x ∧ 0 < ht x ∧ ht x < 1}

private lemma isOpen_posAll {ι : Type*} [Finite ι] (f : ι → X → ℝ)
    (hf : ∀ i, Continuous (f i)) : IsOpen {x | ∀ i, 0 < f i x} := by
  rw [show {x | ∀ i, 0 < f i x} = ⋂ i, {x | 0 < f i x} by ext x; simp]
  exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (hf i))

private lemma isOpen_coreOpen : IsOpen coreOpen := by
  exact (isOpen_posAll coord continuous_coord).inter
    ((isOpen_lt continuous_const continuous_ht).inter (isOpen_lt continuous_ht continuous_const))

private lemma isOpen_bumpOpen (i : Fin 3) : IsOpen (bumpOpen i) := by
  exact (isOpen_posAll (weight i) (continuous_weight i)).inter
    ((isOpen_lt continuous_const (continuous_coord (next i))).inter
      ((isOpen_lt continuous_const (continuous_coord (prev i))).inter
        ((isOpen_lt continuous_const continuous_ht).inter (isOpen_lt continuous_ht continuous_const))))

private lemma coreOpen_subset : coreOpen ⊆ core := by
  rintro x ⟨hi, h0, h1⟩
  exact ⟨fun i => (hi i).le, h0.le, h1.le⟩

private lemma core_interior : coreOpen ⊆ interior core :=
  interior_maximal coreOpen_subset isOpen_coreOpen

private lemma bumpOpen_subset (i : Fin 3) : bumpOpen i ⊆ solid := by
  rintro x ⟨hw, hj, hk, h0, h1⟩
  apply mem_solid.mpr
  by_cases hi : coord i x ≤ 0
  · exact Or.inr ⟨i, hi, fun j => (hw j).le⟩
  · refine Or.inl ⟨fun j => ?_, h0.le, h1.le⟩
    by_cases he : j = i
    · subst j
      exact (le_of_not_ge hi)
    rcases other_positions i j he with rfl | rfl
    · exact hj.le
    · exact hk.le

private lemma bump_interior (i : Fin 3) : bumpOpen i ⊆ interior solid :=
  interior_maximal (bumpOpen_subset i) (isOpen_bumpOpen i)

private lemma center_coords (i : Fin 3) : coord i center = 1/3 := by
  fin_cases i <;> norm_num [center, coord]

private lemma center_height : ht center = 1/2 := by rfl

private lemma center_weight (i j : Fin 3) : 0 < weight i j center := by
  fin_cases j <;> norm_num [weight, center_coords, center_height]

private lemma center_coreOpen : center ∈ coreOpen :=
  ⟨fun i => by rw [center_coords]; norm_num,
    by rw [center_height]; norm_num, by rw [center_height]; norm_num⟩

private lemma center_star : IsStrictlyStarConvex solid := by
  have hsub : core ⊆ solid := Set.subset_union_left
  refine ⟨center, interior_mono hsub (core_interior center_coreOpen), ?_⟩
  intro y hy
  rw [openSegment_eq_image_lineMap]
  rintro _ ⟨r, ⟨hr0, hr1⟩, rfl⟩
  have hpos : ∀ a b : ℝ, 0 < a → 0 ≤ b → 0 < (1-r)*a + r*b :=
    fun a b ha hb => add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hr1) ha) (mul_nonneg hr0.le hb)
  have hheight (hy0 : 0 ≤ ht y) (hy1 : ht y ≤ 1) :
      0 < ht (lineMap center y r) ∧ ht (lineMap center y r) < 1 := by
    rw [ht_line, center_height]
    refine ⟨hpos _ _ (by norm_num) hy0, ?_⟩
    have := hpos (1-1/2) (1-ht y) (by norm_num) (by linarith)
    linarith
  rcases mem_solid.mp hy with ⟨hxy, hy0, hy1⟩ | ⟨i, hi⟩
  · exact interior_mono hsub (core_interior ⟨fun i => by
      rw [coord_line, center_coords]; exact hpos _ _ (by norm_num) (hxy i), hheight hy0 hy1⟩)
  · obtain ⟨hy0, hy1, hn, hp⟩ := bump_bounds hi
    apply bump_interior i
    refine ⟨fun j => ?_, ?_, ?_, hheight hy0 hy1⟩
    · rw [weight_line]
      exact hpos _ _ (center_weight i j) (hi.2 j)
    · rw [coord_line, center_coords]
      exact hpos _ _ (by norm_num) (by have := hi.1; linarith)
    · rw [coord_line, center_coords]
      exact hpos _ _ (by norm_num) (by have := hi.1; linarith)

private def vertices {m : ℕ} (v : Fin m → X) : Finset X :=
  Finset.univ.image v

private lemma coe_vertices {m : ℕ} (v : Fin m → X) :
    (vertices v : Set X) = range v := by
  classical
  simp [vertices]

private lemma hull_iff {m : ℕ} (v : Fin m → X) {x : X} :
    x ∈ convexHull ℝ (vertices v : Set X) ↔
      ∃ w : Fin m → ℝ, (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧ ∑ j, w j • v j = x := by
  rw [coe_vertices, convexHull_range_eq_exists_affineCombination]
  constructor
  · rintro ⟨s, w, h0, h1, hrep⟩
    let u := (s : Set (Fin m)).indicator w
    have hu : ∑ j, u j = 1 := by
      rw [Finset.sum_indicator_subset _ s.subset_univ, h1]
    refine ⟨u, fun j => indicator_nonneg (fun j hj => h0 j hj) _, hu, ?_⟩
    rw [← Finset.affineCombination_eq_linear_combination _ _ _ hu]
    exact (Finset.affineCombination_indicator_subset w v s.subset_univ).symm.trans hrep
  · rintro ⟨w, h0, h1, hrep⟩
    exact ⟨Finset.univ, w, fun _ _ => h0 _, h1, by
      rwa [Finset.affineCombination_eq_linear_combination _ _ _ h1]⟩

private lemma hull_vertex {m : ℕ} (v : Fin m → X) (j : Fin m) :
    v j ∈ convexHull ℝ (vertices v : Set X) := by
  apply subset_convexHull
  rw [coe_vertices]
  exact mem_range_self j

private lemma convex_ge (f : X → ℝ)
    (h : ∀ x y r, f (lineMap x y r) = (1-r) * f x + r*f y) (s : ℝ) :
    Convex ℝ {x | s ≤ f x} := by
  rw [convex_iff_segment_subset]
  intro x hx y hy
  rw [segment_eq_image_lineMap]
  rintro _ ⟨r, ⟨hr0, hr1⟩, rfl⟩
  change s ≤ f (lineMap x y r)
  rw [h]
  have h0 := mul_le_mul_of_nonneg_left (show s ≤ f x from hx) (sub_nonneg.mpr hr1)
  have h1 := mul_le_mul_of_nonneg_left (show s ≤ f y from hy) hr0
  linarith

private lemma convex_le (f : X → ℝ)
    (h : ∀ x y r, f (lineMap x y r) = (1-r) * f x + r*f y) (s : ℝ) :
    Convex ℝ {x | f x ≤ s} := by
  have hn (x y : X) (r : ℝ) :
      -f (lineMap x y r) = (1-r) * (-f x) + r*(-f y) := by rw [h]; ring
  convert convex_ge (fun x => -f x) hn (-s) using 1
  ext x
  simp

private lemma convex_core : Convex ℝ core := by
  change Convex ℝ ({x | ∀ i, 0 ≤ coord i x} ∩ ({x | 0 ≤ ht x} ∩ {x | ht x ≤ 1}))
  have hs : {x | ∀ i, 0 ≤ coord i x} = ⋂ i, {x | 0 ≤ coord i x} := by ext x; simp
  rw [hs]
  exact (convex_iInter (fun i => convex_ge (coord i) (coord_line i) 0)).inter
    ((convex_ge ht ht_line 0).inter (convex_le ht ht_line 1))

private lemma convex_bump (i : Fin 3) : Convex ℝ (bump i) := by
  change Convex ℝ ({x | coord i x ≤ 0} ∩ {x | ∀ j, 0 ≤ weight i j x})
  have hs : {x | ∀ j, 0 ≤ weight i j x} = ⋂ j, {x | 0 ≤ weight i j x} := by ext x; simp
  rw [hs]
  exact (convex_le (coord i) (coord_line i) 0).inter
    (convex_iInter (fun j => convex_ge (weight i j) (weight_line i j) 0))

private def coreVerts : Fin 6 → X :=
  ![corner 0 0, corner 1 0, corner 2 0, corner 0 1, corner 1 1, corner 2 1]

private def bumpVerts (i : Fin 3) : Fin 4 → X :=
  ![corner (next i) 0, corner (next i) 1, corner (prev i) 1, tip i]

private def bary (i : Fin 3) (x : X) : Fin 4 → ℝ :=
  ![weight i 0 x, weight i 1 x, weight i 2 x, -10 * coord i x]

private lemma bump_representation (i : Fin 3) (x : X) :
    ∑ j, bary i x j = 1 ∧ ∑ j, bary i x j • bumpVerts i j = x := by
  have hsum := coord_sum i x
  constructor
  · simp [bary, weight, Fin.sum_univ_succ, Matrix.cons_val_two]
    ring
  · funext j
    fin_cases i <;> fin_cases j <;>
      norm_num [bary, weight, bumpVerts, corner, tip, next, prev, coord, ht,
        Fin.sum_univ_succ, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_two, Fin.ext_iff] <;> (ring_nf <;> rfl)

private lemma core_eq_hull : core = convexHull ℝ (vertices coreVerts : Set X) := by
  apply Subset.antisymm _ (convexHull_min ?_ convex_core)
  · intro x hx
    obtain ⟨hi, h0, h1⟩ := hx
    let w : Fin 6 → ℝ :=
      ![(1-ht x)*coord 0 x, (1-ht x)*coord 1 x, (1-ht x)*coord 2 x,
        ht x*coord 0 x, ht x*coord 1 x, ht x*coord 2 x]
    refine (hull_iff coreVerts).2 ⟨w, ?_, ?_, ?_⟩
    · intro j
      fin_cases j <;>
        first | exact mul_nonneg (sub_nonneg.mpr h1) (hi _) | exact mul_nonneg h0 (hi _)
    · have h := coord_sum 0 x
      simp [w, Fin.sum_univ_succ]
      change (1-ht x)*coord 0 x + ((1-ht x)*coord 1 x + ((1-ht x)*coord 2 x +
        (ht x*coord 0 x + (ht x*coord 1 x + ht x*coord 2 x)))) = 1
      change coord 0 x + coord 1 x + coord 2 x = 1 at h
      linear_combination (1 - ht x) * h + ht x * h
    · funext j
      fin_cases j <;>
        norm_num [w, coreVerts, corner, coord, ht,
          Fin.sum_univ_succ, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_two, Fin.ext_iff] <;> (ring_nf <;> rfl)
  · rw [coe_vertices]
    rintro _ ⟨j, rfl⟩
    refine ⟨fun i => ?_, ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [coreVerts, corner, coord, Matrix.cons_val_two, Fin.ext_iff]
    · fin_cases j <;> norm_num [coreVerts, corner, ht, Matrix.cons_val_two]
    · fin_cases j <;> norm_num [coreVerts, corner, ht, Matrix.cons_val_two]

private lemma bump_eq_hull (i : Fin 3) : bump i = convexHull ℝ (vertices (bumpVerts i) : Set X) := by
  apply Subset.antisymm _ (convexHull_min ?_ (convex_bump i))
  · intro x hx
    refine (hull_iff _).2 ⟨bary i x, ?_, bump_representation i x⟩
    intro j
    fin_cases j
    · exact hx.2 0
    · exact hx.2 1
    · exact hx.2 2
    · change 0 ≤ -10 * coord i x
      have := hx.1
      linarith
  · rw [coe_vertices]
    rintro _ ⟨j, rfl⟩
    refine ⟨?_, fun k => ?_⟩
    · fin_cases i <;> fin_cases j <;>
        norm_num [bumpVerts, corner, tip, next, prev, coord, Matrix.cons_val_two, Fin.ext_iff]
    · fin_cases i <;> fin_cases j <;> fin_cases k <;>
        norm_num [bumpVerts, corner, tip, next, prev, coord, ht, weight, Matrix.cons_val_two, Matrix.cons_val_three, Fin.ext_iff]

private lemma solid_finitePolyhedron : FinitePolyhedron solid := by
  let F : Option (Fin 3) → Finset X := fun i => i.elim (vertices coreVerts) (fun j => vertices (bumpVerts j))
  refine ⟨range F, finite_range _, ?_⟩
  ext x
  simp only [mem_iUnion, mem_range, exists_prop, exists_exists_eq_and]
  rw [mem_solid, core_eq_hull]
  simp only [bump_eq_hull]
  constructor
  · rintro (h | ⟨j, h⟩)
    · exact ⟨none, h⟩
    · exact ⟨some j, h⟩
  · rintro ⟨j, hj⟩
    cases j
    · exact Or.inl hj
    · exact Or.inr ⟨_, hj⟩

private lemma solid_closed : IsClosed solid := by
  unfold solid
  rw [core_eq_hull]
  exact ((vertices coreVerts).finite_toSet.isClosed_convexHull (𝕜 := ℝ)).union
    (isClosed_iUnion_of_finite (fun i => by
      rw [bump_eq_hull]
      exact (vertices (bumpVerts i)).finite_toSet.isClosed_convexHull (𝕜 := ℝ)))

private def cap (b : Bool) : Set X :=
  {x ∈ core | ht x = if b then 1 else 0}

private def flat (i : Fin 3) : Set X :=
  {x ∈ core | coord i x = 0 ∧ ht x ≤ coord (prev i) x}

private def side (i j : Fin 3) : Set X :=
  {x ∈ bump i | weight i j x = 0}

private lemma outside_from_coord {x : X} (i : Fin 3)
    (hi : coord i x < 0) (hw : ∃ j, weight i j x < 0) : x ∉ solid := by
  rintro hx
  rcases mem_solid.mp hx with hc | ⟨j, hb⟩
  · exact (not_le_of_gt hi) (hc.1 i)
  · by_cases hj : i = j
    · subst j
      obtain ⟨k, hk⟩ := hw
      exact (not_le_of_gt hk) (hb.2 k)
    · exact (not_le_of_gt hi) (coord_other_nonneg hj hb)

private lemma solid_height {x : X} (hx : x ∈ solid) : 0 ≤ ht x ∧ ht x ≤ 1 := by
  rcases mem_solid.mp hx with hc | ⟨_, hb⟩
  · exact hc.2
  · exact ⟨(bump_bounds hb).1, (bump_bounds hb).2.1⟩

private lemma frontier_from_ray {x : X} (hx : x ∈ solid)
    (hr : ∀ r : ℝ, 1 < r → lineMap center x r ∉ solid) : x ∈ frontier solid := by
  rw [frontier, solid_closed.closure_eq]
  refine ⟨hx, ?_⟩
  intro hi
  let S := (lineMap center x : ℝ → X) ⁻¹' interior solid
  have hcont : Continuous (lineMap center x : ℝ → X) := by
    change Continuous (fun r : ℝ => lineMap center x r)
    simp only [lineMap_apply_module]
    exact ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hopen : IsOpen S := isOpen_interior.preimage hcont
  have hS : (1 : ℝ) ∈ S := by
    change lineMap center x 1 ∈ interior solid
    simpa using hi
  have hc : (1 : ℝ) ∈ closure (Ioi 1) := by rw [closure_Ioi]; exact mem_Ici.mpr le_rfl
  obtain ⟨r, hS', hr'⟩ := mem_closure_iff_nhds.mp hc S (hopen.mem_nhds hS)
  exact hr r hr' (interior_subset hS')

private lemma decreasing_ray (x : X) (f : X → ℝ)
    (h : ∀ x y r, f (lineMap x y r) = (1-r) * f x + r * f y)
    (hc : 0 < f center) (hx : f x ≤ 0) (r : ℝ) (hr : 1 < r) :
    f (lineMap center x r) < 0 := by
  rw [h]
  exact add_neg_of_neg_of_nonpos (mul_neg_of_neg_of_pos (sub_neg.mpr hr) hc)
    (mul_nonpos_of_nonneg_of_nonpos (by linarith) hx)

private lemma cap_frontier (b : Bool) : cap b ⊆ frontier solid := by
  intro x hx
  have hs := mem_solid.mpr (Or.inl hx.1)
  apply frontier_from_ray hs
  intro r hr hP
  obtain ⟨h0, h1⟩ := solid_height hP
  simp only [ht_line, center_height] at h0 h1
  cases b
  · have h : ht x = 0 := hx.2
    rw [h] at h0
    linarith
  · have h : ht x = 1 := hx.2
    rw [h] at h1
    linarith

private lemma flat_frontier (i : Fin 3) : flat i ⊆ frontier solid := by
  rintro x ⟨hx, hi, hh⟩
  apply frontier_from_ray (mem_solid.mpr (Or.inl hx))
  intro r hr
  apply outside_from_coord i
  · exact decreasing_ray x (coord i) (coord_line i) (by rw [center_coords]; norm_num) hi.le r hr
  · refine ⟨1, decreasing_ray x (weight i 1) (weight_line i 1) (center_weight i 1) ?_ r hr⟩
    change ht x - coord (prev i) x + (10/3) * coord i x ≤ 0
    linarith

private lemma side_frontier (i j : Fin 3) : side i j ⊆ frontier solid := by
  rintro x ⟨hx, hj⟩
  apply frontier_from_ray (mem_solid.mpr (Or.inr ⟨i, hx⟩))
  intro r hr
  apply outside_from_coord i
  · exact decreasing_ray x (coord i) (coord_line i) (by rw [center_coords]; norm_num) hx.1 r hr
  · exact ⟨j, decreasing_ray x (weight i j) (weight_line i j) (center_weight i j) hj.le r hr⟩

private lemma interior_bump_of_weights {i : Fin 3} {x : X}
    (hx : x ∈ bump i) (hw : ∀ j, 0 < weight i j x) : x ∈ interior solid := by
  have hi := hx.1
  have h0 := hw 0
  have h1 := hw 1
  have h2 := hw 2
  have hsum := coord_sum i x
  simp [weight] at h0 h1 h2
  apply bump_interior i
  refine ⟨hw, ?_, ?_, ?_, ?_⟩ <;> linarith

private lemma frontier_cover {x : X} (hx : x ∈ frontier solid) :
    (∃ b, x ∈ cap b) ∨ (∃ i, x ∈ flat i) ∨ ∃ i j, x ∈ side i j := by
  have hn := hx.2
  have hs : x ∈ solid := by simpa [frontier, solid_closed.closure_eq] using hx.1
  have bumpCase (i : Fin 3) (hx : x ∈ bump i) :
      ∃ j, x ∈ side i j := by
    by_contra! h
    apply hn (interior_bump_of_weights hx ?_)
    intro j
    exact lt_of_le_of_ne (hx.2 j) (Ne.symm (fun he => h j ⟨hx, he⟩))
  rcases mem_solid.mp hs with hc | ⟨i, hb⟩
  · have ⟨hco, h0, h1⟩ := hc
    rcases h0.eq_or_lt with h0 | h0
    · exact Or.inl ⟨false, hc, h0.symm⟩
    rcases h1.eq_or_lt with h1 | h1
    · exact Or.inl ⟨true, hc, h1⟩
    have he : ∃ i, coord i x = 0 := by
      by_contra! h
      apply hn (interior_mono (Set.subset_union_left : core ⊆ solid) (core_interior ?_))
      exact ⟨fun i => lt_of_le_of_ne (hco i) (Ne.symm (h i)), h0, h1⟩
    obtain ⟨i, hi⟩ := he
    by_cases hh : ht x ≤ coord (prev i) x
    · exact Or.inr (Or.inl ⟨i, hc, hi, hh⟩)
    · have hb : x ∈ bump i := by
        refine ⟨hi.le, ?_⟩
        intro j
        have hprev := hco (prev i)
        fin_cases j <;> simp [weight, hi] <;> linarith
      exact Or.inr (Or.inr ⟨i, bumpCase i hb⟩)
  · exact Or.inr (Or.inr ⟨i, bumpCase i hb⟩)


private def capVerts (b : Bool) : Fin 3 → X :=
  fun i => corner i (if b then 1 else 0)

private def flatVerts (i : Fin 3) : Fin 3 → X :=
  ![corner (next i) 0, corner (prev i) 0, corner (prev i) 1]

private def skipVertex (j : Fin 3) : Fin 3 → Fin 4 :=
  ![![1, 2, 3], ![0, 2, 3], ![0, 1, 3]] j

private def sideVerts (i j : Fin 3) : Fin 3 → X := bumpVerts i ∘ skipVertex j

private lemma convex_eq (f : X → ℝ)
    (h : ∀ x y r, f (lineMap x y r) = (1-r) * f x + r*f y) (s : ℝ) :
    Convex ℝ {x | f x = s} := by
  convert (convex_ge f h s).inter (convex_le f h s) using 1
  ext x
  exact ⟨fun hx => ⟨hx.ge, hx.le⟩, fun hx => le_antisymm hx.2 hx.1⟩

private lemma cap_hull (b : Bool) : cap b = convexHull ℝ (vertices (capVerts b) : Set X) := by
  apply Subset.antisymm _ (convexHull_min ?_ (convex_core.inter (convex_eq ht ht_line _)))
  · intro x hx
    obtain ⟨⟨hi, _, _⟩, hht⟩ := hx
    refine (hull_iff _).2 ⟨fun j => coord j x, hi, ?_, ?_⟩
    · rw [Fin.sum_univ_three]
      exact coord_sum 0 x
    · have hsum : ∑ j, coord j x = 1 := by rw [Fin.sum_univ_three]; exact coord_sum 0 x
      funext j
      fin_cases j
      · change (∑ k, coord k x • capVerts b k) 0 = x 0
        norm_num [capVerts, corner, coord, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply]
      · change (∑ k, coord k x • capVerts b k) 1 = x 1
        norm_num [capVerts, corner, coord, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply]
      · change (∑ k, coord k x • capVerts b k) 2 = x 2
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        change (∑ k, coord k x * (if b then 1 else 0)) = x 2
        rw [← Finset.sum_mul, hsum, one_mul]
        exact hht.symm
  · rw [coe_vertices]
    rintro _ ⟨j, rfl⟩
    refine ⟨⟨fun i => ?_, ?_, ?_⟩, ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [capVerts, corner, coord, Matrix.cons_val_two]
    · cases b <;> norm_num [capVerts, corner, ht, Matrix.cons_val_two]
    · cases b <;> norm_num [capVerts, corner, ht, Matrix.cons_val_two]
    · rfl

private lemma flat_hull (i : Fin 3) : flat i = convexHull ℝ (vertices (flatVerts i) : Set X) := by
  have hl (x y : X) (r : ℝ) :
      (ht (lineMap x y r) - coord (prev i) (lineMap x y r)) =
      (1-r)*(ht x - coord (prev i) x) + r*(ht y - coord (prev i) y) := by
    rw [ht_line, coord_line]
    ring
  have hc : Convex ℝ (flat i) := by
    convert convex_core.inter
      ((convex_eq (coord i) (coord_line i) 0).inter
        (convex_le (fun x => ht x - coord (prev i) x) hl 0)) using 1
    ext x
    simp [flat]
    tauto
  apply Subset.antisymm _ (convexHull_min ?_ hc)
  · intro x hx
    obtain ⟨⟨hi, h0, _⟩, hz, hh⟩ := hx
    let w : Fin 3 → ℝ := ![coord (next i) x, coord (prev i) x - ht x, ht x]
    refine (hull_iff _).2 ⟨w, ?_, ?_, ?_⟩
    · intro j
      fin_cases j
      · exact hi _
      · exact sub_nonneg.mpr hh
      · exact h0
    · have hs := coord_sum i x
      simp [w, Fin.sum_univ_three, Matrix.cons_val_two]
      linarith
    · funext j
      fin_cases i <;> fin_cases j <;>
        norm_num [w, flatVerts, corner, coord, ht, next, prev,
          Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_two, Fin.ext_iff] at hz ⊢ <;>
        first | rfl | linarith
  · rw [coe_vertices]
    rintro _ ⟨j, rfl⟩
    refine ⟨⟨fun k => ?_, ?_, ?_⟩, ?_, ?_⟩
    all_goals
      fin_cases i <;> fin_cases j
    all_goals try fin_cases k
    all_goals norm_num [flatVerts, corner, coord, ht, next, prev, Matrix.cons_val_two, Fin.ext_iff]

private lemma side_hull (i j : Fin 3) :
    side i j = convexHull ℝ (vertices (sideVerts i j) : Set X) := by
  apply Subset.antisymm _ (convexHull_min ?_
    ((convex_bump i).inter (convex_eq (weight i j) (weight_line i j) 0)))
  · intro x hx
    obtain ⟨⟨hi, hw⟩, hj⟩ := hx
    obtain ⟨hs, hr⟩ := bump_representation i x
    have ht : 0 ≤ -10 * coord i x := by linarith
    let w : Fin 3 → ℝ := fun k => bary i x (skipVertex j k)
    refine (hull_iff _).2 ⟨w, ?_, ?_, ?_⟩
    · intro k
      fin_cases j <;> fin_cases k <;> first | exact hw 0 | exact hw 1 | exact hw 2 | exact ht
    · fin_cases j
      · change weight i 0 x = 0 at hj
        simpa [w, skipVertex, bary, Fin.sum_univ_succ, Matrix.cons_val_two, hj] using hs
      · change weight i 1 x = 0 at hj
        simpa [w, skipVertex, bary, Fin.sum_univ_succ, Matrix.cons_val_two, hj] using hs
      · change weight i 2 x = 0 at hj
        simpa [w, skipVertex, bary, Fin.sum_univ_succ, Matrix.cons_val_two, hj] using hs
    · fin_cases j
      · change weight i 0 x = 0 at hj
        simpa [w, skipVertex, bary, sideVerts, Fin.sum_univ_succ, Matrix.cons_val_two, hj] using hr
      · change weight i 1 x = 0 at hj
        simpa [w, skipVertex, bary, sideVerts, Fin.sum_univ_succ, Matrix.cons_val_two, hj] using hr
      · change weight i 2 x = 0 at hj
        simpa [w, skipVertex, bary, sideVerts, Fin.sum_univ_succ, Matrix.cons_val_two, hj] using hr
  · rw [coe_vertices]
    rintro _ ⟨k, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [bump_eq_hull]
      exact hull_vertex (bumpVerts i) (skipVertex j k)
    · fin_cases i <;> fin_cases j <;> fin_cases k <;>
        norm_num [sideVerts, bumpVerts, skipVertex, Function.comp_apply, corner,
          tip, next, prev, coord, ht, weight, Matrix.cons_val_two, Matrix.cons_val_three, Fin.ext_iff]


/- The first six vertices are the prism corners, followed by the three tetrahedron tips.
The panels are the two caps followed by four triangles on each of the three prism sides. -/
private def point (k : Fin 9) : X :=
  match k.val with
  | 0 => ![1, 0, 0]
  | 1 => ![0, 1, 0]
  | 2 => ![0, 0, 0]
  | 3 => ![1, 0, 1]
  | 4 => ![0, 1, 1]
  | 5 => ![0, 0, 1]
  | 6 => ![-1/10, 23/30, 2/3]
  | 7 => ![1/3, -1/10, 2/3]
  | _ => ![23/30, 1/3, 2/3]


private def panel (f : Fin 14) : Fin 3 → X := point ∘ label f

private def capPanel (b : Bool) : Fin 14 := if b then 1 else 0
private def flatPanel (i : Fin 3) : Fin 14 := ![2, 6, 10] i
private def sidePanel (i j : Fin 3) : Fin 14 := ![![3, 4, 5], ![7, 8, 9], ![11, 12, 13]] i j

private lemma panel_cap (b : Bool) : panel (capPanel b) = capVerts b := by
  funext k
  cases b <;> fin_cases k <;> rfl

private lemma panel_flat (i : Fin 3) : panel (flatPanel i) = flatVerts i := by
  funext k
  fin_cases i <;> fin_cases k <;> rfl

private lemma panel_side (i j : Fin 3) : panel (sidePanel i j) = sideVerts i j := by
  funext k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [panel, point, label, sidePanel, sideVerts, bumpVerts, skipVertex, Function.comp_apply,
      corner, tip, next, prev, Matrix.cons_val_two, Matrix.cons_val_three, Fin.ext_iff]

private lemma panel_kind (f : Fin 14) :
    (∃ b, capPanel b = f) ∨ (∃ i, flatPanel i = f) ∨ ∃ i j, sidePanel i j = f := by
  fin_cases f <;> decide

private lemma panel_cover : (⋃ f : Fin 14, convexHull ℝ (vertices (panel f) : Set X)) =
    frontier solid := by
  ext x
  constructor
  · intro hx
    obtain ⟨f, hf⟩ := mem_iUnion.mp hx
    rcases panel_kind f with ⟨b, rfl⟩ | ⟨i, rfl⟩ | ⟨i, j, rfl⟩
    · rw [panel_cap, ← cap_hull] at hf
      exact cap_frontier _ hf
    · rw [panel_flat, ← flat_hull] at hf
      exact flat_frontier _ hf
    · rw [panel_side, ← side_hull] at hf
      exact side_frontier _ _ hf
  · intro hx
    rcases frontier_cover hx with ⟨b, hb⟩ | ⟨i, hi⟩ | ⟨i, j, hij⟩
    · rw [cap_hull] at hb
      exact mem_iUnion.mpr ⟨capPanel b, panel_cap b ▸ hb⟩
    · rw [flat_hull] at hi
      exact mem_iUnion.mpr ⟨flatPanel i, panel_flat i ▸ hi⟩
    · rw [side_hull] at hij
      exact mem_iUnion.mpr ⟨sidePanel i j, panel_side i j ▸ hij⟩

set_option maxHeartbeats 2000000 in
private lemma panel_independent (f : Fin 14) : AffineIndependent ℝ (panel f) := by
  rw [affineIndependent_iff_of_fintype]
  intro w hs he j
  rw [Finset.weightedVSub_eq_linear_combination _ hs] at he
  have hx := congrFun he 0
  have hy := congrFun he 1
  have hz := congrFun he 2
  simp only [Fin.sum_univ_three] at hs
  have hw : w 0 = 0 ∧ w 1 = 0 ∧ w 2 = 0 := by
    fin_cases f <;>
      norm_num [panel, point, label, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply,
        Pi.zero_apply, smul_eq_mul, Matrix.cons_val_two] at hx hy hz <;>
      exact ⟨by linarith, by linarith, by linarith⟩
  fin_cases j
  · exact hw.1
  · exact hw.2.1
  · exact hw.2.2


private lemma point_scaled (k : Fin 9) (i : Fin 3) :
    30 * point k i = (intPoint k i : ℝ) := by
  fin_cases k <;> fin_cases i <;> norm_num [point, intPoint, Matrix.cons_val_two]


private def realEval (p : ℤ × ℤ × ℤ × ℤ) (x : X) : ℝ :=
  (p.1 : ℝ) + p.2.1 * (30*x 0) + p.2.2.1 * (30*x 1) + p.2.2.2 * (30*x 2)

private lemma realEval_panel (p : ℤ × ℤ × ℤ × ℤ) (f : Fin 14) (i : Fin 3) :
    realEval p (panel f i) = (intEval p (label f i) : ℝ) := by
  simp [realEval, panel, Function.comp_apply, point_scaled, intEval]

private lemma realEval_sum (p : ℤ × ℤ × ℤ × ℤ) (v : Fin 3 → X) (w : Fin 3 → ℝ)
    (hw : ∑ i, w i = 1) :
    realEval p (∑ i, w i • v i) = ∑ i, w i * realEval p (v i) := by
  simp only [Fin.sum_univ_three, realEval, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hw ⊢
  linear_combination -(p.1 : ℝ) * hw


private lemma panel_support (f g : Fin 14) (w u : Fin 3 → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, 0 ≤ u i)
    (hs : ∑ i, w i = 1) (ht : ∑ i, u i = 1)
    (he : ∑ i, w i • panel f i = ∑ i, u i • panel g i) (j : Fin 3) :
    w j = 0 ∨ ∃ k, label f j = label g k := by
  let p := separator f g
  have hnonneg (i : Fin 3) : 0 ≤ w i * realEval p (panel f i) := by
    apply mul_nonneg (hw i)
    rw [realEval_panel]
    exact_mod_cast (separator_ok f g i).1
  have hnonpos (i : Fin 3) : u i * realEval p (panel g i) ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos (hu i)
    rw [realEval_panel]
    exact_mod_cast (separator_ok f g i).2.1
  have hsum : ∑ i, w i * realEval p (panel f i) ≤ 0 := by
    rw [← realEval_sum p _ _ hs, he, realEval_sum p _ _ ht]
    exact Finset.sum_nonpos (fun i _ => hnonpos i)
  have hle := (Finset.single_le_sum (fun i _ => hnonneg i) (Finset.mem_univ j)).trans hsum
  rcases (separator_ok f g j).2.2 with hp | hm
  · left
    have hp' : 0 < realEval p (panel f j) := by
      rw [realEval_panel]
      exact_mod_cast hp
    exact le_antisymm (nonpos_of_mul_nonpos_left hle hp') (hw j)
  · exact Or.inr hm


private lemma mem_vertices_image {m : ℕ} (v : Fin m → X) (j : Fin m) : v j ∈ vertices v := by
  rw [← Finset.mem_coe, coe_vertices]
  exact mem_range_self j

private lemma panels_inter (f g : Fin 14) {x : X}
    (hf : x ∈ convexHull ℝ (vertices (panel f) : Set X))
    (hg : x ∈ convexHull ℝ (vertices (panel g) : Set X)) :
    x ∈ convexHull ℝ ((vertices (panel f) : Set X) ∩ (vertices (panel g) : Set X)) := by
  classical
  obtain ⟨w, hw, hs, hrw⟩ := (hull_iff _).mp hf
  obtain ⟨u, hu, ht, hru⟩ := (hull_iff _).mp hg
  let s : Finset (Fin 3) := Finset.univ.filter (fun j => w j ≠ 0)
  have hm : ∀ j ∈ s, panel f j ∈ (vertices (panel f) : Set X) ∩ (vertices (panel g) : Set X) := by
    intro j hj
    have hn := (Finset.mem_filter.mp hj).2
    obtain ⟨k, hk⟩ := (panel_support f g w u hw hu hs ht (hrw.trans hru.symm) j).resolve_left hn
    refine ⟨mem_vertices_image _ _, ?_⟩
    change point (label f j) ∈ (vertices (panel g) : Set X)
    rw [hk]
    exact mem_vertices_image (panel g) k
  have hzero {j : Fin 3} (hj : j ∉ s) : w j = 0 := by
    by_contra h
    exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hws : ∑ j ∈ s, w j = 1 := by
    rw [Finset.sum_subset (Finset.subset_univ s) (fun j _ hj => hzero hj), hs]
  have hrs : ∑ j ∈ s, w j • panel f j = x := by
    rw [Finset.sum_subset (Finset.subset_univ s) (fun j _ hj => by rw [hzero hj, zero_smul]), hrw]
  rw [← hrs, ← Finset.centerMass_eq_of_sum_1 _ _ hws]
  exact s.centerMass_mem_convexHull (fun j _ => hw j) (by rw [hws]; exact zero_lt_one) hm

private lemma panel_finset_independent (f : Fin 14) :
    AffineIndependent ℝ ((↑) : vertices (panel f) → X) := by
  change AffineIndependent ℝ ((↑) : ((vertices (panel f) : Set X)) → X)
  rw [coe_vertices]
  exact (panel_independent f).range

private def rawFaces : Set (Finset X) := {s | ∃ f, s ⊆ vertices (panel f)}

private def boundaryComplex : SimplicialComplex ℝ X :=
  SimplicialComplex.ofErase rawFaces
    (by
      rintro s ⟨f, hf⟩
      exact (panel_finset_independent f).mono hf)
    (by
      rintro s t h ⟨f, hf⟩
      exact ⟨f, h.trans hf⟩)
    (by
      rintro s ⟨f, hf⟩ t ⟨g, hg⟩ x ⟨hs, ht⟩
      have hp := panels_inter f g
        (convexHull_mono (Finset.coe_subset.mpr hf) hs)
        (convexHull_mono (Finset.coe_subset.mpr hg) ht)
      have hp' : x ∈ convexHull ℝ ((vertices (panel f) ∩ vertices (panel g) : Finset X) : Set X) := by
        simpa only [Finset.coe_inter] using hp
      have hfirst : x ∈ convexHull ℝ ((s ∩ (vertices (panel f) ∩ vertices (panel g)) : Finset X) : Set X) := by
        rw [Finset.coe_inter, (panel_finset_independent f).convexHull_inter hf Finset.inter_subset_left]
        exact ⟨hs, hp'⟩
      have hsmall : x ∈ convexHull ℝ ((s ∩ vertices (panel g) : Finset X) : Set X) := by
        apply convexHull_mono _ hfirst
        simp only [Finset.coe_inter]
        exact fun _ hx => ⟨hx.1, hx.2.2⟩
      have hlast : x ∈ convexHull ℝ (((s ∩ vertices (panel g)) ∩ t : Finset X) : Set X) := by
        rw [Finset.coe_inter, (panel_finset_independent g).convexHull_inter Finset.inter_subset_right hg]
        exact ⟨hsmall, ht⟩
      exact convexHull_mono (by
        simp only [Finset.coe_inter]
        exact fun _ hx => ⟨hx.1.1, hx.2⟩) hlast)


private lemma mem_boundaryComplex {s : Finset X} :
    s ∈ boundaryComplex.faces ↔ (∃ f, s ⊆ vertices (panel f)) ∧ s.Nonempty := by
  classical
  change (s ∈ rawFaces ∧ s ∉ ({∅} : Set (Finset X))) ↔ _
  simp [rawFaces, Finset.nonempty_iff_ne_empty]

private lemma panel_faces (f : Fin 14) : vertices (panel f) ∈ boundaryComplex.faces :=
  mem_boundaryComplex.mpr ⟨⟨f, le_rfl⟩, Finset.image_nonempty.mpr Finset.univ_nonempty⟩

private lemma boundary_simplicial : IsSimplicialBoundary solid boundaryComplex := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · have h :
      boundaryComplex.faces ⊆ ⋃ f : Fin 14, (↑(vertices (panel f)).powerset : Set (Finset X)) := by
      intro s hs
      obtain ⟨⟨f, hf⟩, _⟩ := mem_boundaryComplex.mp hs
      exact mem_iUnion.mpr ⟨f, Finset.mem_powerset.mpr hf⟩
    exact (Set.finite_iUnion (fun f => Finset.finite_toSet _)).subset h
  · rw [← panel_cover]
    ext x
    constructor
    · intro hx
      obtain ⟨s, hs, hx⟩ := SimplicialComplex.mem_space_iff.mp hx
      obtain ⟨⟨f, hf⟩, _⟩ := mem_boundaryComplex.mp hs
      exact mem_iUnion.mpr ⟨f, convexHull_mono (Finset.coe_subset.mpr hf) hx⟩
    · intro hx
      obtain ⟨f, hf⟩ := mem_iUnion.mp hx
      exact SimplicialComplex.mem_space_iff.mpr ⟨_, panel_faces f, hf⟩
  · intro s hs
    obtain ⟨hs, hmax⟩ := SimplicialComplex.mem_facets.mp hs
    obtain ⟨⟨f, hf⟩, _⟩ := mem_boundaryComplex.mp hs
    rw [hmax _ (panel_faces f) hf]
    exact (Finset.card_image_of_injective _ (panel_independent f).injective).trans (by simp)


private lemma core_corner (i : Fin 3) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    corner i t ∈ core := by
  refine ⟨fun j => ?_, h0, h1⟩
  fin_cases i <;> fin_cases j <;> norm_num [corner, coord, Matrix.cons_val_two]

private lemma closure_of_simplex_interior (s : Finset X)
    (hint : (interior (convexHull ℝ (s : Set X))).Nonempty) :
    convexHull ℝ (s : Set X) ⊆ closure (interior (convexHull ℝ (s : Set X))) := by
  rw [(convex_convexHull ℝ (s : Set X)).closure_interior_eq_closure_of_nonempty_interior hint]
  exact subset_closure

private lemma inner_simplex_core (i : Fin 3) (s : Finset X)
    (hint : (interior (convexHull ℝ (s : Set X))).Nonempty)
    (hsub : vertices (flatVerts i) ⊆ s) (hs : convexHull ℝ (s : Set X) ⊆ solid) :
    ∃ x ∈ interior (convexHull ℝ (s : Set X)), x ∈ interior core := by
  let z : X := ∑ j : Fin 3, (1/3 : ℝ) • flatVerts i j
  have hz : z ∈ closure (interior (convexHull ℝ (s : Set X))) := by
    apply closure_of_simplex_interior s hint
    apply convexHull_mono (Finset.coe_subset.mpr hsub)
    exact (hull_iff (flatVerts i)).mpr ⟨fun _ => 1/3, fun _ => by norm_num, by norm_num, rfl⟩
  let U : Set X := {x | 0 < coord (next i) x ∧ 0 < coord (prev i) x ∧
    0 < ht x ∧ ht x < 1 ∧ weight i 1 x < 0}
  have hu : IsOpen U :=
    (isOpen_lt continuous_const (continuous_coord (next i))).inter
      ((isOpen_lt continuous_const (continuous_coord (prev i))).inter
        ((isOpen_lt continuous_const continuous_ht).inter ((isOpen_lt continuous_ht continuous_const).inter
          (isOpen_lt (continuous_weight i 1) continuous_const))))
  have hzU : z ∈ U := by
    change 0 < coord (next i) z ∧ 0 < coord (prev i) z ∧ 0 < ht z ∧ ht z < 1 ∧ weight i 1 z < 0
    fin_cases i <;>
      norm_num [z, weight, flatVerts, next, prev, corner, coord, ht, Fin.sum_univ_three,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_two, Fin.ext_iff]
  obtain ⟨x, hxU, hx⟩ := mem_closure_iff_nhds.mp hz U (hu.mem_nhds hzU)
  have hsolid := interior_mono hs hx
  obtain ⟨hnext, hprev, h0, h1, hw⟩ := hxU
  have hnonneg : 0 ≤ coord i x := by
    by_contra! hn
    exact outside_from_coord i hn ⟨1, hw⟩ (interior_subset hsolid)
  have hpos : 0 < coord i x := by
    by_contra! hn
    have he := le_antisymm hn hnonneg
    have hflat : x ∈ flat i := by
      refine ⟨⟨fun j => ?_, h0.le, h1.le⟩, he, ?_⟩
      · by_cases hj : j = i
        · simpa [hj] using hnonneg
        · rcases other_positions i j hj with rfl | rfl
          · exact hnext.le
          · exact hprev.le
      · change ht x - coord (prev i) x + (10/3)*coord i x < 0 at hw
        linarith
    exact (flat_frontier i hflat).2 hsolid
  refine ⟨x, hx, core_interior ⟨fun j => ?_, h0, h1⟩⟩
  by_cases hj : j = i
  · simpa [hj] using hpos
  rcases other_positions i j hj with rfl | rfl
  · exact hnext
  · exact hprev

private lemma corner_coord (i j : Fin 3) (t : ℝ) :
    coord i (corner j t) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [coord, corner, Matrix.cons_val_two, Fin.ext_iff]

private lemma corner_eq_iff (i j : Fin 3) (t u : ℝ) :
    corner i t = corner j u ↔ i = j ∧ t = u := by
  constructor
  · intro h
    refine ⟨?_, congrArg ht h⟩
    by_contra hn
    have hc := congrArg (coord i) h
    simp [corner_coord, hn] at hc
  · rintro ⟨rfl, rfl⟩
    rfl

private lemma next_ne_prev (i : Fin 3) : next i ≠ prev i := by
  fin_cases i <;> decide

private lemma diagonals_midpoint (i : Fin 3) :
    lineMap (corner (next i) 0) (corner (prev i) 1) (1/2 : ℝ) =
      lineMap (corner (next i) 1) (corner (prev i) 0) (1/2 : ℝ) := by
  funext k
  fin_cases k <;>
    norm_num [lineMap_apply_module, corner, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_two]

private lemma corner_boundary (i : Fin 3) (b : Bool) :
    {corner i (if b then 1 else 0)} ∈ boundaryComplex.faces := by
  apply boundaryComplex.down_closed (panel_faces (capPanel b)) _ (Finset.singleton_nonempty _)
  rw [panel_cap, Finset.singleton_subset_iff]
  exact mem_vertices_image (capVerts b) i

private lemma strict_side (K : SimplicialComplex ℝ X)
    (hfinite : K.faces.Finite) (hspace : K.space = solid)
    (hsize : ∀ s ∈ K.facets, (interior (convexHull ℝ (s : Set X))).Nonempty)
    (hb : Boundary K solid = boundaryComplex.faces)
    (h : X → ℝ)
    (hreg : ∀ s ∈ K.facets,
      ∃ a : X →ᵃ[ℝ] ℝ, EqOn a h (convexHull ℝ (s : Set X)) ∧
        ∀ x ∈ interior (convexHull ℝ (s : Set X)), ∀ y ∈ K.space,
          openSegment ℝ x y ⊆ interior K.space →
          y ∉ convexHull ℝ (s : Set X) → a y < h y)
    (i : Fin 3) :
    h (corner (next i) 0) + h (corner (prev i) 1) <
      h (corner (next i) 1) + h (corner (prev i) 0) := by
  classical
  let F := vertices (flatVerts i)
  have hF : F ∈ K.faces := by
    have hmem := panel_faces (flatPanel i)
    rw [panel_flat, ← hb] at hmem
    exact hmem.1
  obtain ⟨s, hmax⟩ := (hfinite.subset (show {s ∈ K.faces | F ⊆ s} ⊆ K.faces from
    fun _ hs => hs.1)).exists_maximal ⟨F, hF, Finset.Subset.refl _⟩
  have hs : s ∈ K.facets := SimplicialComplex.mem_facets.mpr
    ⟨hmax.1.1, fun t ht hst => le_antisymm hst (hmax.2 ⟨ht, hmax.1.2.trans hst⟩ hst)⟩
  have hFsub : F ⊆ s := hmax.1.2
  obtain ⟨a, ha, ha_lt⟩ := hreg s hs
  obtain ⟨p, hp, hpCore⟩ := inner_simplex_core i s (hsize s hs) hFsub
    (hspace ▸ K.convexHull_subset_space hs.1)
  let v0 := corner (next i) 0
  let v1 := corner (prev i) 1
  let v2 := corner (next i) 1
  let v3 := corner (prev i) 0
  have hv0 : v0 ∈ F := mem_vertices_image (flatVerts i) 0
  have hv1 : v1 ∈ F := mem_vertices_image (flatVerts i) 2
  have hv3 : v3 ∈ F := mem_vertices_image (flatVerts i) 1
  have hv2 : v2 ∈ K.vertices := by
    have hx := corner_boundary (next i) true
    rw [← hb] at hx
    exact hx.1
  have ha0 := ha (subset_convexHull ℝ _ (hFsub hv0))
  have ha1 := ha (subset_convexHull ℝ _ (hFsub hv1))
  have ha3 := ha (subset_convexHull ℝ _ (hFsub hv3))
  have havoid : v2 ∉ convexHull ℝ (s : Set X) := by
    intro h2
    have h2s := (SimplicialComplex.vertex_mem_convexHull_iff hv2 hs.1).mp h2
    let d : Finset X := {v0, v1}
    let e : Finset X := {v2, v3}
    have hd : d ∈ K.faces := K.down_closed hs.1 (by
      intro y hy
      simp only [d, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact hFsub hv0
      · exact hFsub hv1) (by simp [d])
    have he : e ∈ K.faces := K.down_closed hs.1 (by
      intro y hy
      simp only [e, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact h2s
      · exact hFsub hv3) (by simp [e])
    have midpoint_hull (b c : X) :
        lineMap b c (1/2 : ℝ) ∈ convexHull ℝ (({b, c} : Finset X) : Set X) := by
      have hb : b ∈ convexHull ℝ (({b, c} : Finset X) : Set X) :=
        subset_convexHull ℝ _ (by simp)
      have hc : c ∈ convexHull ℝ (({b, c} : Finset X) : Set X) :=
        subset_convexHull ℝ _ (by simp)
      exact (convex_convexHull ℝ _).segment_subset hb hc
        (lineMap_mem_segment ℝ b c (by norm_num : (1/2 : ℝ) ∈ Icc 0 1))
    have hm0 : lineMap v0 v1 (1/2 : ℝ) ∈ convexHull ℝ (d : Set X) :=
      midpoint_hull v0 v1
    have hm2 : lineMap v0 v1 (1/2 : ℝ) ∈ convexHull ℝ (e : Set X) := by
      rw [show lineMap v0 v1 (1/2 : ℝ) = lineMap v2 v3 (1/2 : ℝ) from diagonals_midpoint i]
      exact midpoint_hull v2 v3
    have hi : Disjoint d e := by
      rw [Finset.disjoint_left]
      intro x hx hy
      simp only [d, e, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;>
        simp [v0, v1, v2, v3, corner_eq_iff, next_ne_prev i, (next_ne_prev i).symm] at hy
    have hm := K.inter_subset_convexHull hd he ⟨hm0, hm2⟩
    rw [← Finset.coe_inter, Finset.disjoint_iff_inter_eq_empty.mp hi, Finset.coe_empty,
      convexHull_empty] at hm
    exact hm
  have hv2Core : v2 ∈ core := core_corner _ _ (by norm_num) le_rfl
  have hvis : openSegment ℝ p v2 ⊆ interior K.space := by
    rw [hspace]
    exact (convex_core.openSegment_interior_self_subset_interior hpCore hv2Core).trans
      (interior_mono Set.subset_union_left)
  have ha2 := ha_lt p hp v2 (K.vertices_subset_space hv2) hvis havoid
  have haMid := congrArg a (diagonals_midpoint i)
  change a (lineMap v0 v1 (1/2 : ℝ)) = a (lineMap v2 v3 (1/2 : ℝ)) at haMid
  simp only [apply_lineMap, lineMap_apply_ring] at haMid
  change h v0 + h v1 < h v2 + h v3
  linarith

private theorem no_regular : ¬ ∃ K : SimplicialComplex ℝ X,
    K.faces.Finite ∧ K.space = solid ∧
      (∀ s ∈ K.facets, (interior (convexHull ℝ (s : Set X))).Nonempty) ∧
      Boundary K solid = boundaryComplex.faces ∧ IsRegular K := by
  rintro ⟨K, hf, hs, hd, hb, h, hr⟩
  have h0 := strict_side K hf hs hd hb h hr 0
  have h1 := strict_side K hf hs hd hb h hr 1
  have h2 := strict_side K hf hs hd hb h hr 2
  norm_num [next, prev, Matrix.cons_val_two] at h0 h1 h2
  linarith

end
end PrismCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_336499.main) := by
  intro h
  exact PrismCounterexample.no_regular (h 3 PrismCounterexample.solid
    PrismCounterexample.boundaryComplex PrismCounterexample.solid_finitePolyhedron
    PrismCounterexample.center_star PrismCounterexample.boundary_simplicial)
