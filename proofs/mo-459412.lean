import OMAStatements.S_mo_459412

/-!
# mo-459412: a 6-connected maximal IC-planar graph

`G0` is the pentakis dodecahedron (12 vertices of an icosahedron and 20 vertices for its faces;
a face vertex is joined to the 3 corners of its face and to the 3 face vertices across its edges)
plus 6 edges `p q`, a perfect matching of the icosahedron; the edge `p q` crosses only the edge
between the two face vertices at the icosahedron edge `p q`. `G0` is 6-regular with 96 edges.

* Part 1: loops with fuel for kernel-checked certificates (from lean-lib/CertCheck.lean).
* Part 2: segment orientation (from lean-lib/orientation.lean) and segments as simple arcs.
* Part 3: the data: integer points (a Tutte drawing, rounded), neighbour lists, the six
  crossing pairs, and a Menger certificate (six internally disjoint paths to one of six roots).
* Part 4: `G0` with its straight-line drawing is IC-planar: every pair of edges other than the six
  crossing pairs meets only in common ends (integer orientation signs checked by the kernel), and
  the crossing pairs are vertex-disjoint.
* Part 5: `G0` is 6-connected: deleting at most five vertices leaves some root, and every other
  vertex keeps one of its six disjoint paths to that root.
* Part 6: a maximal IC-planar supergraph of `G0` on the same vertices exists (finitely many
  graphs), and it is still 6-connected.
-/

namespace Sol459412

open Set OMA.S_mo_459412

abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-! ## Part 1. Loops with fuel -/

/-- `allBelow p n` is `p 0 && … && p (n - 1)`. -/
def allBelow (p : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => allBelow p n && p n

theorem allBelow_iff (p : ℕ → Bool) (n : ℕ) : allBelow p n = true ↔ ∀ k < n, p k = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    simp only [allBelow, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      by_cases hkn : k < n
      · exact h1 k hkn
      · have hk' : k = n := by omega
        rw [hk']
        exact h2
    · intro h
      exact ⟨fun k hk => h k (by omega), h n (by omega)⟩

/-- `anyBelow p n`: some `k < n` has `p k = true`. -/
def anyBelow (p : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n + 1 => anyBelow p n || p n

theorem anyBelow_iff (p : ℕ → Bool) (n : ℕ) : anyBelow p n = true ↔ ∃ k < n, p k = true := by
  induction n with
  | zero => simp [anyBelow]
  | succ n ih =>
    simp only [anyBelow, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨k, hk, h⟩ | h)
      · exact ⟨k, by omega, h⟩
      · exact ⟨n, by omega, h⟩
    · rintro ⟨k, hk, h⟩
      by_cases hkn : k < n
      · exact Or.inl ⟨k, hkn, h⟩
      · have hk' : k = n := by omega
        rw [hk'] at h
        exact Or.inr h

/-! ## Part 2. Segment orientation and simple arcs -/

/-- The point `(a, b)`. -/
def pt2 (a b : ℝ) : E2 := WithLp.toLp 2 ![a, b]

@[simp] lemma pt2_apply_zero (a b : ℝ) : pt2 a b 0 = a := by simp [pt2]
@[simp] lemma pt2_apply_one (a b : ℝ) : pt2 a b 1 = b := by simp [pt2]

/-- Twice the signed area of the triangle `x y z`. -/
def orient (x y z : E2) : ℝ := (y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0)

lemma orient_comb (a b c d : E2) (r s : ℝ) (hrs : r + s = 1) :
    orient a b (r • c + s • d) = r * orient a b c + s * orient a b d := by
  obtain rfl : s = 1 - r := by linarith
  simp only [orient, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma orient_on_seg (a b : E2) (r s : ℝ) (hrs : r + s = 1) :
    orient a b (r • a + s • b) = 0 := by
  rw [orient_comb a b a b r s hrs]
  simp only [orient]
  ring

/-- Segments strictly on the same side of the other segment's line are disjoint. -/
lemma seg_disjoint_of_orient {a b c d x : E2} (h : 0 < orient a b c * orient a b d)
    (hx1 : x ∈ segment ℝ a b) (hx2 : x ∈ segment ℝ c d) : False := by
  obtain ⟨p, q, -, -, hpq, rfl⟩ := hx1
  obtain ⟨r, s, hr, hs, hrs, hx⟩ := hx2
  have h0 := orient_on_seg a b p q hpq
  rw [← hx, orient_comb a b c d r s hrs] at h0
  set A := orient a b c
  set B := orient a b d
  have e1 : (r * A + s * B) * A = 0 := by rw [h0]; ring
  have e2 : (r * A + s * B) * B = 0 := by rw [h0]; ring
  nlinarith [mul_nonneg hr (sq_nonneg A), mul_nonneg hs (sq_nonneg B)]

/-- Two segments from `s` in non-parallel directions meet only at `s`. -/
lemma seg_meet_of_orient_ne {s o₁ o₂ x : E2} (h : orient s o₁ o₂ ≠ 0)
    (hx1 : x ∈ segment ℝ s o₁) (hx2 : x ∈ segment ℝ s o₂) : x = s := by
  obtain ⟨p, q, -, -, hpq, rfl⟩ := hx1
  obtain ⟨r, t, -, -, hrt, hx⟩ := hx2
  have e0 := congrArg (· 0) hx
  have e1 := congrArg (· 1) hx
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at e0 e1
  obtain rfl : p = 1 - q := by linarith
  obtain rfl : r = 1 - t := by linarith
  have hq : q * orient s o₁ o₂ = 0 := by
    simp only [orient]
    linear_combination (o₂ 0 - s 0) * e1 - (o₂ 1 - s 1) * e0
  have hq0 : q = 0 := by
    rcases mul_eq_zero.mp hq with h' | h'
    · exact h'
    · exact absurd h' h
  subst hq0
  simp

/-- A point off the line `a b` is not on the segment `a b`. -/
lemma not_mem_seg_of_orient_ne {a b w : E2} (h : orient a b w ≠ 0) : w ∉ segment ℝ a b := by
  rintro ⟨p, q, -, -, hpq, rfl⟩
  exact h (orient_on_seg a b p q hpq)

lemma orient_of_mem_seg {a b x : E2} (hx : x ∈ segment ℝ a b) : orient a b x = 0 := by
  obtain ⟨p, q, -, -, hpq, rfl⟩ := hx
  exact orient_on_seg a b p q hpq

/-- Two segments whose ends `c`, `d` are not equally far from the line `a b` share at most one
point. -/
lemma seg_inter_unique {a b c d x y : E2} (h : orient a b c ≠ orient a b d)
    (hx1 : x ∈ segment ℝ a b) (hx2 : x ∈ segment ℝ c d)
    (hy1 : y ∈ segment ℝ a b) (hy2 : y ∈ segment ℝ c d) : x = y := by
  have hx0 := orient_of_mem_seg hx1
  have hy0 := orient_of_mem_seg hy1
  obtain ⟨r, s, -, -, hrs, rfl⟩ := hx2
  obtain ⟨r', s', -, -, hrs', rfl⟩ := hy2
  rw [orient_comb a b c d r s hrs] at hx0
  rw [orient_comb a b c d r' s' hrs'] at hy0
  have h1 : (s - s') * (orient a b d - orient a b c) = 0 := by
    linear_combination hx0 - hy0 - orient a b c * (hrs - hrs')
  have h2 : orient a b d - orient a b c ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
  have hs : s = s' := by
    rcases mul_eq_zero.mp h1 with h3 | h3
    · linarith
    · exact absurd h3 h2
  have hr : r = r' := by linarith
  rw [hs, hr]

/-- A segment between distinct points is a simple arc. -/
lemma isArc_segment {p q : E2} (h : p ≠ q) : IsArc (segment ℝ p q) p q := by
  refine ⟨AffineMap.lineMap p q, AffineMap.lineMap_continuous.continuousOn, ?_, by simp, by simp,
    (segment_eq_image_lineMap ℝ p q).symm⟩
  intro s _ t _ hst
  exact AffineMap.lineMap_injective ℝ h hst

/-! ## Part 3. The data -/

/-- The 32 vertex points (integer coordinates). -/
def pts : List (ℤ × ℤ) :=
  [(391, 446), (454, 398), (467, 287), (475, 441), (681, 198), (381, 693), (0, 0), (432, 519),
    (516, 346), (561, 369), (591, 508), (467, 545), (428, 359), (421, 442), (338, 300), (327, 572),
    (393, 549), (478, 347), (448, 455), (477, 395), (564, 185), (546, 273), (458, 507), (511, 395),
    (502, 447), (1000, 0), (565, 325), (623, 321), (348, 968), (428, 596), (434, 656), (526, 473)]

/-- Neighbour lists of the graph `G0` (96 edges, 6-regular). -/
def nbrs : List (List ℕ) :=
  [[1, 12, 13, 14, 15, 16], [0, 12, 13, 17, 18, 19], [4, 12, 14, 17, 20, 21], [7, 18, 19, 22, 23, 24],
    [2, 20, 21, 25, 26, 27], [6, 15, 16, 28, 29, 30], [5, 14, 15, 20, 25, 28], [3, 13, 16, 18, 22, 29],
    [9, 17, 19, 21, 23, 26], [8, 23, 24, 26, 27, 31], [11, 25, 27, 28, 30, 31], [10, 22, 24, 29, 30, 31],
    [0, 1, 2, 13, 14, 17], [0, 1, 7, 12, 16, 18], [0, 2, 6, 12, 15, 20], [0, 5, 6, 14, 16, 28],
    [0, 5, 7, 13, 15, 29], [1, 2, 8, 12, 19, 21], [1, 3, 7, 13, 19, 22], [1, 3, 8, 17, 18, 23],
    [2, 4, 6, 14, 21, 25], [2, 4, 8, 17, 20, 26], [3, 7, 11, 18, 24, 29], [3, 8, 9, 19, 24, 26],
    [3, 9, 11, 22, 23, 31], [4, 6, 10, 20, 27, 28], [4, 8, 9, 21, 23, 27], [4, 9, 10, 25, 26, 31],
    [5, 6, 10, 15, 25, 30], [5, 7, 11, 16, 22, 30], [5, 10, 11, 28, 29, 31], [9, 10, 11, 24, 27, 30]]

/-- The six crossing pairs `(p, q, h, h′)`: the added edge `p q` crosses the edge `h h′`. -/
def cps : List (ℕ × ℕ × ℕ × ℕ) :=
  [(0, 1, 12, 13), (2, 4, 20, 21), (3, 7, 18, 22), (5, 6, 15, 28), (8, 9, 23, 26), (10, 11, 30, 31)]

/-- Six distinct roots for the connectivity certificate. -/
def roots : List ℕ := [24, 14, 27, 16, 12, 20]

/-- For each root `r` and each vertex `u` that is neither `r` nor a neighbour of `r`: the
interiors of six internally disjoint paths from `u` to `r`. -/
def mcert : List (ℕ × ℕ × List (List ℕ)) :=
  [(24, 0, [[1, 18, 3], [16, 29, 11], [15, 5, 30, 31], [14, 2, 21, 26, 9], [13, 7, 22], [12, 17, 8, 23]]), (24, 1, [[0, 16, 29, 11], [19, 23], [18, 3], [17, 8, 9], [13, 7, 22], [12, 2, 4, 27, 31]]),
    (24, 2, [[4, 27, 31], [21, 26, 9], [20, 25, 10, 11], [17, 8, 23], [14, 0, 13, 7, 22], [12, 1, 18, 3]]), (24, 4, [[2, 17, 19, 3], [27, 31], [26, 9], [25, 10, 11], [21, 8, 23], [20, 6, 5, 29, 22]]),
    (24, 5, [[6, 20, 4, 26, 23], [30, 31], [29, 11], [28, 10, 27, 9], [16, 7, 22], [15, 0, 13, 18, 3]]), (24, 6, [[5, 29, 22], [28, 30, 11], [25, 10, 31], [20, 4, 26, 9], [15, 16, 7, 3], [14, 0, 1, 19, 23]]),
    (24, 7, [[3], [29, 11], [22], [18, 19, 23], [16, 5, 30, 31], [13, 1, 17, 8, 9]]), (24, 8, [[9], [26, 27, 31], [23], [21, 4, 25, 10, 11], [19, 3], [17, 1, 18, 22]]),
    (24, 10, [[11], [31], [30, 29, 22], [28, 5, 16, 7, 3], [27, 9], [25, 4, 26, 23]]), (24, 12, [[17, 8, 23], [14, 6, 25, 10, 31], [13, 7, 22], [2, 21, 26, 9], [1, 18, 3], [0, 16, 29, 11]]),
    (24, 13, [[18, 3], [16, 29, 11], [12, 17, 8, 9], [7, 22], [1, 19, 23], [0, 15, 5, 30, 31]]), (24, 14, [[20, 4, 26, 9], [15, 5, 29, 11], [12, 1, 18, 3], [6, 25, 10, 31], [2, 17, 8, 23], [0, 13, 7, 22]]),
    (24, 15, [[28, 10, 31], [16, 7, 22], [14, 2, 17, 8, 23], [6, 25, 27, 9], [5, 29, 11], [0, 13, 18, 3]]), (24, 16, [[29, 11], [15, 6, 25, 27, 9], [13, 18, 3], [7, 22], [5, 30, 31], [0, 1, 19, 23]]),
    (24, 17, [[21, 26, 9], [19, 3], [12, 0, 16, 29, 11], [8, 23], [2, 4, 27, 31], [1, 18, 22]]), (24, 18, [[22], [19, 23], [13, 16, 5, 30, 31], [7, 29, 11], [3], [1, 17, 8, 9]]),
    (24, 19, [[23], [18, 22], [17, 2, 4, 27, 31], [8, 9], [3], [1, 13, 7, 29, 11]]), (24, 20, [[25, 10, 31], [21, 8, 23], [14, 0, 13, 7, 22], [6, 28, 30, 11], [4, 26, 9], [2, 17, 19, 3]]),
    (24, 21, [[26, 9], [20, 25, 10, 11], [17, 19, 3], [8, 23], [4, 27, 31], [2, 12, 1, 18, 22]]), (24, 25, [[28, 30, 11], [27, 9], [20, 2, 17, 19, 3], [10, 31], [6, 5, 29, 22], [4, 26, 23]]),
    (24, 26, [[27, 31], [23], [21, 17, 1, 18, 22], [9], [8, 19, 3], [4, 25, 10, 11]]), (24, 27, [[31], [26, 23], [25, 6, 5, 29, 22], [10, 11], [9], [4, 21, 8, 19, 3]]),
    (24, 28, [[30, 11], [25, 27, 9], [15, 16, 7, 3], [10, 31], [6, 20, 4, 26, 23], [5, 29, 22]]), (24, 29, [[30, 31], [22], [16, 0, 1, 19, 23], [11], [7, 3], [5, 28, 10, 27, 9]]),
    (24, 30, [[31], [29, 22], [28, 25, 4, 26, 23], [11], [10, 27, 9], [5, 16, 7, 3]]), (14, 1, [[0], [19, 8, 21, 20], [18, 7, 29, 5, 6], [17, 2], [13, 16, 15], [12]]),
    (14, 3, [[7, 13, 0], [24, 9, 27, 25, 6], [23, 8, 21, 20], [22, 29, 5, 15], [19, 17, 2], [18, 1, 12]]), (14, 4, [[2], [27, 10, 28, 15], [26, 8, 19, 1, 0], [25, 6], [21, 17, 12], [20]]),
    (14, 5, [[6], [30, 10, 27, 4, 2], [29, 7, 13, 12], [28, 25, 20], [16, 0], [15]]), (14, 7, [[3, 19, 17, 2], [29, 5, 6], [22, 11, 10, 25, 20], [18, 1, 12], [16, 15], [13, 0]]),
    (14, 8, [[9, 27, 10, 28, 15], [26, 4, 25, 6], [23, 3, 18, 13, 0], [21, 20], [19, 1, 12], [17, 2]]), (14, 9, [[8, 17, 2], [31, 10, 28, 15], [27, 25, 6], [26, 4, 20], [24, 3, 18, 13, 0], [23, 19, 1, 12]]),
    (14, 10, [[11, 22, 7, 13, 12], [31, 9, 26, 21, 2], [30, 5, 16, 0], [28, 15], [27, 4, 20], [25, 6]]), (14, 11, [[10, 25, 20], [31, 27, 4, 2], [30, 28, 6], [29, 5, 15], [24, 3, 18, 1, 12], [22, 7, 13, 0]]),
    (14, 13, [[18, 19, 8, 21, 20], [16, 15], [12], [7, 29, 5, 6], [1, 17, 2], [0]]), (14, 16, [[29, 11, 10, 25, 20], [15], [13, 12], [7, 18, 1, 17, 2], [5, 6], [0]]),
    (14, 17, [[21, 20], [19, 3, 7, 16, 15], [12], [8, 26, 4, 25, 6], [2], [1, 0]]), (14, 18, [[22, 29, 5, 6], [19, 17, 2], [13, 0], [7, 16, 15], [3, 23, 8, 21, 20], [1, 12]]),
    (14, 19, [[23, 9, 27, 25, 6], [18, 13, 0], [17, 2], [8, 21, 20], [3, 7, 16, 15], [1, 12]]), (14, 21, [[26, 27, 10, 28, 15], [20], [17, 12], [8, 19, 1, 0], [4, 25, 6], [2]]),
    (14, 22, [[29, 5, 15], [24, 9, 26, 4, 20], [18, 1, 12], [11, 30, 28, 6], [7, 13, 0], [3, 19, 17, 2]]), (14, 23, [[26, 4, 20], [24, 11, 29, 5, 15], [19, 1, 12], [9, 27, 25, 6], [8, 17, 2], [3, 18, 13, 0]]),
    (14, 24, [[31, 10, 25, 6], [23, 8, 17, 2], [22, 7, 13, 0], [11, 29, 5, 15], [9, 26, 4, 20], [3, 18, 1, 12]]), (14, 25, [[28, 15], [27, 9, 8, 17, 12], [20], [10, 30, 5, 16, 0], [6], [4, 2]]),
    (14, 26, [[27, 25, 6], [23, 19, 1, 0], [21, 2], [9, 31, 10, 28, 15], [8, 17, 12], [4, 20]]), (14, 27, [[31, 11, 29, 16, 0], [26, 21, 2], [25, 6], [10, 28, 15], [9, 8, 17, 12], [4, 20]]),
    (14, 28, [[30, 29, 7, 13, 12], [25, 20], [15], [10, 27, 4, 2], [6], [5, 16, 0]]), (14, 29, [[30, 28, 6], [22, 3, 19, 17, 2], [16, 0], [11, 10, 25, 20], [7, 13, 12], [5, 15]]),
    (14, 30, [[31, 27, 4, 2], [29, 16, 0], [28, 6], [11, 22, 7, 13, 12], [10, 25, 20], [5, 15]]), (14, 31, [[30, 5, 15], [27, 4, 20], [24, 3, 18, 1, 12], [11, 29, 16, 0], [10, 25, 6], [9, 26, 21, 2]]),
    (27, 0, [[1, 17, 8, 26], [16, 5, 30, 31], [15, 28, 10], [14, 6, 25], [13, 7, 22, 24, 9], [12, 2, 4]]), (27, 1, [[0, 14, 6, 25], [19, 23, 9], [18, 3, 24, 31], [17, 8, 26], [13, 7, 22, 11, 10], [12, 2, 4]]),
    (27, 2, [[4], [21, 26], [20, 25], [17, 8, 9], [14, 6, 28, 10], [12, 0, 15, 5, 30, 31]]), (27, 3, [[7, 16, 5, 28, 25], [24, 31], [23, 9], [22, 11, 10], [19, 8, 26], [18, 1, 12, 2, 4]]),
    (27, 5, [[6, 25], [30, 31], [29, 11, 24, 9], [28, 10], [16, 7, 3, 23, 26], [15, 14, 2, 4]]), (27, 6, [[5, 30, 31], [28, 10], [25], [20, 4], [15, 0, 12, 17, 8, 9], [14, 2, 21, 26]]),
    (27, 7, [[3, 23, 9], [29, 30, 10], [22, 11, 31], [18, 19, 8, 26], [16, 5, 28, 25], [13, 12, 2, 4]]), (27, 8, [[9], [26], [23, 24, 31], [21, 4], [19, 3, 22, 11, 10], [17, 2, 20, 25]]),
    (27, 11, [[10], [31], [30, 28, 25], [29, 5, 6, 20, 4], [24, 9], [22, 3, 23, 26]]), (27, 12, [[17, 8, 26], [14, 6, 25], [13, 7, 22, 11, 31], [2, 4], [1, 19, 23, 9], [0, 15, 28, 10]]),
    (27, 13, [[18, 3, 23, 9], [16, 5, 28, 10], [12, 2, 4], [7, 22, 11, 31], [1, 17, 8, 26], [0, 14, 6, 25]]), (27, 14, [[20, 21, 26], [15, 28, 10], [12, 17, 8, 9], [6, 25], [2, 4], [0, 16, 5, 30, 31]]),
    (27, 15, [[28, 10], [16, 7, 22, 24, 9], [14, 2, 4], [6, 25], [5, 30, 31], [0, 12, 17, 8, 26]]), (27, 16, [[29, 11, 31], [15, 6, 25], [13, 1, 17, 8, 26], [7, 22, 24, 9], [5, 28, 10], [0, 12, 2, 4]]),
    (27, 17, [[21, 20, 25], [19, 23, 9], [12, 0, 15, 28, 10], [8, 26], [2, 4], [1, 18, 3, 24, 31]]), (27, 18, [[22, 11, 31], [19, 8, 26], [13, 0, 14, 6, 25], [7, 29, 30, 10], [3, 23, 9], [1, 12, 2, 4]]),
    (27, 19, [[23, 9], [18, 22, 11, 10], [17, 2, 4], [8, 26], [3, 24, 31], [1, 12, 14, 6, 25]]), (27, 20, [[25], [21, 26], [14, 15, 5, 30, 31], [6, 28, 10], [4], [2, 17, 8, 9]]),
    (27, 21, [[26], [20, 25], [17, 19, 3, 24, 31], [8, 9], [4], [2, 14, 6, 28, 10]]), (27, 22, [[29, 30, 10], [24, 9], [18, 1, 17, 21, 20, 25], [11, 31], [7, 13, 12, 2, 4], [3, 23, 26]]),
    (27, 23, [[26], [24, 31], [19, 17, 2, 20, 25], [9], [8, 21, 4], [3, 22, 11, 10]]), (27, 24, [[31], [23, 26], [22, 29, 5, 28, 25], [11, 10], [9], [3, 19, 8, 21, 4]]),
    (27, 28, [[30, 31], [25], [15, 14, 2, 21, 26], [10], [6, 20, 4], [5, 29, 11, 24, 9]]), (27, 29, [[30, 10], [22, 24, 9], [16, 0, 12, 2, 4], [11, 31], [7, 3, 23, 26], [5, 28, 25]]),
    (27, 30, [[31], [29, 7, 3, 23, 26], [28, 25], [11, 24, 9], [10], [5, 6, 20, 4]]), (16, 1, [[0], [19, 3, 22, 29], [18, 7], [17, 2, 20, 6, 5], [13], [12, 14, 15]]),
    (16, 2, [[4, 25, 10, 30, 29], [21, 8, 19, 3, 7], [20, 6, 5], [17, 1, 13], [14, 15], [12, 0]]), (16, 3, [[7], [24, 11, 30, 5], [23, 8, 17, 2, 14, 15], [22, 29], [19, 1, 0], [18, 13]]),
    (16, 4, [[2, 12, 0], [27, 10, 30, 29], [26, 23, 3, 7], [25, 28, 5], [21, 17, 1, 13], [20, 6, 15]]), (16, 6, [[5], [28, 30, 29], [25, 10, 11, 22, 7], [20, 2, 12, 13], [15], [14, 0]]),
    (16, 8, [[9, 31, 30, 5], [26, 4, 20, 6, 15], [23, 24, 11, 29], [21, 2, 12, 0], [19, 3, 7], [17, 1, 13]]), (16, 9, [[8, 17, 1, 13], [31, 30, 5], [27, 10, 28, 15], [26, 4, 20, 14, 0], [24, 11, 29], [23, 3, 7]]),
    (16, 10, [[11, 22, 7], [31, 24, 3, 18, 13], [30, 29], [28, 5], [27, 4, 20, 14, 0], [25, 6, 15]]), (16, 11, [[10, 28, 15], [31, 9, 23, 19, 1, 0], [30, 5], [29], [24, 3, 18, 13], [22, 7]]),
    (16, 12, [[17, 19, 3, 22, 29], [14, 15], [13], [2, 20, 6, 5], [1, 18, 7], [0]]), (16, 14, [[20, 25, 10, 30, 29], [15], [12, 13], [6, 5], [2, 17, 1, 18, 7], [0]]),
    (16, 17, [[21, 20, 6, 5], [19, 3, 7], [12, 0], [8, 23, 24, 11, 29], [2, 14, 15], [1, 13]]), (16, 18, [[22, 29], [19, 17, 2, 14, 15], [13], [7], [3, 24, 11, 30, 5], [1, 0]]),
    (16, 19, [[23, 9, 31, 30, 5], [18, 22, 29], [17, 12, 0], [8, 21, 2, 14, 15], [3, 7], [1, 13]]), (16, 20, [[25, 28, 5], [21, 8, 19, 18, 22, 29], [14, 0], [6, 15], [4, 26, 23, 3, 7], [2, 12, 13]]),
    (16, 21, [[26, 9, 24, 11, 29], [20, 6, 15], [17, 1, 13], [8, 19, 3, 7], [4, 25, 28, 5], [2, 12, 0]]), (16, 22, [[29], [24, 31, 10, 28, 15], [18, 13], [11, 30, 5], [7], [3, 19, 1, 0]]),
    (16, 23, [[26, 4, 20, 6, 15], [24, 11, 29], [19, 1, 13], [9, 31, 30, 5], [8, 17, 12, 0], [3, 7]]), (16, 24, [[31, 30, 5], [23, 19, 1, 0], [22, 18, 13], [11, 29], [9, 27, 10, 28, 15], [3, 7]]),
    (16, 25, [[28, 5], [27, 9, 23, 3, 7], [20, 14, 0], [10, 30, 29], [6, 15], [4, 2, 12, 13]]), (16, 26, [[27, 10, 28, 5], [23, 3, 7], [21, 2, 12, 0], [9, 24, 11, 29], [8, 17, 1, 13], [4, 20, 6, 15]]),
    (16, 27, [[31, 11, 29], [26, 8, 17, 1, 13], [25, 6, 15], [10, 28, 5], [9, 23, 3, 7], [4, 20, 14, 0]]), (16, 28, [[30, 29], [25, 4, 2, 12, 13], [15], [10, 11, 22, 7], [6, 14, 0], [5]]),
    (16, 30, [[31, 24, 3, 18, 13], [29], [28, 15], [11, 22, 7], [10, 25, 6, 14, 0], [5]]), (16, 31, [[30, 5], [27, 4, 20, 14, 0], [24, 3, 7], [11, 29], [10, 28, 15], [9, 23, 19, 1, 13]]),
    (12, 3, [[7, 13], [24, 9, 26, 4, 20, 14], [23, 8, 21, 2], [22, 29, 16, 0], [19, 17], [18, 1]]), (12, 4, [[2], [27, 9, 23, 3, 18, 13], [26, 8, 19, 1], [25, 6, 15, 0], [21, 17], [20, 14]]),
    (12, 5, [[6, 14], [30, 31, 9, 8, 17], [29, 7, 18, 1], [28, 25, 4, 2], [16, 13], [15, 0]]), (12, 6, [[5, 16, 13], [28, 10, 11, 22, 18, 1], [25, 4, 21, 17], [20, 2], [15, 0], [14]]),
    (12, 7, [[3, 19, 17], [29, 5, 15, 14], [22, 11, 31, 27, 4, 2], [18, 1], [16, 0], [13]]), (12, 8, [[9, 24, 11, 29, 16, 0], [26, 4, 20, 14], [23, 3, 18, 13], [21, 2], [19, 1], [17]]),
    (12, 9, [[8, 17], [31, 10, 28, 15, 0], [27, 25, 6, 14], [26, 4, 2], [24, 3, 18, 13], [23, 19, 1]]), (12, 10, [[11, 22, 7, 13], [31, 24, 3, 18, 1], [30, 5, 15, 0], [28, 6, 14], [27, 9, 8, 17], [25, 4, 2]]),
    (12, 11, [[10, 25, 4, 2], [31, 9, 8, 17], [30, 5, 15, 14], [29, 16, 0], [24, 3, 18, 1], [22, 7, 13]]), (12, 15, [[28, 25, 4, 21, 17], [16, 13], [14], [6, 20, 2], [5, 29, 7, 18, 1], [0]]),
    (12, 16, [[29, 22, 3, 19, 17], [15, 14], [13], [7, 18, 1], [5, 6, 20, 2], [0]]), (12, 18, [[22, 29, 5, 15, 14], [19, 17], [13], [7, 16, 0], [3, 23, 8, 21, 2], [1]]),
    (12, 19, [[23, 26, 4, 20, 14], [18, 13], [17], [8, 21, 2], [3, 7, 16, 0], [1]]), (12, 20, [[25, 28, 5, 16, 13], [21, 17], [14], [6, 15, 0], [4, 26, 8, 19, 1], [2]]),
    (12, 21, [[26, 23, 3, 18, 13], [20, 14], [17], [8, 19, 1], [4, 25, 6, 15, 0], [2]]), (12, 22, [[29, 16, 0], [24, 9, 26, 4, 2], [18, 1], [11, 30, 5, 15, 14], [7, 13], [3, 19, 17]]),
    (12, 23, [[26, 4, 2], [24, 11, 29, 16, 0], [19, 1], [9, 27, 25, 6, 14], [8, 17], [3, 18, 13]]), (12, 24, [[31, 10, 25, 6, 14], [23, 26, 4, 2], [22, 7, 13], [11, 29, 16, 0], [9, 8, 17], [3, 18, 1]]),
    (12, 25, [[28, 15, 0], [27, 9, 23, 19, 1], [20, 21, 17], [10, 30, 5, 16, 13], [6, 14], [4, 2]]), (12, 26, [[27, 10, 28, 15, 0], [23, 19, 1], [21, 20, 14], [9, 24, 3, 18, 13], [8, 17], [4, 2]]),
    (12, 27, [[31, 11, 22, 7, 13], [26, 23, 19, 1], [25, 6, 14], [10, 28, 15, 0], [9, 8, 17], [4, 2]]), (12, 28, [[30, 11, 22, 18, 1], [25, 4, 2], [15, 0], [10, 27, 9, 8, 17], [6, 14], [5, 16, 13]]),
    (12, 29, [[30, 10, 25, 4, 2], [22, 18, 1], [16, 0], [11, 24, 3, 19, 17], [7, 13], [5, 15, 14]]), (12, 30, [[31, 9, 8, 17], [29, 7, 13], [28, 6, 14], [11, 22, 18, 1], [10, 25, 4, 2], [5, 15, 0]]),
    (12, 31, [[30, 5, 15, 0], [27, 4, 2], [24, 3, 18, 1], [11, 22, 7, 13], [10, 25, 6, 14], [9, 8, 17]]), (20, 0, [[1, 17, 21], [16, 5, 28, 25], [15, 6], [14], [13, 7, 3, 23, 26, 4], [12, 2]]),
    (20, 1, [[0, 14], [19, 8, 26, 4], [18, 22, 11, 10, 25], [17, 21], [13, 16, 5, 6], [12, 2]]), (20, 3, [[7, 13, 0, 14], [24, 11, 10, 25], [23, 26, 4], [22, 29, 5, 6], [19, 8, 21], [18, 1, 12, 2]]),
    (20, 5, [[6], [30, 10, 27, 4], [29, 7, 13, 1, 17, 21], [28, 25], [16, 0, 12, 2], [15, 14]]), (20, 7, [[3, 19, 8, 21], [29, 30, 31, 27, 4], [22, 11, 10, 25], [18, 1, 12, 2], [16, 5, 6], [13, 0, 14]]),
    (20, 8, [[9, 27, 25], [26, 4], [23, 3, 22, 29, 5, 6], [21], [19, 1, 12, 14], [17, 2]]), (20, 9, [[8, 21], [31, 10, 28, 6], [27, 25], [26, 4], [24, 3, 18, 1, 12, 14], [23, 19, 17, 2]]),
    (20, 10, [[11, 22, 3, 19, 17, 2], [31, 9, 26, 21], [30, 5, 15, 14], [28, 6], [27, 4], [25]]), (20, 11, [[10, 25], [31, 27, 4], [30, 28, 15, 14], [29, 5, 6], [24, 9, 26, 21], [22, 3, 19, 17, 2]]),
    (20, 12, [[17, 21], [14], [13, 16, 5, 28, 25], [2], [1, 19, 8, 26, 4], [0, 15, 6]]), (20, 13, [[18, 3, 23, 26, 4], [16, 5, 6], [12, 2], [7, 22, 11, 10, 25], [1, 17, 21], [0, 14]]),
    (20, 15, [[28, 25], [16, 13, 1, 17, 21], [14], [6], [5, 30, 10, 27, 4], [0, 12, 2]]), (20, 16, [[29, 11, 31, 27, 4], [15, 28, 25], [13, 12, 2], [7, 18, 1, 17, 21], [5, 6], [0, 14]]),
    (20, 17, [[21], [19, 23, 9, 27, 25], [12, 14], [8, 26, 4], [2], [1, 0, 15, 6]]), (20, 18, [[22, 11, 10, 25], [19, 8, 21], [13, 0, 14], [7, 16, 5, 6], [3, 23, 26, 4], [1, 12, 2]]),
    (20, 19, [[23, 26, 4], [18, 7, 16, 5, 6], [17, 2], [8, 21], [3, 22, 11, 10, 25], [1, 12, 14]]), (20, 22, [[29, 5, 6], [24, 9, 26, 4], [18, 1, 12, 2], [11, 10, 25], [7, 13, 0, 14], [3, 19, 8, 21]]),
    (20, 23, [[26, 4], [24, 11, 29, 5, 6], [19, 17, 2], [9, 27, 25], [8, 21], [3, 18, 1, 12, 14]]), (20, 24, [[31, 30, 28, 15, 14], [23, 8, 21], [22, 29, 5, 6], [11, 10, 25], [9, 26, 4], [3, 19, 17, 2]]),
    (20, 26, [[27, 25], [23, 19, 1, 12, 14], [21], [9, 31, 10, 28, 6], [8, 17, 2], [4]]), (20, 27, [[31, 30, 5, 15, 14], [26, 21], [25], [10, 28, 6], [9, 8, 17, 2], [4]]),
    (20, 28, [[30, 31, 9, 26, 21], [25], [15, 14], [10, 27, 4], [6], [5, 16, 0, 12, 2]]), (20, 29, [[30, 31, 27, 4], [22, 3, 19, 8, 21], [16, 0, 14], [11, 10, 25], [7, 13, 12, 2], [5, 6]]),
    (20, 30, [[31, 27, 4], [29, 7, 13, 12, 2], [28, 15, 14], [11, 24, 9, 26, 21], [10, 25], [5, 6]]), (20, 31, [[30, 5, 6], [27, 4], [24, 3, 19, 17, 2], [11, 29, 16, 0, 14], [10, 25], [9, 26, 21]])]

/-! ## Part 4. The graph `G0` and its IC-planar drawing -/

/-- The coordinates of point `i`. -/
def zx (i : ℕ) : ℤ := (pts.getD i (0, 0)).1
def zy (i : ℕ) : ℤ := (pts.getD i (0, 0)).2

/-- Integer orientation of the points `i j k`. -/
def zor (i j k : ℕ) : ℤ := (zx j - zx i) * (zy k - zy i) - (zy j - zy i) * (zx k - zx i)

/-- Adjacency read from the neighbour lists. -/
def adjB (a b : ℕ) : Bool := (nbrs.getD a []).contains b

def symmB : Bool := allBelow (fun a => allBelow (fun b => adjB a b == adjB b a) 32) 32
def irreflB : Bool := allBelow (fun a => !adjB a a) 32

theorem symmB_ok : symmB = true := by decide +kernel
theorem irreflB_ok : irreflB = true := by decide +kernel

theorem adjB_symm {a b : ℕ} (ha : a < 32) (hb : b < 32) (h : adjB a b = true) :
    adjB b a = true := by
  have h1 := (allBelow_iff _ _).1 ((allBelow_iff _ _).1 symmB_ok a ha) b hb
  rw [beq_iff_eq] at h1
  rw [← h1]
  exact h

theorem adjB_irrefl {a : ℕ} (ha : a < 32) : adjB a a = false := by
  have h1 := (allBelow_iff _ _).1 irreflB_ok a ha
  simpa using h1

/-- The graph: the pentakis dodecahedron plus six matching edges. -/
def G0 : SimpleGraph (Fin 32) where
  Adj i j := adjB i.val j.val = true
  symm := ⟨fun i j h => adjB_symm i.isLt j.isLt h⟩
  loopless := ⟨fun i h => by rw [adjB_irrefl i.isLt] at h; exact Bool.false_ne_true h⟩

theorem mem_nbrs_of_adj {a b : Fin 32} (h : G0.Adj a b) : b.val ∈ nbrs.getD a.val [] :=
  List.contains_iff_mem.1 h

/-- The point of vertex `i`. -/
def pos (i : Fin 32) : E2 := pt2 (zx i.val) (zy i.val)

lemma orient_pos (i j k : Fin 32) :
    orient (pos i) (pos j) (pos k) = (zor i.val j.val k.val : ℝ) := by
  simp [orient, pos, zor]

/-- Every edge is drawn as the straight segment between its ends. -/
def arc : Sym2 (Fin 32) → Set E2 :=
  Sym2.lift ⟨fun u v => segment ℝ (pos u) (pos v), fun u v => segment_symm ℝ (pos u) (pos v)⟩

@[simp] lemma arc_mk (u v : Fin 32) : arc s(u, v) = segment ℝ (pos u) (pos v) := rfl

def injB : Bool :=
  allBelow (fun i => allBelow (fun j => i == j || zx i != zx j || zy i != zy j) 32) 32

theorem injB_ok : injB = true := by decide +kernel

lemma pos_inj : Function.Injective pos := by
  intro i j h
  have h0 := congrArg (· 0) h
  have h1 := congrArg (· 1) h
  simp only [pos, pt2_apply_zero, pt2_apply_one, Int.cast_inj] at h0 h1
  have h2 := (allBelow_iff _ _).1 ((allBelow_iff _ _).1 injB_ok i.val i.isLt) j.val j.isLt
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h2
  rcases h2 with (h3 | h3) | h3
  · exact Fin.ext h3
  · exact absurd h0 h3
  · exact absurd h1 h3

def avoidB : Bool := allBelow (fun a => (nbrs.getD a []).all (fun b =>
  allBelow (fun w => w == a || w == b || zor a b w != 0) 32)) 32

theorem avoidB_ok : avoidB = true := by decide +kernel

lemma avoid_ok {u v w : Fin 32} (h : G0.Adj u v) (hw : pos w ∈ segment ℝ (pos u) (pos v)) :
    w = u ∨ w = v := by
  have h1 := (allBelow_iff _ _).1 avoidB_ok u.val u.isLt
  rw [List.all_eq_true] at h1
  have h2 := (allBelow_iff _ _).1 (h1 v.val (mem_nbrs_of_adj h)) w.val w.isLt
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h2
  rcases h2 with (h3 | h3) | h3
  · exact Or.inl (Fin.ext h3)
  · exact Or.inr (Fin.ext h3)
  · exfalso
    apply not_mem_seg_of_orient_ne _ hw
    rw [orient_pos]
    exact_mod_cast h3

/-- Ends of the crossing pairs: the added edge `cpP k – cpQ k` crosses `cpH k – cpK k`. -/
def cpP (k : ℕ) : ℕ := (cps.getD k (0, 0, 0, 0)).1
def cpQ (k : ℕ) : ℕ := (cps.getD k (0, 0, 0, 0)).2.1
def cpH (k : ℕ) : ℕ := (cps.getD k (0, 0, 0, 0)).2.2.1
def cpK (k : ℕ) : ℕ := (cps.getD k (0, 0, 0, 0)).2.2.2

/-- `{a, b} = {c, d}`. -/
def edgeEqB (a b c d : ℕ) : Bool := (a == c && b == d) || (a == d && b == c)

/-- `{a, b}` and `{c, d}` form one of the six crossing pairs (in either order). -/
def crossB (a b c d : ℕ) : Bool :=
  anyBelow (fun k => (edgeEqB a b (cpP k) (cpQ k) && edgeEqB c d (cpH k) (cpK k)) ||
    (edgeEqB a b (cpH k) (cpK k) && edgeEqB c d (cpP k) (cpQ k))) 6

/-- The certificate for the edges `a b` and `c d`: equal edges; a crossing pair with
`c`, `d` at different signed distances from the line `a b`; a shared end with the other two ends
off one line through it; or one segment strictly on one side of the other's line. -/
def quadOK (a b c d : ℕ) : Bool :=
  edgeEqB a b c d ||
    (if crossB a b c d then zor a b c != zor a b d
    else if a == c then zor a b d != 0
    else if a == d then zor a b c != 0
    else if b == c then zor b a d != 0
    else if b == d then zor b a c != 0
    else decide (0 < zor a b c * zor a b d) || decide (0 < zor c d a * zor c d b))

/-- All ordered pairs of directed edges. -/
def drawB : Bool := allBelow (fun a => (nbrs.getD a []).all (fun b =>
  allBelow (fun c => (nbrs.getD c []).all (fun d => quadOK a b c d)) 32)) 32

theorem drawB_ok : drawB = true := by decide +kernel

lemma quadOK_of_adj {a b c d : Fin 32} (hab : G0.Adj a b) (hcd : G0.Adj c d) :
    quadOK a.val b.val c.val d.val = true := by
  have h1 := (allBelow_iff _ _).1 drawB_ok a.val a.isLt
  rw [List.all_eq_true] at h1
  have h2 := (allBelow_iff _ _).1 (h1 b.val (mem_nbrs_of_adj hab)) c.val c.isLt
  rw [List.all_eq_true] at h2
  exact h2 d.val (mem_nbrs_of_adj hcd)

lemma quadOK_sound {a b c d : Fin 32} (h : quadOK a.val b.val c.val d.val = true)
    (hne : s(a, b) ≠ s(c, d)) :
    (crossB a.val b.val c.val d.val = true → ∀ x y : E2, x ∈ segment ℝ (pos a) (pos b) →
      x ∈ segment ℝ (pos c) (pos d) → y ∈ segment ℝ (pos a) (pos b) →
      y ∈ segment ℝ (pos c) (pos d) → x = y) ∧
    (crossB a.val b.val c.val d.val = false → ∀ x : E2, x ∈ segment ℝ (pos a) (pos b) →
      x ∈ segment ℝ (pos c) (pos d) → x ∈ range pos) := by
  have he : edgeEqB a.val b.val c.val d.val = false := by
    by_contra h'
    simp only [Bool.not_eq_false] at h'
    apply hne
    simp only [edgeEqB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h'
    rcases h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [Fin.ext h1, Fin.ext h2]
    · rw [Fin.ext h1, Fin.ext h2, Sym2.eq_swap]
  simp only [quadOK, he, Bool.false_or] at h
  constructor
  · intro hc x y hx1 hx2 hy1 hy2
    rw [if_pos hc] at h
    apply seg_inter_unique _ hx1 hx2 hy1 hy2
    rw [orient_pos, orient_pos]
    exact_mod_cast (bne_iff_ne.1 h)
  · intro hc x hx1 hx2
    rw [if_neg (by simp [hc])] at h
    split_ifs at h with h1 h2 h3 h4
    · have hac : a = c := Fin.ext (beq_iff_eq.1 h1)
      subst hac
      refine ⟨a, (seg_meet_of_orient_ne ?_ hx1 hx2).symm⟩
      rw [orient_pos]
      exact_mod_cast (bne_iff_ne.1 h)
    · have had : a = d := Fin.ext (beq_iff_eq.1 h2)
      subst had
      rw [segment_symm] at hx2
      refine ⟨a, (seg_meet_of_orient_ne ?_ hx1 hx2).symm⟩
      rw [orient_pos]
      exact_mod_cast (bne_iff_ne.1 h)
    · have hbc : b = c := Fin.ext (beq_iff_eq.1 h3)
      subst hbc
      rw [segment_symm] at hx1
      refine ⟨b, (seg_meet_of_orient_ne ?_ hx1 hx2).symm⟩
      rw [orient_pos]
      exact_mod_cast (bne_iff_ne.1 h)
    · have hbd : b = d := Fin.ext (beq_iff_eq.1 h4)
      subst hbd
      rw [segment_symm] at hx1 hx2
      refine ⟨b, (seg_meet_of_orient_ne ?_ hx1 hx2).symm⟩
      rw [orient_pos]
      exact_mod_cast (bne_iff_ne.1 h)
    · exfalso
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with h5 | h5
      · exact seg_disjoint_of_orient (by rw [orient_pos, orient_pos]; exact_mod_cast h5) hx1 hx2
      · exact seg_disjoint_of_orient (by rw [orient_pos, orient_pos]; exact_mod_cast h5) hx2 hx1

/-- A vertex from a natural number. -/
def finOf (n : ℕ) [NeZero n] (a : ℕ) : Fin n :=
  ⟨a % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩

theorem finOf_val {n : ℕ} [NeZero n] (i : Fin n) : finOf n i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

/-- The six crossing pairs as edges. -/
def cpE (k : Fin 6) : Sym2 (Fin 32) := s(finOf 32 (cpP k.val), finOf 32 (cpQ k.val))
def cpF (k : Fin 6) : Sym2 (Fin 32) := s(finOf 32 (cpH k.val), finOf 32 (cpK k.val))

/-- `e` and `f` form one of the six crossing pairs. -/
def IsCP (e f : Sym2 (Fin 32)) : Prop :=
  ∃ k : Fin 6, (e = cpE k ∧ f = cpF k) ∨ (e = cpF k ∧ f = cpE k)

lemma sym2_of_edgeEqB {a b : Fin 32} {m n : ℕ} (h : edgeEqB a.val b.val m n = true) :
    s(a, b) = s(finOf 32 m, finOf 32 n) := by
  simp only [edgeEqB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, ← h2, finOf_val, finOf_val]
  · rw [← h1, ← h2, finOf_val, finOf_val, Sym2.eq_swap]

lemma crossB_spec {a b c d : Fin 32} (h : crossB a.val b.val c.val d.val = true) :
    IsCP s(a, b) s(c, d) := by
  obtain ⟨k, hk, h1⟩ := (anyBelow_iff _ _).1 h
  refine ⟨⟨k, hk⟩, ?_⟩
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h1
  rcases h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩
  · exact Or.inl ⟨sym2_of_edgeEqB h2, sym2_of_edgeEqB h3⟩
  · exact Or.inr ⟨sym2_of_edgeEqB h2, sym2_of_edgeEqB h3⟩

lemma cpE_inj : ∀ k k' : Fin 6, cpE k = cpE k' → k = k' := by decide
lemma cpF_inj : ∀ k k' : Fin 6, cpF k = cpF k' → k = k' := by decide
lemma cpE_ne_cpF : ∀ k k' : Fin 6, cpE k ≠ cpF k' := by decide
lemma cp_disj : ∀ k k' : Fin 6, k ≠ k' → ∀ v : Fin 32,
    (v ∈ cpE k ∨ v ∈ cpF k) → ¬ (v ∈ cpE k' ∨ v ∈ cpF k') := by decide

lemma cp_partner {e f g : Sym2 (Fin 32)} (h1 : IsCP e f) (h2 : IsCP e g) : f = g := by
  obtain ⟨k, (⟨he, hf⟩ | ⟨he, hf⟩)⟩ := h1 <;> obtain ⟨k', (⟨he', hg⟩ | ⟨he', hg⟩)⟩ := h2
  · rw [hf, hg, cpE_inj k k' (he.symm.trans he')]
  · exact absurd (he.symm.trans he') (cpE_ne_cpF k k')
  · exact absurd (he'.symm.trans he) (cpE_ne_cpF k' k)
  · rw [hf, hg, cpF_inj k k' (he.symm.trans he')]

lemma cp_two {e f e' f' : Sym2 (Fin 32)} (h1 : IsCP e f) (h2 : IsCP e' f') :
    (e = e' ∧ f = f') ∨ (e = f' ∧ f = e') ∨
      ∀ v : Fin 32, (v ∈ e ∨ v ∈ f) → ¬ (v ∈ e' ∨ v ∈ f') := by
  obtain ⟨k, hk⟩ := h1
  obtain ⟨k', hk'⟩ := h2
  by_cases hkk : k = k'
  · subst hkk
    rcases hk with ⟨he, hf⟩ | ⟨he, hf⟩ <;> rcases hk' with ⟨he', hf'⟩ | ⟨he', hf'⟩
    · exact Or.inl ⟨he.trans he'.symm, hf.trans hf'.symm⟩
    · exact Or.inr (Or.inl ⟨he.trans hf'.symm, hf.trans he'.symm⟩)
    · exact Or.inr (Or.inl ⟨he.trans hf'.symm, hf.trans he'.symm⟩)
    · exact Or.inl ⟨he.trans he'.symm, hf.trans hf'.symm⟩
  · right; right
    intro v hv hv'
    have hd := cp_disj k k' hkk v
    rcases hk with ⟨he, hf⟩ | ⟨he, hf⟩ <;> rcases hk' with ⟨he', hf'⟩ | ⟨he', hf'⟩ <;>
      subst he hf he' hf' <;> tauto

lemma cross_char {e f : Sym2 (Fin 32)} {x : E2} (h : IsCrossing G0 pos arc e f x) :
    IsCP e f ∧ ∀ y : E2, y ∈ arc e → y ∈ arc f → y = x := by
  obtain ⟨he, hf, hne, hxe, hxf, hxr⟩ := h
  induction e using Sym2.ind with | h a b => ?_
  induction f using Sym2.ind with | h c d => ?_
  rw [SimpleGraph.mem_edgeSet] at he hf
  rw [arc_mk] at hxe hxf ⊢
  have hq := quadOK_sound (quadOK_of_adj he hf) hne
  cases hc : crossB a.val b.val c.val d.val
  · exact absurd (hq.2 hc x hxe hxf) hxr
  · exact ⟨crossB_spec hc, fun y hy1 hy2 => hq.1 hc y x hy1 hy2 hxe hxf⟩

/-- The straight-line drawing of `G0` is IC-planar. -/
theorem G0_IC : IsICDrawing G0 pos arc := by
  refine ⟨⟨pos_inj, fun u v huv => ?_, fun u v w huv hw => ?_⟩, ?_, ?_⟩
  · rw [arc_mk]
    exact isArc_segment (pos_inj.ne (G0.ne_of_adj huv))
  · rw [arc_mk] at hw
    exact avoid_ok huv hw
  · intro e f g x y hx hy
    obtain ⟨h1, hu⟩ := cross_char hx
    obtain ⟨h2, -⟩ := cross_char hy
    have hfg := cp_partner h1 h2
    refine ⟨hfg, (hu y hy.2.2.2.1 ?_).symm⟩
    rw [hfg]
    exact hy.2.2.2.2.1
  · intro e f e' f' x y hx hy
    exact cp_two (cross_char hx).1 (cross_char hy).1

/-! ## Part 5. `G0` is 6-connected -/

/-- A list of vertices, each joined to the next. -/
def chainB : List ℕ → Bool
  | [] => true
  | [a] => decide (a < 32)
  | a :: b :: rest => decide (a < 32) && adjB a b && chainB (b :: rest)

/-- The lists are pairwise disjoint. -/
def disjB : List (List ℕ) → Bool
  | [] => true
  | I :: rest => rest.all (fun J => I.all (fun x => !J.contains x)) && disjB rest

/-- Six internally disjoint paths from `u` to `r` with interiors `ps`. -/
def entryOK (r u : ℕ) (ps : List (List ℕ)) : Bool :=
  ps.length == 6 && ps.all (fun I => chainB (u :: (I ++ [r]))) && disjB ps

def rootB (i : ℕ) : ℕ := roots.getD i 0

def connB : Bool :=
  disjB ((List.range 6).map fun i => [rootB i]) && allBelow (fun i => decide (rootB i < 32)) 6 &&
  allBelow (fun i => allBelow (fun u => u == rootB i || adjB u (rootB i) ||
    mcert.any (fun e => e.1 == rootB i && e.2.1 == u && entryOK (rootB i) u e.2.2)) 32) 6

theorem connB_ok : connB = true := by decide +kernel

/-- Pairwise disjoint lists that all meet `Y` are at most `|Y|` many. -/
theorem pigeon : ∀ (ps : List (List ℕ)) (Y : Finset ℕ), disjB ps = true →
    (∀ I ∈ ps, ∃ x ∈ I, x ∈ Y) → ps.length ≤ Y.card
  | [], Y, _, _ => by simp
  | I :: rest, Y, hd, hm => by
    simp only [disjB, Bool.and_eq_true, List.all_eq_true] at hd
    obtain ⟨x, hxI, hxY⟩ := hm I List.mem_cons_self
    have hrest : ∀ J ∈ rest, ∃ z ∈ J, z ∈ Y.erase x := by
      intro J hJ
      obtain ⟨z, hzJ, hzY⟩ := hm J (List.mem_cons_of_mem _ hJ)
      refine ⟨z, hzJ, Finset.mem_erase.2 ⟨?_, hzY⟩⟩
      rintro rfl
      have h1 := hd.1 J hJ z hxI
      simp at h1
      exact h1 hzJ
    have h2 := pigeon rest (Y.erase x) hd.2 hrest
    rw [Finset.card_erase_of_mem hxY] at h2
    have h3 : 0 < Y.card := Finset.card_pos.2 ⟨x, hxY⟩
    simp only [List.length_cons]
    omega

theorem chainB_head {b : ℕ} {L : List ℕ} (h : chainB (b :: L) = true) : b < 32 := by
  cases L with
  | nil => simpa [chainB] using h
  | cons c L =>
    simp only [chainB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1

/-- A chain avoiding `X` connects its first vertex to each of its vertices in `G0 - X`. -/
theorem chain_reach (X : Finset (Fin 32)) : ∀ (L : List ℕ) (a : Fin 32) (haX : a ∉ X),
    chainB (a.val :: L) = true → (∀ x ∈ L, ∀ v : Fin 32, v.val = x → v ∉ X) →
    ∀ (z : Fin 32) (hzX : z ∉ X), z.val ∈ a.val :: L →
      (G0.induce ((X : Set (Fin 32))ᶜ)).Reachable ⟨a, haX⟩ ⟨z, hzX⟩
  | [], a, haX, _, _, z, hzX, hz => by
    have h1 : z = a := Fin.ext (by simpa using hz)
    subst h1
    exact SimpleGraph.Reachable.refl _
  | b :: L, a, haX, hc, hL, z, hzX, hz => by
    simp only [chainB, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨_, hab⟩, hrest⟩ := hc
    have hb32 : b < 32 := chainB_head hrest
    have hbX : (⟨b, hb32⟩ : Fin 32) ∉ X := hL b List.mem_cons_self _ rfl
    have hadj : (G0.induce ((X : Set (Fin 32))ᶜ)).Adj ⟨a, haX⟩ ⟨⟨b, hb32⟩, hbX⟩ := hab
    rcases List.mem_cons.1 hz with hza | hzr
    · have h1 : z = a := Fin.ext hza
      subst h1
      exact SimpleGraph.Reachable.refl _
    · exact hadj.reachable.trans (chain_reach X L ⟨b, hb32⟩ hbX hrest
        (fun x hx v hv => hL x (List.mem_cons_of_mem _ hx) v hv) z hzX hzr)

/-- `G0` is 6-connected. -/
theorem G0_kconn : IsKConnected G0 6 := by
  have hc := connB_ok
  simp only [connB, Bool.and_eq_true] at hc
  obtain ⟨⟨hdisj, hlt⟩, hall⟩ := hc
  refine ⟨by simp, fun X hX => ?_⟩
  have hYc : (X.image Fin.val).card < 6 := lt_of_le_of_lt Finset.card_image_le hX
  -- some root survives
  have hroot : ∃ i < 6, ∃ hi : rootB i < 32, (⟨rootB i, hi⟩ : Fin 32) ∉ X := by
    by_contra hno
    push Not at hno
    have h1 := pigeon ((List.range 6).map fun i => [rootB i]) (X.image Fin.val) hdisj (by
      intro I hI
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hI
      have hi6 : i < 6 := List.mem_range.1 hi
      have hi32 : rootB i < 32 := by
        have := (allBelow_iff _ _).1 hlt i hi6
        simpa using this
      exact ⟨rootB i, List.mem_singleton_self _,
        Finset.mem_image.2 ⟨⟨rootB i, hi32⟩, hno i hi6 hi32, rfl⟩⟩)
    simp only [List.length_map, List.length_range] at h1
    omega
  obtain ⟨i, hi6, hi32, hrX⟩ := hroot
  set r : Fin 32 := ⟨rootB i, hi32⟩ with hr
  have hreach : ∀ (u : Fin 32) (huX : u ∉ X),
      (G0.induce ((X : Set (Fin 32))ᶜ)).Reachable ⟨u, huX⟩ ⟨r, hrX⟩ := by
    intro u huX
    have h1 := (allBelow_iff _ _).1 ((allBelow_iff _ _).1 hall i hi6) u.val u.isLt
    simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, Bool.and_eq_true] at h1
    rcases h1 with (h2 | h2) | ⟨e, he, ⟨h3, h4⟩, h5⟩
    · have h6 : u = r := Fin.ext h2
      subst h6
      exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (G := G0.induce ((X : Set (Fin 32))ᶜ)) h2
    · simp only [entryOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h5
      obtain ⟨⟨hlen, hch⟩, hd⟩ := h5
      have hex : ∃ I ∈ e.2.2, ∀ x ∈ I, x ∉ X.image Fin.val := by
        by_contra hno
        push Not at hno
        have := pigeon e.2.2 (X.image Fin.val) hd hno
        omega
      obtain ⟨I, hI, hIX⟩ := hex
      have hcI := hch I hI
      refine chain_reach X (I ++ [rootB i]) u huX ?_ ?_ r hrX ?_
      · exact hcI
      · intro x hx v hv hvX
        rcases List.mem_append.1 hx with hx1 | hx1
        · exact hIX x hx1 (Finset.mem_image.2 ⟨v, hvX, hv⟩)
        · have h7 : v = r := Fin.ext (by simpa using hv.trans (List.mem_singleton.1 hx1))
          subst h7
          exact hrX hvX
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_singleton.2 rfl))
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  exact ⟨⟨r, hrX⟩, fun w => (hreach w.1 w.2).symm⟩

lemma kconn_mono {G H : SimpleGraph (Fin 32)} (hG : IsKConnected G 6) (hle : G ≤ H) :
    IsKConnected H 6 :=
  ⟨hG.1, fun X hX => (hG.2 X hX).mono (fun _ _ h => hle h)⟩

/-! ## Part 6. A maximal IC-planar supergraph -/

theorem exists_maximal {n : ℕ} (G : SimpleGraph (Fin n)) (hG : IsICPlanar G) :
    ∃ H : SimpleGraph (Fin n), G ≤ H ∧ IsMaximalICPlanar H := by
  let S : Set (SimpleGraph (Fin n)) := {H | G ≤ H ∧ IsICPlanar H}
  obtain ⟨H, hH⟩ := (Set.toFinite S).exists_maximal ⟨G, le_refl G, hG⟩
  refine ⟨H, hH.1.1, hH.1.2, fun u v huv hnadj hIC => hnadj ?_⟩
  have hle : H ≤ H ⊔ SimpleGraph.edge u v := le_sup_left
  have h2 : H ⊔ SimpleGraph.edge u v ≤ H := hH.2 ⟨hH.1.1.trans hle, hIC⟩ hle
  apply h2
  rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj]
  exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, huv⟩

end Sol459412

open Sol459412 in
theorem OMA.solution : type_of% @OMA.S_mo_459412.main := by
  obtain ⟨H, hle, hmax⟩ := exists_maximal G0 ⟨pos, arc, G0_IC⟩
  exact ⟨32, H, hmax, kconn_mono G0_kconn hle⟩
