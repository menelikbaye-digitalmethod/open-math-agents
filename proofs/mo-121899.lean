import OMAStatements.S_mo_121899
import Mathlib

/-!
# Disproof of mo-121899 (second sub-question): the twisted prism of Schoenhardt

`Y` is the boundary of a twisted triangular prism in `R^3` (6 vertices `P 0 .. P 5`, 8 triangles
`T 0 .. T 7`, all their nonempty subsets as faces), and `S` is the tetrahedron with vertices
`0, 200 e1, 200 e2, 200 e3`, which contains the prism in its interior. All coordinates are
integers.

Suppose a simplicial complex `X` contains every face of `Y`, has underlying space the tetrahedron,
and has no vertices besides the six `P k` and the four `Q j`. The point `x0 = (40, 40, 50)` inside
the prism lies in the hull of a face `s` of `X`.

* `no_cross`: if `y` is in the hull of `s` and some point `a x0 + b y` with `a > 0`, `a + b = 1`
  lies in a triangle `T i`, then by the intersection condition of `X` for the faces `s` and `T i`
  that point lies in the hull of the common vertices of `s` and `T i`; this hull is an extreme
  subset of the simplex `s` (`extreme_face`, here the affine independence of `s` is used), so `x0`
  lies in `T i`; but `x0` is on none of the eight planes.
* Hence `s` contains no `Q j` (the segment from `x0` to `Q j` meets a triangle) and does not
  contain both ends of one of the three outside diagonals `P1 P3`, `P2 P4`, `P0 P5` (the segment
  from `x0` to the midpoint of the diagonal meets a triangle).
* A set of vertices of the prism without an outside diagonal lies in one of the eight triangles
  (`comb_check`), so `x0` lies in the hull of a triangle: contradiction.

That `Y` is a simplicial complex is shown from integer tables of linear functionals (`indN` for
affine independence, `sepN` for the intersection condition of two triangles, lemmas `sep_set` and
`inter_sub`). All tables were found by exact rational computation and are checked by `decide`.
No topology and no general position argument is used.
-/

namespace OMA.P_mo_121899

/-- The ambient space. -/
abbrev E := Fin 3 → ℝ

/-! ### General lemmas -/

/-- In a simplex (affinely independent vertex set `s`), the hull of the vertices lying in `U` is an
extreme subset: if a point `a x + b y` with `a > 0` of the simplex lies in it, so does `x`. -/
lemma extreme_face {s : Finset E} (hs : AffineIndependent ℝ ((↑) : s → E)) (U : Set E)
    {x y : E} (hx : x ∈ convexHull ℝ (s : Set E)) (hy : y ∈ convexHull ℝ (s : Set E))
    {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hp : a • x + b • y ∈ convexHull ℝ ((s : Set E) ∩ U)) :
    x ∈ convexHull ℝ ((s : Set E) ∩ U) := by
  classical
  have hcoe : ((s : Set E) ∩ U) = ((s.filter (· ∈ U) : Finset E) : Set E) := by
    ext v; simp
  rw [hcoe] at hp ⊢
  rw [Finset.mem_convexHull'] at hx hy hp ⊢
  obtain ⟨wx, hwx0, hwx1, hwx⟩ := hx
  obtain ⟨wy, hwy0, hwy1, hwy⟩ := hy
  obtain ⟨wp, hwp0, hwp1, hwp⟩ := hp
  have h0 : ∑ v ∈ s, (a * wx v + b * wy v - (if v ∈ U then wp v else 0)) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.sum_filter, hwp1, hwx1, hwy1]
    linarith
  have h1 : ∑ v ∈ s, (a * wx v + b * wy v - (if v ∈ U then wp v else 0)) • v = 0 := by
    simp only [sub_smul, add_smul, mul_smul, ite_smul, zero_smul]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum,
      ← Finset.sum_filter, hwp, hwx, hwy]
    simp
  have hz : ∀ v ∈ s, a * wx v + b * wy v - (if v ∈ U then wp v else 0) = 0 := by
    intro v hv
    have h2 := affineIndependent_iff.1 hs Finset.univ
      (fun i => a * wx i + b * wy i - (if (i : E) ∈ U then wp i else 0))
      (by rw [Finset.sum_coe_sort s
        (fun v => a * wx v + b * wy v - (if v ∈ U then wp v else 0))]; exact h0)
      (by rw [Finset.sum_coe_sort s
        (fun v => (a * wx v + b * wy v - (if v ∈ U then wp v else 0)) • v)]; exact h1)
      ⟨v, hv⟩ (Finset.mem_univ _)
    exact h2
  have hU : ∀ v ∈ s, wx v ≠ 0 → v ∈ U := by
    intro v hv hne
    by_contra hvU
    have h2 := hz v hv
    rw [if_neg hvU, sub_zero] at h2
    have h3 : 0 < wx v := lt_of_le_of_ne (hwx0 v hv) (Ne.symm hne)
    have h4 : 0 ≤ b * wy v := mul_nonneg hb (hwy0 v hv)
    have h5 : 0 < a * wx v := mul_pos ha h3
    linarith
  refine ⟨wx, fun v hv => hwx0 v (Finset.mem_filter.1 hv).1, ?_, ?_⟩
  · rw [Finset.sum_filter_of_ne hU]; exact hwx1
  · rw [Finset.sum_filter_of_ne (fun v hv hne => hU v hv (fun h => hne (by rw [h, zero_smul])))]
    exact hwx

/-- A weakly separating functional that touches the first set only in points of `U` shows that the
two hulls meet inside the hull of `U`. -/
lemma sep_set (S T U : Set E) (f : E →ₗ[ℝ] ℝ) (c : ℝ)
    (hS : ∀ v ∈ S, f v ≤ c ∧ (f v < c ∨ v ∈ U)) (hT : ∀ v ∈ T, c ≤ f v) :
    convexHull ℝ S ∩ convexHull ℝ T ⊆ convexHull ℝ U := by
  rintro x ⟨hxS, hxT⟩
  have hfx : c ≤ f x := (convexHull_min hT (convex_halfSpace_ge f.isLinear c)) hxT
  rw [convexHull_eq] at hxS
  obtain ⟨ι, t, w, z, hw0, hw1, hz, rfl⟩ := hxS
  rw [Finset.centerMass_eq_of_sum_1 _ _ hw1] at hfx ⊢
  rw [map_sum] at hfx
  have hsum : ∑ i ∈ t, w i * (c - f (z i)) = c - ∑ i ∈ t, f (w i • z i) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, map_smul, smul_eq_mul,
      one_mul]
  have hterm : ∀ i ∈ t, 0 ≤ w i * (c - f (z i)) := fun i hi =>
    mul_nonneg (hw0 i hi) (sub_nonneg.2 (hS _ (hz i hi)).1)
  have hzero : ∀ i ∈ t, w i * (c - f (z i)) = 0 := by
    have h : ∑ i ∈ t, w i * (c - f (z i)) = 0 :=
      le_antisymm (by rw [hsum]; linarith) (Finset.sum_nonneg hterm)
    exact (Finset.sum_eq_zero_iff_of_nonneg hterm).1 h
  have hU : ∀ i ∈ t, w i ≠ 0 → z i ∈ U := by
    intro i hi hne
    rcases (hS _ (hz i hi)).2 with h | h
    · rcases mul_eq_zero.1 (hzero i hi) with h2 | h2
      · exact absurd h2 hne
      · linarith
    · exact h
  rw [← Finset.sum_filter_of_ne (p := fun i => w i ≠ 0)
    (fun i _ hne (h : w i = 0) => hne (by rw [h, zero_smul]))]
  refine (convex_convexHull ℝ U).sum_mem (fun i hi => hw0 i (Finset.mem_filter.1 hi).1) ?_ ?_
  · rw [Finset.sum_filter_ne_zero]; exact hw1
  · intro i hi
    exact subset_convexHull ℝ U (hU i (Finset.mem_filter.1 hi).1 (Finset.mem_filter.1 hi).2)

/-- The intersection axiom passes from two simplices to their faces. -/
lemma inter_sub {S T s t : Finset E} (hS : AffineIndependent ℝ ((↑) : S → E))
    (hT : AffineIndependent ℝ ((↑) : T → E)) (hs : s ⊆ S) (ht : t ⊆ T)
    (h : convexHull ℝ (S : Set E) ∩ convexHull ℝ (T : Set E) ⊆
      convexHull ℝ ((S : Set E) ∩ (T : Set E))) :
    convexHull ℝ (s : Set E) ∩ convexHull ℝ (t : Set E) ⊆
      convexHull ℝ ((s : Set E) ∩ (t : Set E)) := by
  classical
  rintro x ⟨hxs, hxt⟩
  have hx : x ∈ convexHull ℝ (((S ∩ T : Finset E) : Set E)) := by
    rw [Finset.coe_inter]
    exact h ⟨convexHull_mono (by exact_mod_cast hs) hxs, convexHull_mono (by exact_mod_cast ht) hxt⟩
  have h1 : x ∈ convexHull ℝ ((s : Set E) ∩ ((S ∩ T : Finset E) : Set E)) := by
    rw [hS.convexHull_inter hs Finset.inter_subset_left]; exact ⟨hxs, hx⟩
  have h2 : x ∈ convexHull ℝ ((t : Set E) ∩ ((S ∩ T : Finset E) : Set E)) := by
    rw [hT.convexHull_inter ht Finset.inter_subset_right]; exact ⟨hxt, hx⟩
  have h3 : x ∈ convexHull ℝ ((((s ∩ (S ∩ T) : Finset E)) : Set E) ∩
      (((t ∩ (S ∩ T) : Finset E)) : Set E)) := by
    rw [hS.convexHull_inter (Finset.inter_subset_left.trans hs)
      (Finset.inter_subset_right.trans Finset.inter_subset_left)]
    exact ⟨by rw [Finset.coe_inter]; exact h1, by rw [Finset.coe_inter]; exact h2⟩
  refine convexHull_mono ?_ h3
  intro v hv
  simp only [Finset.coe_inter, Set.mem_inter_iff, Finset.mem_coe] at hv ⊢
  exact ⟨hv.1.1, hv.2.1⟩

/-- A finite family is affinely independent if every member is cut off from the others by a
level set of a linear functional. -/
lemma indep_image {ι : Type} [Fintype ι] [DecidableEq ι] (p : ι → E)
    (h : ∀ k, ∃ (f : E →ₗ[ℝ] ℝ) (c : ℝ), f (p k) ≠ c ∧ ∀ m, m ≠ k → f (p m) = c) :
    AffineIndependent ℝ ((↑) : ↥(Finset.univ.image p) → E) := by
  have hp : AffineIndependent ℝ p := by
    rw [affineIndependent_iff_of_fintype]
    intro w hw hv k
    rw [Finset.weightedVSub_eq_linear_combination _ hw] at hv
    obtain ⟨f, c, hk, hm⟩ := h k
    have h1 : ∑ i, w i * (f (p i) - c) = 0 := by
      have h2 := congrArg f hv
      simp only [map_sum, map_smul, smul_eq_mul, map_zero] at h2
      simp only [mul_sub, Finset.sum_sub_distrib, h2, ← Finset.sum_mul, hw, zero_mul, sub_zero]
    rw [Finset.sum_eq_single k (fun m _ hmk => by rw [hm m hmk]; simp) (by simp)] at h1
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact h2
    · exact absurd (sub_eq_zero.1 h2) hk
  refine AffineIndependent.mono hp.range ?_
  intro v hv
  simpa using hv


/-! ### The data: the twisted prism of Schoenhardt inside a tetrahedron

All certificates are integer tables; they were computed by exact rational arithmetic and are
checked here by `decide`. -/

/-- Integer coordinates of the six vertices: `0, 1, 2` the bottom triangle, `3, 4, 5` the top
triangle (twisted by about 30 degrees). -/
def C : Fin 6 → Fin 3 → ℤ :=
  ![![60, 40, 40],
    ![30, 58, 40],
    ![30, 22, 40],
    ![58, 50, 60],
    ![22, 50, 60],
    ![40, 20, 60]]

/-- The eight triangles of the boundary of the twisted prism: bottom, top, and six side triangles
(the side edges are `03, 14, 25`, the diagonal edges are `04, 15, 23`). -/
def tri : Fin 8 → Fin 3 → Fin 6 :=
  ![![0, 1, 2],
    ![3, 4, 5],
    ![0, 1, 4],
    ![0, 3, 4],
    ![1, 2, 5],
    ![1, 4, 5],
    ![2, 0, 3],
    ![2, 5, 3]]

/-- An interior point of the twisted prism. -/
def X0 : Fin 3 → ℤ := ![40, 40, 50]

/-- The vertices of the big tetrahedron. -/
def QZ : Fin 4 → Fin 3 → ℤ :=
  ![![0, 0, 0],
    ![200, 0, 0],
    ![0, 200, 0],
    ![0, 0, 200]]

/-- First ends of the three diagonals `13, 24, 05` that run outside the twisted prism. -/
def outA : Fin 3 → Fin 6 := ![1, 2, 0]

/-- Second ends of the three outside diagonals. -/
def outB : Fin 3 → Fin 6 := ![3, 4, 5]

/-- One end of the outside diagonal `m`. -/
def pick (m : Fin 3) (b : Bool) : Fin 6 := if b then outA m else outB m

/-- The value of the linear functional with coefficients `n 0, n 1, n 2` (`n 3` is a level). -/
def ev (n : Fin 4 → ℤ) (v : Fin 3 → ℤ) : ℤ := n 0 * v 0 + n 1 * v 1 + n 2 * v 2

/-- The planes of the eight triangles. -/
def planeN : Fin 8 → Fin 4 → ℤ :=
  ![![0, 0, 1080, 43200],
    ![0, 0, 1080, 64800],
    ![360, 600, 384, 60960],
    ![0, -720, 360, -14400],
    ![-720, 0, 360, -7200],
    ![600, 360, 384, 54240],
    ![360, -600, 336, 11040],
    ![-600, 360, 336, 3360]]

/-- For triangle `i` and its vertex number `l`: a functional that is constant on the other two
vertices and takes another value at this one. -/
def indN : Fin 8 → Fin 3 → Fin 4 → ℤ :=
  ![![![36, 0, 0, 1080], ![18, -30, 0, -120], ![-18, -30, 0, -2280]],
    ![![30, 18, 0, 1560], ![30, -18, 0, 840], ![0, -36, 0, -1800]],
    ![![0, -20, -8, -1480], ![0, -20, 10, -400], ![0, 0, 18, 720]],
    ![![0, 0, 36, 2160], ![20, 0, 38, 2720], ![20, 0, 2, 1280]],
    ![![0, -20, -2, -520], ![0, -20, -38, -2680], ![0, 0, -36, -1440]],
    ![![0, 0, -30, -1800], ![0, -20, -38, -2680], ![0, -20, -8, -1480]],
    ![![0, -20, 10, -400], ![0, -20, 28, 680], ![0, 0, 18, 720]],
    ![![0, 0, 30, 1800], ![0, -20, 28, 680], ![0, -20, -2, -520]]]

/-- The same for the big tetrahedron. -/
def indS : Fin 4 → Fin 4 → ℤ :=
  ![![1, 1, 1, 200],
    ![1, 0, 0, 0],
    ![0, 1, 0, 0],
    ![0, 0, 1, 0]]

/-- For two different triangles `i, j`: a functional that is at most the level on triangle `i`, at
least the level on triangle `j`, and reaches the level on triangle `i` only at common vertices. -/
def sepN : Fin 8 → Fin 8 → Fin 4 → ℤ :=
  ![![![0, 0, 0, 0], ![0, 0, 1, 60], ![3, 5, 4, 540], ![1, 0, 2, 140], ![-1, 0, 1, 10], ![0, 1, 2, 138], ![3, -5, 3, 100], ![0, -1, 2, 58]],
    ![![0, 0, -1, -40], ![0, 0, 0, 0], ![-1, 0, -2, -142], ![0, 1, -1, -10], ![0, -1, -2, -140], ![-5, -3, -4, -500], ![1, 0, -2, -62], ![5, -3, -3, -40]],
    ![![0, 0, -1, -40], ![0, 0, 1, 60], ![0, 0, 0, 0], ![0, -2, 1, -40], ![-1, -1, -1, -128], ![-3, -2, -2, -286], ![1, -2, 2, 60], ![1, -2, 2, 66]],
    ![![0, 0, -1, -40], ![0, 0, 1, 60], ![-5, -3, -8, -740], ![0, 0, 0, 0], ![-1, -1, -1, -128], ![-1, -1, -1, -132], ![5, -9, 5, 140], ![1, -3, 2, 28]],
    ![![0, 0, -1, -40], ![0, 0, 1, 60], ![1, 1, 1, 128], ![1, 1, 1, 132], ![0, 0, 0, 0], ![3, 5, 8, 700], ![3, -1, -2, -12], ![9, -5, -5, -40]],
    ![![0, 0, -1, -40], ![0, 0, 1, 60], ![2, 3, 2, 314], ![1, 1, 1, 132], ![2, 0, -1, 20], ![0, 0, 0, 0], ![2, -1, -2, -54], ![2, -1, -2, -60]],
    ![![0, 0, -1, -40], ![0, 0, 1, 60], ![-1, 2, -2, -60], ![0, 2, -1, 40], ![-1, 0, 1, 10], ![-2, 1, 2, 60], ![0, 0, 0, 0], ![-5, 0, 7, 130]],
    ![![0, 0, -1, -40], ![0, 0, 1, 60], ![-1, 2, -2, -60], ![0, 1, -1, -10], ![-2, 0, 1, -20], ![-2, 1, 2, 60], ![0, 5, -7, -170], ![0, 0, 0, 0]]]


set_option maxRecDepth 100000 in
lemma plane_check : ∀ i : Fin 8, (∀ l : Fin 3, ev (planeN i) (C (tri i l)) = planeN i 3) ∧
    ev (planeN i) X0 ≠ planeN i 3 := by
  decide

set_option maxRecDepth 100000 in
lemma ind_check : ∀ (i : Fin 8) (l : Fin 3), ev (indN i l) (C (tri i l)) ≠ indN i l 3 ∧
    ∀ m : Fin 3, m ≠ l → ev (indN i l) (C (tri i m)) = indN i l 3 := by
  decide

set_option maxRecDepth 100000 in
lemma indS_check : ∀ j : Fin 4, ev (indS j) (QZ j) ≠ indS j 3 ∧
    ∀ m : Fin 4, m ≠ j → ev (indS j) (QZ m) = indS j 3 := by
  decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma sep_check : ∀ i j : Fin 8, i ≠ j →
    (∀ l : Fin 3, ev (sepN i j) (C (tri i l)) ≤ sepN i j 3 ∧
      (ev (sepN i j) (C (tri i l)) < sepN i j 3 ∨ ∃ l' : Fin 3, tri j l' = tri i l)) ∧
    ∀ l : Fin 3, sepN i j 3 ≤ ev (sepN i j) (C (tri j l)) := by
  decide

set_option maxRecDepth 100000 in
lemma box_check : ∀ k : Fin 6, (∀ c : Fin 3, 0 ≤ C k c) ∧ C k 0 + C k 1 + C k 2 ≤ 200 := by
  decide

set_option maxRecDepth 100000 in
/-- A set of vertices of the prism that contains no outside diagonal lies in one triangle. -/
lemma comb_check : ∀ b0 b1 b2 : Bool, ∃ i : Fin 8, ∀ k : Fin 6,
    k ≠ pick 0 b0 → k ≠ pick 1 b1 → k ≠ pick 2 b2 → ∃ l : Fin 3, tri i l = k := by
  decide

/-! ### From integers to real points -/

/-- An integer vector as a point of real 3-space. -/
noncomputable def toR (v : Fin 3 → ℤ) : E := fun c => (v c : ℝ)

/-- The six vertices of the twisted prism. -/
noncomputable def P (k : Fin 6) : E := toR (C k)

/-- The interior point. -/
noncomputable def x0 : E := toR X0

/-- The four vertices of the big tetrahedron. -/
noncomputable def Q (j : Fin 4) : E := toR (QZ j)

/-- The linear functional with integer coefficients `n 0, n 1, n 2`. -/
noncomputable def lin (n : Fin 4 → ℤ) : E →ₗ[ℝ] ℝ :=
  ((n 0 : ℤ) : ℝ) • (LinearMap.proj 0 : E →ₗ[ℝ] ℝ) + ((n 1 : ℤ) : ℝ) • (LinearMap.proj 1 : E →ₗ[ℝ] ℝ)
    + ((n 2 : ℤ) : ℝ) • (LinearMap.proj 2 : E →ₗ[ℝ] ℝ)

lemma lin_toR (n : Fin 4 → ℤ) (v : Fin 3 → ℤ) : lin n (toR v) = ((ev n v : ℤ) : ℝ) := by
  simp [lin, toR, ev]

/-- The vertex set of triangle `i`. -/
noncomputable def T (i : Fin 8) : Finset E := Finset.univ.image (fun l => P (tri i l))

/-- The vertex set of the big tetrahedron. -/
noncomputable def S : Finset E := Finset.univ.image Q

lemma mem_T_iff (i : Fin 8) (v : E) : v ∈ T i ↔ ∃ l, P (tri i l) = v := by
  simp [T]

lemma T_indep (i : Fin 8) : AffineIndependent ℝ ((↑) : ↥(T i) → E) := by
  refine indep_image _ (fun l => ⟨lin (indN i l), ((indN i l 3 : ℤ) : ℝ), ?_, ?_⟩)
  · simp only [P, lin_toR]
    exact_mod_cast (ind_check i l).1
  · intro m hm
    simp only [P, lin_toR]
    exact_mod_cast (ind_check i l).2 m hm

lemma S_indep : AffineIndependent ℝ ((↑) : ↥S → E) := by
  refine indep_image _ (fun j => ⟨lin (indS j), ((indS j 3 : ℤ) : ℝ), ?_, ?_⟩)
  · simp only [Q, lin_toR]
    exact_mod_cast (indS_check j).1
  · intro m hm
    simp only [Q, lin_toR]
    exact_mod_cast (indS_check j).2 m hm

lemma x0_notMem_T (i : Fin 8) : x0 ∉ convexHull ℝ (T i : Set E) := by
  intro h
  have hsub : (T i : Set E) ⊆ {w : E | lin (planeN i) w = ((planeN i 3 : ℤ) : ℝ)} := by
    intro v hv
    obtain ⟨l, rfl⟩ := (mem_T_iff i v).1 (Finset.mem_coe.1 hv)
    simp only [Set.mem_ofPred_eq, P, lin_toR]
    exact_mod_cast (plane_check i).1 l
  have h2 := convexHull_min hsub (convex_hyperplane (lin (planeN i)).isLinear _) h
  simp only [Set.mem_ofPred_eq, x0, lin_toR] at h2
  exact (plane_check i).2 (by exact_mod_cast h2)

lemma T_pair (i j : Fin 8) : convexHull ℝ (T i : Set E) ∩ convexHull ℝ (T j : Set E) ⊆
    convexHull ℝ ((T i : Set E) ∩ (T j : Set E)) := by
  by_cases hij : i = j
  · subst hij
    rw [Set.inter_self, Set.inter_self]
  · obtain ⟨h1, h2⟩ := sep_check i j hij
    refine sep_set _ _ _ (lin (sepN i j)) ((sepN i j 3 : ℤ) : ℝ) ?_ ?_
    · intro v hv
      obtain ⟨l, rfl⟩ := (mem_T_iff i v).1 (Finset.mem_coe.1 hv)
      obtain ⟨ha, hb⟩ := h1 l
      simp only [P, lin_toR]
      refine ⟨by exact_mod_cast ha, ?_⟩
      rcases hb with hb | ⟨l', hl'⟩
      · left
        exact_mod_cast hb
      · right
        exact ⟨hv, Finset.mem_coe.2 ((mem_T_iff j _).2 ⟨l', by rw [hl']; rfl⟩)⟩
    · intro v hv
      obtain ⟨l, rfl⟩ := (mem_T_iff j v).1 (Finset.mem_coe.1 hv)
      simp only [P, lin_toR]
      exact_mod_cast h2 l

/-- The boundary complex of the twisted prism: all nonempty subsets of the eight triangles. -/
noncomputable def Y : Geometry.SimplicialComplex ℝ E where
  faces := {s | s.Nonempty ∧ ∃ i, s ⊆ T i}
  isRelLowerSet_faces := fun _ ha => ⟨ha.1, fun _ hba hb => ⟨hb, ha.2.imp fun _ hi => hba.trans hi⟩⟩
  indep := by
    rintro s ⟨-, i, hi⟩
    exact AffineIndependent.mono (T_indep i) (by exact_mod_cast hi)
  inter_subset_convexHull := by
    rintro s t ⟨-, i, hi⟩ ⟨-, j, hj⟩
    exact inter_sub (T_indep i) (T_indep j) hi hj (T_pair i j)

lemma T_mem_Y (i : Fin 8) : T i ∈ Y.faces :=
  ⟨⟨P (tri i 0), (mem_T_iff i _).2 ⟨0, rfl⟩⟩, i, subset_rfl⟩

/-- Points with nonnegative coordinates of sum at most 200 lie in the big tetrahedron. -/
lemma mem_hull_S (v : E) (h0 : ∀ c, 0 ≤ v c) (h1 : v 0 + v 1 + v 2 ≤ 200) :
    v ∈ convexHull ℝ (S : Set E) := by
  have h := (convex_convexHull ℝ (S : Set E)).sum_mem (t := Finset.univ)
    (w := ![1 - (v 0 + v 1 + v 2) / 200, v 0 / 200, v 1 / 200, v 2 / 200]) (z := Q)
    (by
      intro j _
      fin_cases j
      · simp; linarith
      · simpa using div_nonneg (h0 0) (by norm_num)
      · simpa using div_nonneg (h0 1) (by norm_num)
      · simpa using div_nonneg (h0 2) (by norm_num))
    (by
      rw [Fin.sum_univ_four]
      show 1 - (v 0 + v 1 + v 2) / 200 + v 0 / 200 + v 1 / 200 + v 2 / 200 = 1
      ring)
    (fun j _ => subset_convexHull ℝ _ (by simp [S]))
  convert h using 1
  ext c
  fin_cases c <;> simp [Fin.sum_univ_four, Q, toR, QZ]

lemma P_mem_hull_S (k : Fin 6) : P k ∈ convexHull ℝ (S : Set E) := by
  obtain ⟨h0, h1⟩ := box_check k
  refine mem_hull_S _ (fun c => ?_) ?_
  · simp only [P, toR]
    exact_mod_cast h0 c
  · simp only [P, toR]
    exact_mod_cast h1

set_option maxRecDepth 100000 in
lemma x0_box_check : (∀ c : Fin 3, 0 ≤ X0 c) ∧ X0 0 + X0 1 + X0 2 ≤ 200 := by
  decide

lemma x0_mem_hull_S : x0 ∈ convexHull ℝ (S : Set E) := by
  obtain ⟨h0, h1⟩ := x0_box_check
  refine mem_hull_S _ (fun c => ?_) ?_
  · simp only [x0, toR]
    exact_mod_cast h0 c
  · simp only [x0, toR]
    exact_mod_cast h1

lemma Y_space_subset : Y.space ⊆ convexHull ℝ (S : Set E) := by
  intro x hx
  obtain ⟨s, ⟨-, i, hi⟩, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
  refine convexHull_min ?_ (convex_convexHull ℝ _) hxs
  intro v hv
  obtain ⟨l, rfl⟩ := (mem_T_iff i v).1 (hi (Finset.mem_coe.1 hv))
  exact P_mem_hull_S _

lemma mem_hull_T (i : Fin 8) (u : Fin 3 → ℝ) (hu : ∀ l, 0 ≤ u l) (h1 : ∑ l, u l = 1) :
    ∑ l, u l • P (tri i l) ∈ convexHull ℝ (T i : Set E) :=
  (convex_convexHull ℝ _).sum_mem (fun l _ => hu l) h1
    (fun l _ => subset_convexHull ℝ _ (Finset.mem_coe.2 ((mem_T_iff i _).2 ⟨l, rfl⟩)))


/-- The midpoints of the three outside diagonals. -/
def Mid : Fin 3 → Fin 3 → ℤ :=
  ![![44, 54, 50],
    ![26, 36, 50],
    ![50, 30, 50]]

/-- Crossing certificates for the vertices of the big tetrahedron: the point
`(w 0 * X0 + w 1 * QZ j) / (w 0 + w 1)` is the combination of the vertices of triangle `crQi j`
with weights `w 2, w 3, w 4` over the same denominator. -/
def crQ : Fin 4 → Fin 5 → ℤ :=
  ![![36, 9, 3, 11, 31],
    ![762, 48, 265, 260, 285],
    ![738, 42, 280, 215, 285],
    ![126, 9, 29, 49, 57]]

/-- The triangles met by the segments from the interior point to the big vertices. -/
def crQi : Fin 4 → Fin 8 := ![0, 6, 2, 1]

/-- Crossing certificates for the midpoints of the outside diagonals. -/
def crD : Fin 3 → Fin 5 → ℤ :=
  ![![54, 30, 42, 1, 41],
    ![54, 30, 41, 1, 42],
    ![6, 4, 5, 0, 5]]

/-- The triangles met by the segments from the interior point to these midpoints. -/
def crDi : Fin 3 → Fin 8 := ![3, 4, 6]

/-- What a crossing certificate `w` says for the integer point `y` and the triangle `i`. -/
def CrossOK (y : Fin 3 → ℤ) (i : Fin 8) (w : Fin 5 → ℤ) : Prop :=
  0 < w 0 ∧ 0 ≤ w 1 ∧ 0 ≤ w 2 ∧ 0 ≤ w 3 ∧ 0 ≤ w 4 ∧ w 2 + w 3 + w 4 = w 0 + w 1 ∧
    ∀ c : Fin 3, w 0 * X0 c + w 1 * y c =
      w 2 * C (tri i 0) c + w 3 * C (tri i 1) c + w 4 * C (tri i 2) c

set_option maxRecDepth 100000 in
lemma crQ_check : ∀ j : Fin 4, CrossOK (QZ j) (crQi j) (crQ j) := by
  unfold CrossOK
  decide

set_option maxRecDepth 100000 in
lemma crD_check : ∀ m : Fin 3, CrossOK (Mid m) (crDi m) (crD m) := by
  unfold CrossOK
  decide

set_option maxRecDepth 100000 in
lemma mid_check : ∀ (m : Fin 3) (c : Fin 3), 2 * Mid m c = C (outA m) c + C (outB m) c := by
  decide

lemma mid_eq (m : Fin 3) : toR (Mid m) = (1 / 2 : ℝ) • P (outA m) + (1 / 2 : ℝ) • P (outB m) := by
  ext c
  have h : ((2 * Mid m c : ℤ) : ℝ) = ((C (outA m) c + C (outB m) c : ℤ) : ℝ) := by
    rw [mid_check m c]
  push_cast at h
  simp only [toR, P, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith

/-- A crossing certificate gives a point of the segment from `x0` to `y`, different from `y`, in
the hull of triangle `i`. -/
lemma cross_int (y : Fin 3 → ℤ) (i : Fin 8) (w : Fin 5 → ℤ) (h : CrossOK y i w) :
    ∃ a b : ℝ, 0 < a ∧ 0 ≤ b ∧ a + b = 1 ∧ a • x0 + b • toR y ∈ convexHull ℝ (T i : Set E) := by
  obtain ⟨h0, h1, h2, h3, h4, hs, hc⟩ := h
  have h0' : (0 : ℝ) < w 0 := by exact_mod_cast h0
  have h1' : (0 : ℝ) ≤ w 1 := by exact_mod_cast h1
  have h2' : (0 : ℝ) ≤ w 2 := by exact_mod_cast h2
  have h3' : (0 : ℝ) ≤ w 3 := by exact_mod_cast h3
  have h4' : (0 : ℝ) ≤ w 4 := by exact_mod_cast h4
  have hs' : (w 2 : ℝ) + w 3 + w 4 = w 0 + w 1 := by exact_mod_cast hs
  have hD : (0 : ℝ) < w 0 + w 1 := by linarith
  have hD' : (w 0 : ℝ) + w 1 ≠ 0 := hD.ne'
  refine ⟨w 0 / (w 0 + w 1), w 1 / (w 0 + w 1), div_pos h0' hD, div_nonneg h1' hD.le, ?_, ?_⟩
  · rw [← add_div, div_self hD']
  · have hm := mem_hull_T i ![(w 2 : ℝ) / (w 0 + w 1), (w 3 : ℝ) / (w 0 + w 1),
      (w 4 : ℝ) / (w 0 + w 1)]
      (by
        intro l
        fin_cases l
        · exact div_nonneg h2' hD.le
        · exact div_nonneg h3' hD.le
        · exact div_nonneg h4' hD.le)
      (by
        rw [Fin.sum_univ_three]
        show (w 2 : ℝ) / (w 0 + w 1) + (w 3 : ℝ) / (w 0 + w 1) + (w 4 : ℝ) / (w 0 + w 1) = 1
        rw [← add_div, ← add_div, hs', div_self hD'])
    have he : ((w 0 : ℝ) / (w 0 + w 1)) • x0 + ((w 1 : ℝ) / (w 0 + w 1)) • toR y =
        ∑ l, ![(w 2 : ℝ) / (w 0 + w 1), (w 3 : ℝ) / (w 0 + w 1),
          (w 4 : ℝ) / (w 0 + w 1)] l • P (tri i l) := by
      ext c
      have hc' : (w 0 : ℝ) * X0 c + w 1 * y c =
          w 2 * C (tri i 0) c + w 3 * C (tri i 1) c + w 4 * C (tri i 2) c := by
        exact_mod_cast hc c
      rw [Fin.sum_univ_three]
      show (w 0 : ℝ) / (w 0 + w 1) * (X0 c : ℝ) + (w 1 : ℝ) / (w 0 + w 1) * (y c : ℝ) =
        (w 2 : ℝ) / (w 0 + w 1) * (C (tri i 0) c : ℝ) + (w 3 : ℝ) / (w 0 + w 1) * (C (tri i 1) c : ℝ)
          + (w 4 : ℝ) / (w 0 + w 1) * (C (tri i 2) c : ℝ)
      field_simp
      linarith
    rw [he]
    exact hm



/-! ### The contradiction -/

/-- In a complex `X` that contains `Y`, a face whose hull contains the interior point `x0` cannot
contain a point `y` such that the segment from `x0` to `y` meets a triangle of `Y` before `y`. -/
lemma no_cross (X : Geometry.SimplicialComplex ℝ E) (hYX : Y.faces ⊆ X.faces) {s : Finset E}
    (hs : s ∈ X.faces) (hx : x0 ∈ convexHull ℝ (s : Set E)) {y : E}
    (hy : y ∈ convexHull ℝ (s : Set E)) (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b = 1)
    (i : Fin 8) (hp : a • x0 + b • y ∈ convexHull ℝ (T i : Set E)) : False := by
  have hps : a • x0 + b • y ∈ convexHull ℝ (s : Set E) :=
    (convex_convexHull ℝ _) hx hy ha.le hb hab
  have h1 := X.inter_subset_convexHull hs (hYX (T_mem_Y i)) ⟨hps, hp⟩
  have h2 := extreme_face (X.indep hs) (T i : Set E) hx hy ha hb hab h1
  exact x0_notMem_T i (convexHull_mono Set.inter_subset_right h2)

end OMA.P_mo_121899

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_121899.main) := by
  intro hmain
  obtain ⟨X, hYX, hXS, hXV⟩ := hmain 3 OMA.P_mo_121899.Y OMA.P_mo_121899.S
    OMA.P_mo_121899.S_indep OMA.P_mo_121899.Y_space_subset
  have hx0 : OMA.P_mo_121899.x0 ∈ X.space := by
    rw [hXS]
    exact OMA.P_mo_121899.x0_mem_hull_S
  obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx0
  have hv : ∀ v ∈ s, (∃ k, v = OMA.P_mo_121899.P k) ∨ (∃ j, v = OMA.P_mo_121899.Q j) := by
    intro v hv
    have hvX : v ∈ X.vertices :=
      X.down_closed hs (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v)
    rcases hXV hvX with h | h
    · left
      obtain ⟨-, i, hi⟩ := h
      obtain ⟨l, hl⟩ := (OMA.P_mo_121899.mem_T_iff i v).1 (hi (Finset.mem_singleton_self v))
      exact ⟨_, hl.symm⟩
    · right
      have h' : v ∈ OMA.P_mo_121899.S := Finset.mem_coe.1 h
      simp only [OMA.P_mo_121899.S, Finset.mem_image, Finset.mem_univ, true_and] at h'
      obtain ⟨j, hj⟩ := h'
      exact ⟨j, hj.symm⟩
  have hQ : ∀ j, OMA.P_mo_121899.Q j ∉ s := by
    intro j hj
    obtain ⟨a, b, ha, hb, hab, hp⟩ := OMA.P_mo_121899.cross_int _ _ _
      (OMA.P_mo_121899.crQ_check j)
    exact OMA.P_mo_121899.no_cross X hYX hs hxs (subset_convexHull ℝ _ (Finset.mem_coe.2 hj))
      a b ha hb hab _ hp
  have hD : ∀ m : Fin 3, ∃ b : Bool,
      OMA.P_mo_121899.P (OMA.P_mo_121899.pick m b) ∉ s := by
    intro m
    by_contra hcon
    have hA : OMA.P_mo_121899.P (OMA.P_mo_121899.pick m true) ∈ s := by
      by_contra h
      exact hcon ⟨true, h⟩
    have hB : OMA.P_mo_121899.P (OMA.P_mo_121899.pick m false) ∈ s := by
      by_contra h
      exact hcon ⟨false, h⟩
    simp only [OMA.P_mo_121899.pick, if_true, Bool.false_eq_true, if_false] at hA hB
    obtain ⟨a, b, ha, hb, hab, hp⟩ := OMA.P_mo_121899.cross_int _ _ _
      (OMA.P_mo_121899.crD_check m)
    refine OMA.P_mo_121899.no_cross X hYX hs hxs ?_ a b ha hb hab _ hp
    rw [OMA.P_mo_121899.mid_eq]
    exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (Finset.mem_coe.2 hA))
      (subset_convexHull ℝ _ (Finset.mem_coe.2 hB)) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨b0, h0⟩ := hD 0
  obtain ⟨b1, h1⟩ := hD 1
  obtain ⟨b2, h2⟩ := hD 2
  obtain ⟨i, hi⟩ := OMA.P_mo_121899.comb_check b0 b1 b2
  have hsT : s ⊆ OMA.P_mo_121899.T i := by
    intro v hvs
    rcases hv v hvs with ⟨k, rfl⟩ | ⟨j, rfl⟩
    · obtain ⟨l, hl⟩ := hi k (fun h => h0 (h ▸ hvs)) (fun h => h1 (h ▸ hvs))
        (fun h => h2 (h ▸ hvs))
      exact (OMA.P_mo_121899.mem_T_iff i _).2 ⟨l, by rw [hl]⟩
    · exact absurd hvs (hQ j)
  exact OMA.P_mo_121899.x0_notMem_T i (convexHull_mono (by exact_mod_cast hsT) hxs)
