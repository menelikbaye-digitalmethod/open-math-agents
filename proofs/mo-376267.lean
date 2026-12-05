import OMAStatements.S_mo_376267

/-!
# PolytopeEuler: Euler's formula and Descartes' theorem for convex polyhedra in ℝ³

Lane C toolkit (ROADMAP #3, part 2 of the polytope toolkit; part 1 is `Polytopes3D.lean`).
Mathlib has no face lattice, no Euler formula and no Descartes theorem for polytopes. This file proves

* `euler`: `V - E + F = 2` for every convex polyhedron `P = conv S` (`S` finite, nonempty interior), with
  vertices = extreme points, edges and facets = faces cut out by supporting planes of dimension 1 and 2
  (the definitions of `Polytopes3D`, copied verbatim);
* `euler_finset`: the same for a finite point set `X` in convex position, not coplanar, with edges and facets
  its exposed subsets of size 2 and of size at least 3 (other than `X`);
* the planar facts behind it: in a finite planar set, every edge has exactly two vertices and every vertex lies on
  exactly two edges (`Planar.edge_ends`, `Planar.vert_structure`), so a polygon has as many edges as vertices
  (`Planar.card_pverts_eq`), and a sweep count (`Planar.count_below`);
* the vertex figure: the edges and facets at a vertex `v` are the vertices and edges of a planar finite set
  `fig X u v` (central projection of the other vertices from `v` onto a plane below `v`).

Method (no Jordan curve theorem): sweep with a generic linear functional `c`. Each edge and each facet is counted
at its highest vertex. At a vertex `v`, the vertex figure is a planar polygon whose vertices below `c(v)` form one
arc, so (number of facets topped at `v`) = (number of edges going down from `v`) - 1, except at the highest
vertex (all edges and facets, equal numbers) and the lowest (none). Summing gives `V - E + F = 1 + 1`.

`import Mathlib` only; copy what you need into a proof (proofs cannot import lean-lib).
-/

namespace PolytopeEuler

open scoped RealInnerProductSpace
open Finset

/-- Euclidean three-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

noncomputable section
open Classical

/-! ## Part 0. Coordinates -/

lemma inner3 (a b : E3) : ⟪a, b⟫ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

/-- The determinant of three vectors of `E3` (as rows), in coordinates. -/
def det3 (a b c : E3) : ℝ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) + a 2 * (b 0 * c 1 - b 1 * c 0)

/-- The cross product in `E3`, so that `⟪cross a b, c⟫ = det3 a b c`. -/
def cross (a b : E3) : E3 :=
  WithLp.toLp 2 ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

lemma inner_cross (a b c : E3) : ⟪cross a b, c⟫ = det3 a b c := by
  simp only [inner3, cross, det3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Cramer's relation: any four vectors of `ℝ³` satisfy this linear dependence. -/
lemma cramer (a b c x : E3) :
    det3 b c x • a - det3 a c x • b + det3 a b x • c - det3 a b c • x = 0 := by
  ext i
  fin_cases i <;> simp [det3] <;> ring

/-- Three vectors orthogonal to a nonzero `n` satisfy the planar relation (their triple product vanishes). -/
lemma coplanar_relation {n d e f : E3} (hn : n ≠ 0) (hd : ⟪n, d⟫ = 0) (he : ⟪n, e⟫ = 0)
    (hf : ⟪n, f⟫ = 0) : det3 n e f • d + det3 n f d • e + det3 n d e • f = 0 := by
  have hdef : det3 d e f = 0 := by
    have key : det3 d e f * ⟪n, n⟫ =
        det3 e f n * ⟪n, d⟫ - det3 d f n * ⟪n, e⟫ + det3 d e n * ⟪n, f⟫ := by
      simp only [inner3, det3]; ring
    rw [hd, he, hf] at key
    have hnn : ⟪n, n⟫ ≠ 0 := by
      rw [real_inner_self_eq_norm_sq]; positivity
    have : det3 d e f * ⟪n, n⟫ = 0 := by rw [key]; ring
    exact (mul_eq_zero.mp this).resolve_right hnn
  have h := cramer d e f n
  rw [hdef, zero_smul, sub_zero] at h
  have e1 : det3 e f n = det3 n e f := by simp only [det3]; ring
  have e2 : det3 d f n = - det3 n f d := by simp only [det3]; ring
  have e3 : det3 d e n = det3 n d e := by simp only [det3]; ring
  rw [e1, e2, e3, neg_smul, sub_neg_eq_add] at h
  exact h

/-! ## Part 1. Exposed subsets of a finite point set -/

/-- The points of `Y` where the linear functional `⟪u, ·⟫` is maximal. -/
def ex (Y : Finset E3) (u : E3) : Finset E3 := Y.filter (fun y => ∀ z ∈ Y, ⟪u, z⟫ ≤ ⟪u, y⟫)

/-- `Z` is an exposed subset of `Y`: it is cut out by some (possibly zero) linear functional. -/
def IsExp (Y Z : Finset E3) : Prop := ∃ u : E3, Z = ex Y u

lemma mem_ex {Y : Finset E3} {u y : E3} : y ∈ ex Y u ↔ y ∈ Y ∧ ∀ z ∈ Y, ⟪u, z⟫ ≤ ⟪u, y⟫ := by
  simp [ex]

lemma ex_subset (Y : Finset E3) (u : E3) : ex Y u ⊆ Y := filter_subset _ _

lemma ex_nonempty {Y : Finset E3} (hY : Y.Nonempty) (u : E3) : (ex Y u).Nonempty := by
  obtain ⟨y, hy, hmax⟩ := Y.exists_max_image (fun z => ⟪u, z⟫) hY
  exact ⟨y, mem_ex.2 ⟨hy, hmax⟩⟩

namespace CodexW11429

lemma perturb (Y : Finset E3) (u w : E3) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ Y, ∀ z ∈ Y, ⟪u, y⟫ < ⟪u, z⟫ →
      ⟪u, y⟫ + ε * ⟪w, y⟫ < ⟪u, z⟫ + ε * ⟪w, z⟫ := by
  have he : ∀ᶠ ε : ℝ in nhds 0, ∀ y ∈ Y, ∀ z ∈ Y,
      ⟪u, y⟫ < ⟪u, z⟫ →
        ⟪u, y⟫ + ε * ⟪w, y⟫ < ⟪u, z⟫ + ε * ⟪w, z⟫ := by
    apply (Filter.eventually_all_finset Y).2
    intro y hy
    apply (Filter.eventually_all_finset Y).2
    intro z hz
    by_cases h : ⟪u, y⟫ < ⟪u, z⟫
    · have hc : ContinuousAt (fun ε : ℝ => ⟪u, y⟫ + ε * ⟪w, y⟫) 0 := by
        fun_prop
      have hd : ContinuousAt (fun ε : ℝ => ⟪u, z⟫ + ε * ⟪w, z⟫) 0 := by
        fun_prop
      exact (hc.eventually_lt hd (by simpa using h)).mono (fun ε hε _ => hε)
    · exact Filter.Eventually.of_forall (fun ε h' => (h h').elim)
  have he' : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), ∀ y ∈ Y, ∀ z ∈ Y,
      ⟪u, y⟫ < ⟪u, z⟫ →
        ⟪u, y⟫ + ε * ⟪w, y⟫ < ⟪u, z⟫ + ε * ⟪w, z⟫ :=
    he.filter_mono nhdsWithin_le_nhds
  have hp : ∀ᶠ ε : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < ε :=
    self_mem_nhdsWithin
  exact (hp.and he').exists

end CodexW11429

/-- Faces of faces are faces: an exposed subset of an exposed subset of `Y` is exposed in `Y`. -/
lemma IsExp.trans {Y Z W : Finset E3} (h1 : IsExp Y Z) (h2 : IsExp Z W) : IsExp Y W := by
  rcases h1 with ⟨u, rfl⟩
  rcases h2 with ⟨w, rfl⟩
  obtain ⟨ε, hε, hp⟩ := CodexW11429.perturb Y u w
  have hgap : ∀ b ∈ Y, b ∉ ex Y u → ∀ a ∈ ex Y u, ⟪u, b⟫ < ⟪u, a⟫ := by
    intro b hb hbn a ha
    obtain ⟨haY, ham⟩ := mem_ex.mp ha
    by_contra hn
    have hab : ⟪u, a⟫ ≤ ⟪u, b⟫ := le_of_not_gt hn
    apply hbn
    exact mem_ex.mpr ⟨hb, fun c hc => (ham c hc).trans hab⟩
  refine ⟨u + ε • w, ?_⟩
  ext a
  constructor
  · intro ha
    obtain ⟨hau, haw⟩ := mem_ex.mp ha
    obtain ⟨haY, ham⟩ := mem_ex.mp hau
    apply mem_ex.mpr
    refine ⟨haY, ?_⟩
    intro b hb
    simp only [inner_add_left, inner_smul_left, conj_trivial]
    by_cases hbu : b ∈ ex Y u
    · have hu := ham b hb
      have hw := mul_le_mul_of_nonneg_left (haw b hbu) hε.le
      linarith
    · exact (hp b hb a haY (hgap b hb hbu a hau)).le
  · intro ha
    obtain ⟨haY, ham⟩ := mem_ex.mp ha
    have hau : a ∈ ex Y u := by
      by_contra hnot
      obtain ⟨b, hb⟩ := ex_nonempty ⟨a, haY⟩ u
      have hlt := hp a haY b (ex_subset Y u hb) (hgap a haY hnot b hb)
      have hle := ham b (ex_subset Y u hb)
      simp only [inner_add_left, inner_smul_left, conj_trivial] at hle
      linarith
    apply mem_ex.mpr
    refine ⟨hau, ?_⟩
    intro b hb
    have hau' := mem_ex.mp hau
    have hbu' := mem_ex.mp hb
    have hu : ⟪u, a⟫ = ⟪u, b⟫ :=
      le_antisymm (hbu'.2 a haY) (hau'.2 b hbu'.1)
    have hle := ham b hbu'.1
    simp only [inner_add_left, inner_smul_left, conj_trivial] at hle
    rw [hu] at hle
    nlinarith

/-- If the face of `Y` exposed by `u` is nonempty and lies in `Z ⊆ Y`, then `u` exposes the same face of `Z`. -/
lemma ex_of_subset {Y Z : Finset E3} {u : E3} (hZ : Z ⊆ Y) (h : ex Y u ⊆ Z)
    (hne : (ex Y u).Nonempty) : ex Z u = ex Y u := by
  obtain ⟨y0, hy0⟩ := hne
  have hy0' := mem_ex.1 hy0
  ext x
  constructor
  · intro hx
    obtain ⟨hxZ, hxmax⟩ := mem_ex.1 hx
    refine mem_ex.2 ⟨hZ hxZ, fun z hz => ?_⟩
    exact le_trans (hy0'.2 z hz) (hxmax y0 (h hy0))
  · intro hx
    obtain ⟨hxY, hxmax⟩ := mem_ex.1 hx
    exact mem_ex.2 ⟨h hx, fun z hz => hxmax z (hZ hz)⟩

/-- A generic direction: for finitely many nonzero vectors there is `c` with all `⟪c, d⟫ ≠ 0`. -/
lemma exists_generic (D : Finset E3) (h0 : (0 : E3) ∉ D) : ∃ c : E3, ∀ d ∈ D, ⟪c, d⟫ ≠ 0 := by
  let p : E3 → Polynomial ℝ := fun d =>
    Polynomial.C (d 0) + Polynomial.C (d 1) * Polynomial.X +
      Polynomial.C (d 2) * Polynomial.X ^ 2
  have hp : ∀ d ∈ D, p d ≠ 0 := by
    intro d hd hz
    have hzero := congrArg (Polynomial.eval (0 : ℝ)) hz
    have hone := congrArg (Polynomial.eval (1 : ℝ)) hz
    have hneg := congrArg (Polynomial.eval (-1 : ℝ)) hz
    simp [p] at hzero hone hneg
    have heq : d = 0 := by
      ext i
      fin_cases i
      · change d 0 = 0
        exact hzero
      · change d 1 = 0
        linarith
      · change d 2 = 0
        linarith
    exact h0 (heq ▸ hd)
  let bad : Finset ℝ := D.biUnion (fun d => (p d).roots.toFinset)
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad
  refine ⟨WithLp.toLp 2 ![1, t, t ^ 2], ?_⟩
  intro d hd hz
  apply ht
  apply Finset.mem_biUnion.mpr
  refine ⟨d, hd, ?_⟩
  apply Multiset.mem_toFinset.mpr
  apply (Polynomial.mem_roots (hp d hd)).mpr
  change (p d).eval t = 0
  rw [inner3] at hz
  simp at hz
  simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow]
  nlinarith [hz]

/-- Every nonempty finite set has an exposed point at which a given functional is maximal. -/
lemma exists_vert_max {Y : Finset E3} (hY : Y.Nonempty) (c : E3) :
    ∃ y ∈ Y, IsExp Y {y} ∧ ∀ z ∈ Y, ⟪c, z⟫ ≤ ⟪c, y⟫ := by
  let D := ((Y.product Y).filter (fun p => p.1 ≠ p.2)).image
    (fun p => p.1 - p.2)
  have hD : (0 : E3) ∉ D := by
    intro h
    obtain ⟨p, hp, he⟩ := Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hp).2 (sub_eq_zero.mp he)
  obtain ⟨g, hg⟩ := exists_generic D hD
  have hinj : ∀ a ∈ Y, ∀ b ∈ Y, ⟪g, a⟫ = ⟪g, b⟫ → a = b := by
    intro a ha b hb he
    by_contra hab
    have hd : a - b ∈ D := by
      apply Finset.mem_image.mpr
      exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩, rfl⟩
    apply hg (a - b) hd
    rw [inner_sub_right, he, sub_self]
  obtain ⟨y, hy⟩ := ex_nonempty (ex_nonempty hY c) g
  have hyF := (mem_ex.mp hy).1
  have hyY := (mem_ex.mp hyF).1
  have hs : ({y} : Finset E3) = ex (ex Y c) g := by
    apply Finset.ext
    intro z
    constructor
    · intro hz
      have hz' : z = y := Finset.mem_singleton.mp hz
      simpa [hz'] using hy
    · intro hz
      apply Finset.mem_singleton.mpr
      apply hinj z ((mem_ex.mp (mem_ex.mp hz).1).1) y hyY
      exact le_antisymm ((mem_ex.mp hy).2 z (mem_ex.mp hz).1)
        ((mem_ex.mp hz).2 y hyF)
  exact ⟨y, hyY, IsExp.trans ⟨c, rfl⟩ ⟨g, hs⟩, (mem_ex.mp hyF).2⟩

/-! ## Part 2. Planar finite sets: polygons -/

/-- `Y` lies in a plane with normal `n` and is not contained in a line. -/
structure Planar (Y : Finset E3) (n : E3) : Prop where
  ne : n ≠ 0
  flat : ∀ y ∈ Y, ∀ z ∈ Y, ⟪n, y - z⟫ = 0
  wide : ∃ a ∈ Y, ∃ b ∈ Y, ∃ c ∈ Y, det3 n (b - a) (c - a) ≠ 0

/-- The vertices (exposed points) of a finite set. -/
def pverts (Y : Finset E3) : Finset E3 := Y.filter (fun y => IsExp Y {y})

/-- The edges of a planar finite set: its exposed subsets with at least two points, other than itself. -/
def pedges (Y : Finset E3) : Finset (Finset E3) :=
  Y.powerset.filter (fun Z => IsExp Y Z ∧ 2 ≤ Z.card ∧ Z ≠ Y)

namespace CodexW38351

lemma cross_dot (n w d : E3) :
    ⟪cross n w, cross n d⟫ = ⟪n, n⟫ * ⟪w, d⟫ - ⟪n, w⟫ * ⟪n, d⟫ := by
  simp only [inner3]
  simp [cross]
  <;> ring

lemma zero_of_three {n w d : E3} (ht : cross n w ≠ 0)
    (hn : ⟪n, d⟫ = 0) (hw : ⟪w, d⟫ = 0) (hd : ⟪cross n w, d⟫ = 0) : d = 0 := by
  have h := congrArg (fun x : E3 => ⟪d, x⟫) (cramer n w (cross n w) d)
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right, inner_zero_right] at h
  have hn' : ⟪d, n⟫ = 0 := (real_inner_comm _ _).trans hn
  have hw' : ⟪d, w⟫ = 0 := (real_inner_comm _ _).trans hw
  have hd' : ⟪d, cross n w⟫ = 0 := (real_inner_comm _ _).trans hd
  rw [hn', hw', hd', ← inner_cross n w (cross n w)] at h
  have hp := real_inner_self_pos.mpr ht
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  nlinarith

lemma strict_at {Y : Finset E3} {z : E3} (hz : IsExp Y {z}) :
    ∃ u : E3, ∀ y ∈ Y, y ≠ z → ⟪u, y⟫ < ⟪u, z⟫ := by
  obtain ⟨u, hu⟩ := hz
  have hz' : z ∈ ex Y u := by rw [← hu]; simp
  obtain ⟨hzY, hmax⟩ := mem_ex.mp hz'
  refine ⟨u, ?_⟩
  intro y hy hne
  apply lt_of_le_of_ne (hmax y hy)
  intro he
  have hy' : y ∈ ex Y u := mem_ex.mpr ⟨hy, fun v hv => by rw [he]; exact hmax v hv⟩
  rw [← hu, Finset.mem_singleton] at hy'
  exact hne hy'

lemma segment_vertex {Y : Finset E3} {a b z : E3}
    (ha : a ∈ Y) (hb : b ∈ Y) (hz : IsExp Y {z})
    (hseg : z ∈ segment ℝ a b) : z = a ∨ z = b := by
  by_contra h
  push Not at h
  obtain ⟨u, hu⟩ := CodexW38351.strict_at hz
  have h1 := hu a ha (Ne.symm h.1)
  have h2 := hu b hb (Ne.symm h.2)
  obtain ⟨α, β, hα, hβ, hab, he⟩ := hseg
  have hh := congrArg (fun x : E3 => ⟪u, x⟫) he
  simp only [inner_add_right, real_inner_smul_right] at hh
  have hsum : α * ⟪u, z⟫ + β * ⟪u, z⟫ = ⟪u, z⟫ := by
    rw [← add_mul, hab, one_mul]
  have hα' := mul_nonneg hα (le_of_lt (sub_pos.mpr h1))
  have hβ' := mul_nonneg hβ (le_of_lt (sub_pos.mpr h2))
  rcases eq_or_lt_of_le hα with hzero | hpos
  · have hβpos : 0 < β := by linarith
    have := mul_pos hβpos (sub_pos.mpr h2)
    nlinarith
  · have := mul_pos hpos (sub_pos.mpr h1)
    nlinarith

end CodexW38351

/-- Every edge of a planar set contains exactly two vertices and lies on the segment between them. -/
theorem Planar.edge_ends {Y : Finset E3} {n : E3} (hY : Planar Y n) {Z : Finset E3}
    (hZ : Z ∈ pedges Y) :
    ∃ a b : E3, a ≠ b ∧ Z.filter (fun z => z ∈ pverts Y) = {a, b} ∧
      ∀ z ∈ Z, z ∈ segment ℝ a b := by
  obtain ⟨hsub, hExp, hcard, hproper⟩ := Finset.mem_filter.mp hZ
  have hZY : Z ⊆ Y := Finset.mem_powerset.mp hsub
  obtain ⟨w, hw⟩ := hExp
  have hmax (z : E3) (hz : z ∈ Z) : ∀ y ∈ Y, ⟪w, y⟫ ≤ ⟪w, z⟫ := by
    exact (mem_ex.mp (hw ▸ hz)).2
  let t := cross n w
  have ht : cross n w ≠ 0 := by
    intro ht0
    apply hproper
    apply Finset.Subset.antisymm hZY
    intro y hy
    rw [hw]
    refine mem_ex.mpr ⟨hy, ?_⟩
    intro z hz
    have hh := CodexW38351.cross_dot n w (z - y)
    rw [ht0, inner_zero_left, hY.flat z hz y hy, mul_zero, sub_zero] at hh
    have hnpos := real_inner_self_pos.mpr hY.ne
    have he : ⟪w, z - y⟫ = 0 := (mul_eq_zero.mp hh.symm).resolve_left (ne_of_gt hnpos)
    rw [inner_sub_right] at he
    linarith
  have hne : Z.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha, haex, hamin⟩ := exists_vert_max hne (-t)
  obtain ⟨b, hb, hbex, hbmax⟩ := exists_vert_max hne t
  have hamin' : ∀ z ∈ Z, ⟪t, a⟫ ≤ ⟪t, z⟫ := by
    intro z hz
    have hh := hamin z hz
    simpa only [inner_neg_left, neg_le_neg_iff] using hh
  have hwa (z : E3) (hz : z ∈ Z) : ⟪w, z⟫ = ⟪w, a⟫ :=
    le_antisymm (hmax a ha z (hZY hz)) (hmax z hz a (hZY ha))
  have hna (z : E3) (hz : z ∈ Z) : ⟪n, z⟫ = ⟪n, a⟫ := by
    have hh := hY.flat z (hZY hz) a (hZY ha)
    simpa only [inner_sub_right, sub_eq_zero] using hh
  have hu (x y : E3) (hn : ⟪n, x⟫ = ⟪n, y⟫)
      (hw' : ⟪w, x⟫ = ⟪w, y⟫) (ht' : ⟪t, x⟫ = ⟪t, y⟫) : x = y := by
    apply sub_eq_zero.mp
    apply CodexW38351.zero_of_three ht
    · simpa only [inner_sub_right, sub_eq_zero] using hn
    · simpa only [inner_sub_right, sub_eq_zero] using hw'
    · simpa only [inner_sub_right, sub_eq_zero] using ht'
  have hab : a ≠ b := by
    intro he
    have hsingle : Z ⊆ {a} := by
      intro z hz
      apply Finset.mem_singleton.mpr
      apply hu z a (hna z hz) (hwa z hz)
      apply le_antisymm
      · simpa only [← he] using hbmax z hz
      · exact hamin' z hz
    have hh := Finset.card_le_card hsingle
    simp only [Finset.card_singleton] at hh
    omega
  have hlt : ⟪t, a⟫ < ⟪t, b⟫ := by
    apply lt_of_le_of_ne (hamin' b hb)
    intro he
    exact hab (hu a b (hna b hb).symm (hwa b hb).symm he)
  have hseg (z : E3) (hz : z ∈ Z) : z ∈ segment ℝ a b := by
    let θ : ℝ := (⟪t, z⟫ - ⟪t, a⟫) / (⟪t, b⟫ - ⟪t, a⟫)
    have hden : 0 < ⟪t, b⟫ - ⟪t, a⟫ := sub_pos.mpr hlt
    have hθ : 0 ≤ θ := div_nonneg (sub_nonneg.mpr (hamin' z hz)) hden.le
    have hθle : θ ≤ 1 := (div_le_one hden).mpr (by linarith [hbmax z hz])
    refine ⟨1 - θ, θ, by linarith, hθ, by ring, ?_⟩
    apply hu
    · simp only [inner_add_right, real_inner_smul_right]
      rw [hna b hb, hna z hz]
      ring
    · simp only [inner_add_right, real_inner_smul_right]
      rw [hwa b hb, hwa z hz]
      ring
    · simp only [inner_add_right, real_inner_smul_right]
      have hh : θ * (⟪t, b⟫ - ⟪t, a⟫) = ⟪t, z⟫ - ⟪t, a⟫ :=
        div_mul_cancel₀ _ (ne_of_gt hden)
      nlinarith
  have hav : a ∈ pverts Y := Finset.mem_filter.mpr ⟨hZY ha, IsExp.trans ⟨w, hw⟩ haex⟩
  have hbv : b ∈ pverts Y := Finset.mem_filter.mpr ⟨hZY hb, IsExp.trans ⟨w, hw⟩ hbex⟩
  refine ⟨a, b, hab, ?_, hseg⟩
  ext z
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hz, hzv⟩
    exact CodexW38351.segment_vertex (hZY ha) (hZY hb) (Finset.mem_filter.mp hzv).2 (hseg z hz)
  · rintro (rfl | rfl)
    · exact ⟨ha, hav⟩
    · exact ⟨hb, hbv⟩

namespace CodexW55258

lemma flip (n a b : E3) : det3 n a b = -det3 n b a := by
  unfold det3
  ring

lemma same (n a : E3) : det3 n a a = 0 := by
  unfold det3
  ring

lemma weight {n d e f u : E3} (hn : n ≠ 0) (hd : ⟪n, d⟫ = 0)
    (he : ⟪n, e⟫ = 0) (hf : ⟪n, f⟫ = 0) :
    det3 n e f * ⟪u, d⟫ = det3 n d f * ⟪u, e⟫ - det3 n d e * ⟪u, f⟫ := by
  have h := congrArg (fun v : E3 => ⟪u, v⟫) (coplanar_relation hn hd he hf)
  simp only [inner_add_right, real_inner_smul_right, inner_zero_right] at h
  rw [flip n f d] at h
  linarith

lemma order {n d e f u : E3} (hn : n ≠ 0) (hd : ⟪n, d⟫ = 0)
    (he : ⟪n, e⟫ = 0) (hf : ⟪n, f⟫ = 0) (hdu : 0 < ⟪u, d⟫)
    (heu : 0 < ⟪u, e⟫) (hfu : 0 < ⟪u, f⟫) :
    0 ≤ det3 n e f ↔ det3 n d e / ⟪u, e⟫ ≤ det3 n d f / ⟪u, f⟫ := by
  rw [div_le_div_iff₀ heu hfu]
  have h := weight (u := u) hn hd he hf
  constructor
  · intro hle
    nlinarith [mul_nonneg hle hdu.le]
  · intro hle
    nlinarith

lemma rays {Y : Finset E3} {n y u : E3} (hY : Planar Y n) (hy : y ∈ Y)
    (hu : ∀ z ∈ Y, z ≠ y → 0 < ⟪u, z - y⟫) :
    ∃ a ∈ Y, ∃ b ∈ Y, a ≠ y ∧ b ≠ y ∧ 0 < det3 n (a - y) (b - y) ∧
      (∀ z ∈ Y, 0 ≤ det3 n (a - y) (z - y)) ∧
      (∀ z ∈ Y, 0 ≤ det3 n (z - y) (b - y)) := by
  have hS : (Y.erase y).Nonempty := by
    by_contra h
    have hall : ∀ z ∈ Y, z = y := by
      intro z hz
      by_contra hzy
      exact h ⟨z, Finset.mem_erase.mpr ⟨hzy, hz⟩⟩
    obtain ⟨a, ha, b, hb, c, hc, hw⟩ := hY.wide
    rw [hall a ha, hall b hb, hall c hc] at hw
    simp [det3] at hw
  obtain ⟨d, hd⟩ := hS
  have hdY := (Finset.mem_erase.mp hd).2
  have hdy := (Finset.mem_erase.mp hd).1
  let s : E3 → ℝ := fun z => det3 n (d - y) (z - y) / ⟪u, z - y⟫
  obtain ⟨a, ha, hmin⟩ := (Y.erase y).exists_min_image s ⟨d, hd⟩
  obtain ⟨b, hb, hmax⟩ := (Y.erase y).exists_max_image s ⟨d, hd⟩
  have haY := (Finset.mem_erase.mp ha).2
  have hay := (Finset.mem_erase.mp ha).1
  have hbY := (Finset.mem_erase.mp hb).2
  have hby := (Finset.mem_erase.mp hb).1
  have hleft : ∀ z ∈ Y, 0 ≤ det3 n (a - y) (z - y) := by
    intro z hz
    by_cases hzy : z = y
    · subst z
      simp [det3]
    · exact (order hY.ne (hY.flat d hdY y hy) (hY.flat a haY y hy)
        (hY.flat z hz y hy) (hu d hdY hdy) (hu a haY hay) (hu z hz hzy)).mpr
          (hmin z (Finset.mem_erase.mpr ⟨hzy, hz⟩))
  have hright : ∀ z ∈ Y, 0 ≤ det3 n (z - y) (b - y) := by
    intro z hz
    by_cases hzy : z = y
    · subst z
      simp [det3]
    · exact (order hY.ne (hY.flat d hdY y hy) (hY.flat z hz y hy)
        (hY.flat b hbY y hy) (hu d hdY hdy) (hu z hz hzy) (hu b hbY hby)).mpr
          (hmax z (Finset.mem_erase.mpr ⟨hzy, hz⟩))
  refine ⟨a, haY, b, hbY, hay, hby, ?_, hleft, hright⟩
  have hab := hleft b hbY
  apply lt_of_le_of_ne hab
  intro heq
  have hab0 : det3 n (a - y) (b - y) = 0 := heq.symm
  have haz : ∀ z ∈ Y, det3 n (a - y) (z - y) = 0 := by
    intro z hz
    have hw := weight (u := u) hY.ne (hY.flat a haY y hy)
      (hY.flat z hz y hy) (hY.flat b hbY y hy)
    rw [hab0] at hw
    have h1 := hleft z hz
    have h2 := hright z hz
    have h3 := hu a haY hay
    have h4 := hu b hbY hby
    nlinarith [mul_nonneg h2 h3.le]
  have hall : ∀ z ∈ Y, ∀ w ∈ Y, det3 n (z - y) (w - y) = 0 := by
    intro z hz w hw
    have he := weight (u := u) hY.ne (hY.flat a haY y hy)
      (hY.flat z hz y hy) (hY.flat w hw y hy)
    rw [haz z hz, haz w hw] at he
    have hp := hu a haY hay
    nlinarith
  obtain ⟨p, hp, q, hq, r, hr, hw⟩ := hY.wide
  apply hw
  have hid : det3 n (q - p) (r - p) = det3 n (q - y) (r - y) -
      det3 n (q - y) (p - y) - det3 n (p - y) (r - y) := by
    simp only [det3, PiLp.sub_apply]
    ring
  rw [hid, hall q hq r hr, hall q hq p hp, hall p hp r hr]
  ring

lemma split {n a b x : E3} (hn : n ≠ 0) (ha : ⟪n, a⟫ = 0)
    (hb : ⟪n, b⟫ = 0) (hx : ⟪n, x⟫ = 0) (hab : det3 n a b ≠ 0) :
    x = (det3 n x b / det3 n a b) • a + (det3 n a x / det3 n a b) • b := by
  have h := coplanar_relation hn ha hb hx
  rw [flip n b x, flip n x a] at h
  ext i
  have hi := congrArg (fun v : E3 => v i) h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at hi ⊢
  field_simp
  nlinarith

lemma cone {n a b x : E3} (hn : n ≠ 0) (ha : ⟪n, a⟫ = 0)
    (hb : ⟪n, b⟫ = 0) (hx : ⟪n, x⟫ = 0) (hab : 0 < det3 n a b)
    (hax : 0 ≤ det3 n a x) (hxb : 0 ≤ det3 n x b) :
    ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ x = α • a + β • b := by
  exact ⟨_, _, div_nonneg hxb hab.le, div_nonneg hax hab.le,
    split hn ha hb hx hab.ne'⟩

lemma exposed {Y : Finset E3} {y w : E3} (hy : y ∈ Y)
    (hw : ∀ z ∈ Y, ⟪w, z - y⟫ ≤ 0) {z : E3} :
    z ∈ ex Y w ↔ z ∈ Y ∧ ⟪w, z - y⟫ = 0 := by
  rw [mem_ex]
  simp only [inner_sub_right] at hw ⊢
  constructor
  · rintro ⟨hz, hmax⟩
    exact ⟨hz, by have h := hmax y hy; have h' := hw z hz; linarith⟩
  · rintro ⟨hz, he⟩
    exact ⟨hz, fun q hq => by have h := hw q hq; linarith⟩

lemma edge_mem {Y Z : Finset E3} (hZ : Z ∈ pedges Y) :
    Z ⊆ Y ∧ IsExp Y Z ∧ 2 ≤ Z.card ∧ Z ≠ Y := by
  simpa only [pedges, Finset.mem_filter, Finset.mem_powerset] using hZ

lemma two {Z : Finset E3} {y a : E3} (hy : y ∈ Z) (ha : a ∈ Z) (hne : a ≠ y) :
    2 ≤ Z.card := by
  have hsub : {a, y} ⊆ Z := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact ha
    · exact hy
  have h := Finset.card_le_card hsub
  simpa [hne] using h

lemma ray_left {n a b x : E3} (hn : n ≠ 0) (ha : ⟪n, a⟫ = 0)
    (hb : ⟪n, b⟫ = 0) (hx : ⟪n, x⟫ = 0) (hab : 0 < det3 n a b)
    (hax : det3 n a x = 0) (hxb : 0 ≤ det3 n x b) (hx0 : x ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ x = t • a := by
  have he := split hn ha hb hx hab.ne'
  rw [hax, zero_div, zero_smul, add_zero] at he
  refine ⟨_, ?_, he⟩
  have ht := div_nonneg hxb hab.le
  apply lt_of_le_of_ne ht
  intro hzero
  apply hx0
  rw [← hzero, zero_smul] at he
  exact he

lemma ray_right {n a b x : E3} (hn : n ≠ 0) (ha : ⟪n, a⟫ = 0)
    (hb : ⟪n, b⟫ = 0) (hx : ⟪n, x⟫ = 0) (hab : 0 < det3 n a b)
    (hax : 0 ≤ det3 n a x) (hxb : det3 n x b = 0) (hx0 : x ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ x = t • b := by
  have he := split hn ha hb hx hab.ne'
  rw [hxb, zero_div, zero_smul, zero_add] at he
  refine ⟨_, ?_, he⟩
  have ht := div_nonneg hax hab.le
  apply lt_of_le_of_ne ht
  intro hzero
  apply hx0
  rw [← hzero, zero_smul] at he
  exact he

lemma zero_left {n a b x w : E3} (hn : n ≠ 0) (ha : ⟪n, a⟫ = 0)
    (hb : ⟪n, b⟫ = 0) (hx : ⟪n, x⟫ = 0) (hab : det3 n a b ≠ 0)
    (hwa : ⟪w, a⟫ = 0) (hwb : ⟪w, b⟫ ≠ 0) :
    ⟪w, x⟫ = 0 ↔ det3 n a x = 0 := by
  have h := weight (u := w) hn ha hb hx
  rw [hwa] at h
  constructor
  · intro he
    have hp : det3 n a x * ⟪w, b⟫ = 0 := by rw [he] at h; linarith
    exact (mul_eq_zero.mp hp).resolve_right hwb
  · intro he
    have hp : det3 n a b * ⟪w, x⟫ = 0 := by rw [he] at h; linarith
    exact (mul_eq_zero.mp hp).resolve_left hab

lemma zero_right {n a b x w : E3} (hn : n ≠ 0) (ha : ⟪n, a⟫ = 0)
    (hb : ⟪n, b⟫ = 0) (hx : ⟪n, x⟫ = 0) (hab : det3 n a b ≠ 0)
    (hwa : ⟪w, a⟫ ≠ 0) (hwb : ⟪w, b⟫ = 0) :
    ⟪w, x⟫ = 0 ↔ det3 n x b = 0 := by
  have h := weight (u := w) hn ha hx hb
  rw [hwb] at h
  constructor
  · intro he
    have hp : det3 n x b * ⟪w, a⟫ = 0 := by rw [he] at h; linarith
    exact (mul_eq_zero.mp hp).resolve_right hwa
  · intro he
    have hp : det3 n a b * ⟪w, x⟫ = 0 := by rw [he] at h; linarith
    exact (mul_eq_zero.mp hp).resolve_left hab

end CodexW55258

/-- The two edges at a vertex `y` of a planar set: they are distinct, every edge through `y` is one of them, and
the set lies in the angle at `y` spanned by them. -/
theorem Planar.vert_structure {Y : Finset E3} {n : E3} (hY : Planar Y n) {y : E3}
    (hy : y ∈ pverts Y) :
    ∃ Z₁ ∈ pedges Y, ∃ Z₂ ∈ pedges Y, Z₁ ≠ Z₂ ∧ y ∈ Z₁ ∧ y ∈ Z₂ ∧
      (∀ Z ∈ pedges Y, y ∈ Z → Z = Z₁ ∨ Z = Z₂) ∧
      (∀ a₁ ∈ Z₁, ∀ a₂ ∈ Z₂, a₁ ≠ y → a₂ ≠ y → ∀ z ∈ Y,
        ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ z - y = α • (a₁ - y) + β • (a₂ - y)) := by
  obtain ⟨hyY, v, hv⟩ := Finset.mem_filter.mp hy
  have hyv : y ∈ ex Y v := by rw [← hv]; simp
  have hmax := (mem_ex.mp hyv).2
  have hu : ∀ z ∈ Y, z ≠ y → 0 < ⟪-v, z - y⟫ := by
    intro z hz hzy
    have hle := hmax z hz
    have hne : ⟪v, z⟫ ≠ ⟪v, y⟫ := by
      intro he
      have hzv : z ∈ ex Y v := mem_ex.mpr ⟨hz, fun q hq => by rw [he]; exact hmax q hq⟩
      rw [← hv] at hzv
      exact hzy (Finset.mem_singleton.mp hzv)
    have hlt := lt_of_le_of_ne hle hne
    simp only [inner_neg_left, inner_sub_right]
    linarith
  obtain ⟨a, ha, b, hb, hay, hby, hab, hleft, hright⟩ :=
    CodexW55258.rays hY hyY hu
  have hna := hY.flat a ha y hyY
  have hnb := hY.flat b hb y hyY
  have hcone : ∀ z ∈ Y, ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧
      z - y = α • (a - y) + β • (b - y) := by
    intro z hz
    exact CodexW55258.cone hY.ne hna hnb (hY.flat z hz y hyY) hab
      (hleft z hz) (hright z hz)
  let Z₁ := ex Y (-cross n (a - y))
  let Z₂ := ex Y (cross n (b - y))
  have hw1 : ∀ z ∈ Y, ⟪-cross n (a - y), z - y⟫ ≤ 0 := by
    intro z hz
    rw [inner_neg_left, inner_cross]
    linarith [hleft z hz]
  have hw2 : ∀ z ∈ Y, ⟪cross n (b - y), z - y⟫ ≤ 0 := by
    intro z hz
    rw [inner_cross, CodexW55258.flip n (b - y) (z - y)]
    linarith [hright z hz]
  have hc1 (z : E3) : z ∈ Z₁ ↔ z ∈ Y ∧ det3 n (a - y) (z - y) = 0 := by
    change z ∈ ex Y (-cross n (a - y)) ↔ _
    rw [CodexW55258.exposed hyY hw1]
    simp only [inner_neg_left, inner_cross, neg_eq_zero]
  have hc2 (z : E3) : z ∈ Z₂ ↔ z ∈ Y ∧ det3 n (z - y) (b - y) = 0 := by
    change z ∈ ex Y (cross n (b - y)) ↔ _
    rw [CodexW55258.exposed hyY hw2, inner_cross, CodexW55258.flip n (b - y) (z - y)]
    simp only [neg_eq_zero]
  have hy1 : y ∈ Z₁ := (hc1 y).mpr ⟨hyY, by simp [det3]⟩
  have hy2 : y ∈ Z₂ := (hc2 y).mpr ⟨hyY, by simp [det3]⟩
  have ha1 : a ∈ Z₁ := (hc1 a).mpr ⟨ha, CodexW55258.same _ _⟩
  have hb2 : b ∈ Z₂ := (hc2 b).mpr ⟨hb, CodexW55258.same _ _⟩
  have hb1 : b ∉ Z₁ := fun h => hab.ne' ((hc1 b).mp h).2
  have ha2 : a ∉ Z₂ := fun h => hab.ne' ((hc2 a).mp h).2
  have h1 : Z₁ ∈ pedges Y := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (ex_subset _ _), ⟨_, rfl⟩,
      CodexW55258.two hy1 ha1 hay, ?_⟩
    intro he
    exact hb1 (he.symm ▸ hb)
  have h2 : Z₂ ∈ pedges Y := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr (ex_subset _ _), ⟨_, rfl⟩,
      CodexW55258.two hy2 hb2 hby, ?_⟩
    intro he
    exact ha2 (he.symm ▸ ha)
  refine ⟨Z₁, h1, Z₂, h2, ?_, hy1, hy2, ?_, ?_⟩
  · intro he
    exact hb1 (he.symm ▸ hb2)
  · intro Z hZ hyZ
    obtain ⟨hsub, ⟨w, hw⟩, hcard, hproper⟩ := CodexW55258.edge_mem hZ
    have hyw : y ∈ ex Y w := hw ▸ hyZ
    have hwle : ∀ z ∈ Y, ⟪w, z - y⟫ ≤ 0 := by
      intro z hz
      have h := (mem_ex.mp hyw).2 z hz
      rw [inner_sub_right]
      linarith
    have hwa := hwle a ha
    have hwb := hwle b hb
    have hnotboth : ¬ (⟪w, a - y⟫ = 0 ∧ ⟪w, b - y⟫ = 0) := by
      rintro ⟨hza, hzb⟩
      apply hproper
      apply Finset.Subset.antisymm hsub
      intro z hz
      rw [hw, CodexW55258.exposed hyY hwle]
      refine ⟨hz, ?_⟩
      obtain ⟨α, β, hα, hβ, he⟩ := hcone z hz
      rw [he, inner_add_right, real_inner_smul_right, real_inner_smul_right, hza, hzb]
      ring
    have hone : ⟪w, a - y⟫ = 0 ∨ ⟪w, b - y⟫ = 0 := by
      obtain ⟨z, hz, hzy⟩ := Finset.exists_mem_ne (by omega : 1 < Z.card) y
      have hzY := hsub hz
      have hzw : ⟪w, z - y⟫ = 0 :=
        ((CodexW55258.exposed hyY hwle).mp (hw ▸ hz)).2
      obtain ⟨α, β, hα, hβ, he⟩ := hcone z hzY
      have hew := congrArg (fun x : E3 => ⟪w, x⟫) he
      simp only [inner_add_right, real_inner_smul_right, hzw] at hew
      by_contra h
      push Not at h
      have hwa' : ⟪w, a - y⟫ < 0 := lt_of_le_of_ne hwa h.1
      have hwb' : ⟪w, b - y⟫ < 0 := lt_of_le_of_ne hwb h.2
      have hα0 : α = 0 := by
        have ht := mul_nonpos_of_nonneg_of_nonpos hβ hwb
        nlinarith
      have hβ0 : β = 0 := by
        have ht := mul_nonpos_of_nonneg_of_nonpos hα hwa
        nlinarith
      rw [hα0, hβ0, zero_smul, zero_smul, zero_add] at he
      exact hzy (sub_eq_zero.mp he)
    rcases hone with hza | hzb
    · left
      have hzb : ⟪w, b - y⟫ ≠ 0 := fun h => hnotboth ⟨hza, h⟩
      ext z
      rw [hw, CodexW55258.exposed hyY hwle, hc1]
      constructor
      · rintro ⟨hz, he⟩
        exact ⟨hz, (CodexW55258.zero_left hY.ne hna hnb
          (hY.flat z hz y hyY) hab.ne' hza hzb).mp he⟩
      · rintro ⟨hz, he⟩
        exact ⟨hz, (CodexW55258.zero_left hY.ne hna hnb
          (hY.flat z hz y hyY) hab.ne' hza hzb).mpr he⟩
    · right
      have hza : ⟪w, a - y⟫ ≠ 0 := fun h => hnotboth ⟨h, hzb⟩
      ext z
      rw [hw, CodexW55258.exposed hyY hwle, hc2]
      constructor
      · rintro ⟨hz, he⟩
        exact ⟨hz, (CodexW55258.zero_right hY.ne hna hnb
          (hY.flat z hz y hyY) hab.ne' hza hzb).mp he⟩
      · rintro ⟨hz, he⟩
        exact ⟨hz, (CodexW55258.zero_right hY.ne hna hnb
          (hY.flat z hz y hyY) hab.ne' hza hzb).mpr he⟩
  · intro a₁ ha₁ a₂ ha₂ ha₁y ha₂y z hz
    obtain ⟨ha₁Y, ha₁zero⟩ := (hc1 a₁).mp ha₁
    obtain ⟨ha₂Y, ha₂zero⟩ := (hc2 a₂).mp ha₂
    obtain ⟨t, ht, het⟩ := CodexW55258.ray_left hY.ne hna hnb
      (hY.flat a₁ ha₁Y y hyY) hab ha₁zero (hright a₁ ha₁Y) (sub_ne_zero.mpr ha₁y)
    obtain ⟨s, hs, hes⟩ := CodexW55258.ray_right hY.ne hna hnb
      (hY.flat a₂ ha₂Y y hyY) hab (hleft a₂ ha₂Y) ha₂zero (sub_ne_zero.mpr ha₂y)
    obtain ⟨α, β, hα, hβ, he⟩ := hcone z hz
    refine ⟨α / t, β / s, div_nonneg hα ht.le, div_nonneg hβ hs.le, ?_⟩
    rw [het, hes, smul_smul, smul_smul, div_mul_cancel₀ α ht.ne', div_mul_cancel₀ β hs.ne']
    exact he

/-- Every vertex of a planar set lies on exactly two edges. -/
theorem Planar.vert_two_edges {Y : Finset E3} {n : E3} (hY : Planar Y n) {y : E3}
    (hy : y ∈ pverts Y) : ((pedges Y).filter (fun Z => y ∈ Z)).card = 2 := by
  obtain ⟨Z₁, h1, Z₂, h2, hne, hy1, hy2, huniq, -⟩ := hY.vert_structure hy
  have : (pedges Y).filter (fun Z => y ∈ Z) = {Z₁, Z₂} := by
    ext Z
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hZ, hyZ⟩
      exact huniq Z hZ hyZ
    · rintro (rfl | rfl)
      · exact ⟨h1, hy1⟩
      · exact ⟨h2, hy2⟩
  rw [this, card_pair hne]

/-- A convex polygon has as many edges as vertices. -/
theorem Planar.card_pverts_eq {Y : Finset E3} {n : E3} (hY : Planar Y n) :
    (pverts Y).card = (pedges Y).card := by
  have hV : ∀ y ∈ pverts Y, ((pedges Y).filter (fun Z => y ∈ Z)).card = 2 :=
    fun y hy => hY.vert_two_edges hy
  have hE : ∀ Z ∈ pedges Y, ((pverts Y).filter (fun y => y ∈ Z)).card = 2 := by
    intro Z hZ
    obtain ⟨a, b, hab, hfil, -⟩ := hY.edge_ends hZ
    have : (pverts Y).filter (fun y => y ∈ Z) = Z.filter (fun z => z ∈ pverts Y) := by
      ext x; simp [and_comm]
    rw [this, hfil, card_pair hab]
  have hsum : ∑ y ∈ pverts Y, ((pedges Y).filter (fun Z => y ∈ Z)).card =
      ∑ Z ∈ pedges Y, ((pverts Y).filter (fun y => y ∈ Z)).card := by
    simp only [card_filter]
    exact Finset.sum_comm
  rw [sum_congr rfl hV, sum_congr rfl hE] at hsum
  simp only [sum_const, smul_eq_mul] at hsum
  omega

/-- Local maxima of a linear functional on a polygon are global: if both neighbours of a vertex `y` (points other
than `y` on the two edges at `y`) are no higher than `y`, then no point of the set is higher. -/
theorem Planar.local_max {Y : Finset E3} {n : E3} (hY : Planar Y n) {y : E3} (hy : y ∈ pverts Y)
    (c : E3) {Z₁ Z₂ : Finset E3} (h1 : Z₁ ∈ pedges Y) (h2 : Z₂ ∈ pedges Y) (hne : Z₁ ≠ Z₂)
    (hy1 : y ∈ Z₁) (hy2 : y ∈ Z₂) {a₁ a₂ : E3} (ha1 : a₁ ∈ Z₁) (ha2 : a₂ ∈ Z₂) (ha1y : a₁ ≠ y)
    (ha2y : a₂ ≠ y) (hc1 : ⟪c, a₁⟫ ≤ ⟪c, y⟫) (hc2 : ⟪c, a₂⟫ ≤ ⟪c, y⟫) :
    ∀ z ∈ Y, ⟪c, z⟫ ≤ ⟪c, y⟫ := by
  obtain ⟨W₁, hW1, W₂, hW2, hWne, hyW1, hyW2, huniq, hcone⟩ := hY.vert_structure hy
  intro z hz
  have key : ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ z - y = α • (a₁ - y) + β • (a₂ - y) := by
    rcases huniq Z₁ h1 hy1 with rfl | rfl
    · rcases huniq Z₂ h2 hy2 with rfl | rfl
      · exact absurd rfl hne
      · exact hcone a₁ ha1 a₂ ha2 ha1y ha2y z hz
    · rcases huniq Z₂ h2 hy2 with rfl | rfl
      · obtain ⟨α, β, hα, hβ, h⟩ := hcone a₂ ha2 a₁ ha1 ha2y ha1y z hz
        exact ⟨β, α, hβ, hα, by rw [h, add_comm]⟩
      · exact absurd rfl hne
  obtain ⟨α, β, hα, hβ, h⟩ := key
  have h' : ⟪c, z - y⟫ = α * ⟪c, a₁ - y⟫ + β * ⟪c, a₂ - y⟫ := by
    rw [h, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  rw [inner_sub_right, inner_sub_right, inner_sub_right] at h'
  have t1 : α * (⟪c, a₁⟫ - ⟪c, y⟫) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα (by linarith)
  have t2 : β * (⟪c, a₂⟫ - ⟪c, y⟫) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ (by linarith)
  linarith

namespace CodexW14956

lemma bounds {c a b z : E3} {t : ℝ} (hz : z ∈ segment ℝ a b)
    (ha : ⟪c, a⟫ ≤ t) (hb : ⟪c, b⟫ ≤ t) : ⟪c, z⟫ ≤ t := by
  rcases hz with ⟨u, v, hu, hv, huv, rfl⟩
  simp only [inner_add_right, inner_smul_right]
  calc
    u * ⟪c, a⟫ + v * ⟪c, b⟫ ≤ u * t + v * t :=
      add_le_add (mul_le_mul_of_nonneg_left ha hu) (mul_le_mul_of_nonneg_left hb hv)
    _ = t := by rw [← add_mul, huv, one_mul]

lemma bounds_lt {c a b z : E3} {t : ℝ} (hz : z ∈ segment ℝ a b)
    (ha : ⟪c, a⟫ < t) (hb : ⟪c, b⟫ < t) : ⟪c, z⟫ < t := by
  have hh := bounds (c := c) hz (le_max_left ⟪c, a⟫ ⟪c, b⟫)
    (le_max_right ⟪c, a⟫ ⟪c, b⟫)
  exact lt_of_le_of_lt hh (max_lt ha hb)

lemma ends {Y : Finset E3} {n : E3} (hY : Planar Y n) {Z : Finset E3}
    (hZ : Z ∈ pedges Y) :
    ∃ a b : E3, a ∈ pverts Y ∧ b ∈ pverts Y ∧ a ∈ Z ∧ b ∈ Z ∧ a ≠ b ∧
      (∀ y ∈ Z, y ∈ pverts Y → y = a ∨ y = b) ∧
      ∀ z ∈ Z, z ∈ segment ℝ a b := by
  obtain ⟨a, b, hab, he, hseg⟩ := hY.edge_ends hZ
  have ha : a ∈ Z.filter (fun z => z ∈ pverts Y) := by rw [he]; simp
  have hb : b ∈ Z.filter (fun z => z ∈ pverts Y) := by rw [he]; simp
  refine ⟨a, b, (mem_filter.mp ha).2, (mem_filter.mp hb).2,
    (mem_filter.mp ha).1, (mem_filter.mp hb).1, hab, ?_, hseg⟩
  intro y hy hyv
  have hh : y ∈ ({a, b} : Finset E3) := he ▸ mem_filter.mpr ⟨hy, hyv⟩
  simpa using hh

lemma other {Y : Finset E3} {n : E3} (hY : Planar Y n) {Z : Finset E3}
    (hZ : Z ∈ pedges Y) {y : E3} (hy : y ∈ pverts Y) (hyZ : y ∈ Z) :
    ∃ x ∈ pverts Y, x ∈ Z ∧ x ≠ y ∧ ∀ z ∈ Z, z ∈ segment ℝ y x := by
  obtain ⟨a, b, ha, hb, haZ, hbZ, hab, he, hseg⟩ := ends hY hZ
  rcases he y hyZ hy with rfl | rfl
  · exact ⟨b, hb, hbZ, hab.symm, hseg⟩
  · exact ⟨a, ha, haZ, hab, fun z hz => by rw [segment_symm]; exact hseg z hz⟩

lemma top_exists {Y : Finset E3} {n : E3} (hY : Planar Y n) (c : E3)
    (hinj : Set.InjOn (fun y => ⟪c, y⟫) (pverts Y)) {Z : Finset E3}
    (hZ : Z ∈ pedges Y) :
    ∃ y ∈ pverts Y, y ∈ Z ∧ (∀ z ∈ Z, ⟪c, z⟫ ≤ ⟪c, y⟫) ∧
      ∃ x ∈ pverts Y, x ∈ Z ∧ x ≠ y ∧ ⟪c, x⟫ < ⟪c, y⟫ := by
  obtain ⟨a, b, ha, hb, haZ, hbZ, hab, he, hseg⟩ := ends hY hZ
  have hne : ⟪c, a⟫ ≠ ⟪c, b⟫ := fun h => hab (hinj ha hb h)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact ⟨b, hb, hbZ, fun z hz => bounds (hseg z hz) hlt.le le_rfl,
      a, ha, haZ, hab, hlt⟩
  · exact ⟨a, ha, haZ, fun z hz => bounds (hseg z hz) le_rfl hlt.le,
      b, hb, hbZ, hab.symm, hlt⟩

end CodexW14956

/-- The sweep count in a polygon. Let `c` be injective on the vertices and let no vertex lie at level `s`. With
`D` vertices below `s` (out of `k`) and `B` edges lying entirely below `s`: `B = 0` if `D = 0`, `B = k` if `D = k`,
and `B + 1 = D` otherwise (the vertices below `s` form one arc). -/
theorem Planar.count_below {Y : Finset E3} {n : E3} (hY : Planar Y n) (c : E3) (s : ℝ)
    (hinj : Set.InjOn (fun y => ⟪c, y⟫) (pverts Y)) (hs : ∀ y ∈ pverts Y, ⟪c, y⟫ ≠ s) :
    (((pverts Y).filter (fun y => ⟪c, y⟫ < s)).card = 0 →
        ((pedges Y).filter (fun Z => ∀ z ∈ Z, ⟪c, z⟫ < s)).card = 0) ∧
      (((pverts Y).filter (fun y => ⟪c, y⟫ < s)).card = (pverts Y).card →
        ((pedges Y).filter (fun Z => ∀ z ∈ Z, ⟪c, z⟫ < s)).card = (pedges Y).card) ∧
      (0 < ((pverts Y).filter (fun y => ⟪c, y⟫ < s)).card →
        ((pverts Y).filter (fun y => ⟪c, y⟫ < s)).card < (pverts Y).card →
        ((pedges Y).filter (fun Z => ∀ z ∈ Z, ⟪c, z⟫ < s)).card + 1 =
          ((pverts Y).filter (fun y => ⟪c, y⟫ < s)).card) := by
  classical
  let V := pverts Y
  let D := V.filter (fun y => ⟪c, y⟫ < s)
  let B := (pedges Y).filter (fun Z => ∀ z ∈ Z, ⟪c, z⟫ < s)
  change (D.card = 0 → B.card = 0) ∧
    (D.card = V.card → B.card = (pedges Y).card) ∧
    (0 < D.card → D.card < V.card → B.card + 1 = D.card)
  constructor
  · intro hD
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro Z hZ
    obtain ⟨hZe, hZs⟩ := mem_filter.mp hZ
    obtain ⟨a, b, ha, hb, haZ, hbZ, hab, he, hseg⟩ := CodexW14956.ends hY hZe
    have haD : a ∈ D := mem_filter.mpr ⟨ha, hZs a haZ⟩
    have : D = ∅ := Finset.card_eq_zero.mp hD
    simpa [this] using haD
  constructor
  · intro hD
    have hv : ∀ y ∈ V, ⟪c, y⟫ < s := Finset.card_filter_eq_iff.mp hD
    apply Finset.card_filter_eq_iff.mpr
    intro Z hZ z hz
    obtain ⟨a, b, ha, hb, haZ, hbZ, hab, he, hseg⟩ := CodexW14956.ends hY hZ
    exact CodexW14956.bounds_lt (hseg z hz) (hv a ha) (hv b hb)
  · intro hDpos hDlt
    obtain ⟨d, hd⟩ := Finset.card_pos.mp hDpos
    have hVne : V.Nonempty := ⟨d, (mem_filter.mp hd).1⟩
    obtain ⟨m, hm, hmin⟩ := V.exists_min_image (fun y => ⟪c, y⟫) hVne
    have hmD : m ∈ D := mem_filter.mpr
      ⟨hm, lt_of_le_of_lt (hmin d (mem_filter.mp hd).1) (mem_filter.mp hd).2⟩
    have hex : ∃ w ∈ V, s ≤ ⟪c, w⟫ := by
      by_contra h
      push Not at h
      have : D.card = V.card := Finset.card_filter_eq_iff.mpr h
      omega
    obtain ⟨w, hw, hwc⟩ := hex
    have hwY : w ∈ Y := (mem_filter.mp hw).1
    let top : ∀ Z ∈ B, E3 := fun Z hZ =>
      Classical.choose (CodexW14956.top_exists hY c hinj (mem_filter.mp hZ).1)
    have ht : ∀ Z (hZ : Z ∈ B), top Z hZ ∈ V ∧ top Z hZ ∈ Z ∧
        (∀ z ∈ Z, ⟪c, z⟫ ≤ ⟪c, top Z hZ⟫) ∧
        ∃ x ∈ V, x ∈ Z ∧ x ≠ top Z hZ ∧ ⟪c, x⟫ < ⟪c, top Z hZ⟫ := by
      intro Z hZ
      exact Classical.choose_spec (CodexW14956.top_exists hY c hinj (mem_filter.mp hZ).1)
    have hcard : B.card = (D.erase m).card := by
      apply Finset.card_bij top
      · intro Z hZ
        obtain ⟨hy, hyZ, hmax, x, hx, hxZ, hxy, hlt⟩ := ht Z hZ
        apply mem_erase.mpr
        constructor
        · intro heq
          have := hmin x hx
          rw [heq] at hlt
          linarith
        · exact mem_filter.mpr ⟨hy, (mem_filter.mp hZ).2 _ hyZ⟩
      · intro Z hZ W hW heq
        by_contra hne
        obtain ⟨hy, hyZ, hmax, x, hx, hxZ, hxy, hlt⟩ := ht Z hZ
        obtain ⟨hy', hyW, hmax', x', hx', hxW, hxy', hlt'⟩ := ht W hW
        rw [← heq] at hyW hxy' hlt'
        have hglob := hY.local_max hy c (mem_filter.mp hZ).1 (mem_filter.mp hW).1
          hne hyZ hyW hxZ hxW hxy hxy' hlt.le hlt'.le w hwY
        have hbelow := (mem_filter.mp hZ).2 _ hyZ
        linarith
      · intro y hy
        obtain ⟨hym, hyD⟩ := mem_erase.mp hy
        obtain ⟨hyV, hyc⟩ := mem_filter.mp hyD
        obtain ⟨Z₁, h1, Z₂, h2, hne, hy1, hy2, hcover, hcone⟩ := hY.vert_structure hyV
        obtain ⟨x₁, hx1, hx1Z, hx1y, hseg1⟩ := CodexW14956.other hY h1 hyV hy1
        obtain ⟨x₂, hx2, hx2Z, hx2y, hseg2⟩ := CodexW14956.other hY h2 hyV hy2
        have hdown : ⟪c, x₁⟫ < ⟪c, y⟫ ∨ ⟪c, x₂⟫ < ⟪c, y⟫ := by
          by_contra hh
          push Not at hh
          have hglob := hY.local_max hyV (-c) h1 h2 hne hy1 hy2 hx1Z hx2Z hx1y hx2y
            (by simpa only [inner_neg_left, neg_le_neg_iff] using hh.1)
            (by simpa only [inner_neg_left, neg_le_neg_iff] using hh.2)
            m (mem_filter.mp hm).1
          have hymc : ⟪c, y⟫ ≤ ⟪c, m⟫ := by
            simpa only [inner_neg_left, neg_le_neg_iff] using hglob
          exact hym (hinj hyV hm (le_antisymm hymc (hmin y hyV)))
        have lift_edge : ∀ Z ∈ pedges Y, y ∈ Z →
            (∀ z ∈ Z, ⟪c, z⟫ ≤ ⟪c, y⟫) → ∃ (Z : Finset E3) (hZ : Z ∈ B), top Z hZ = y := by
          intro Z hZ hyZ hmax
          have hZB : Z ∈ B := mem_filter.mpr ⟨hZ, fun z hz => lt_of_le_of_lt (hmax z hz) hyc⟩
          refine ⟨Z, hZB, ?_⟩
          obtain ⟨htV, htZ, htmax, htlow⟩ := ht Z hZB
          exact hinj htV hyV (le_antisymm (hmax _ htZ) (htmax y hyZ))
        rcases hdown with hd1 | hd2
        · exact lift_edge Z₁ h1 hy1 (fun z hz => CodexW14956.bounds (hseg1 z hz) le_rfl hd1.le)
        · exact lift_edge Z₂ h2 hy2 (fun z hz => CodexW14956.bounds (hseg2 z hz) le_rfl hd2.le)
    rw [Finset.card_erase_of_mem hmD] at hcard
    omega

/-! ## Part 3. Point sets in convex position: edges, facets, vertex figures -/

/-- Convex position: every point of `X` is strictly exposed. -/
def ConvexPos (X : Finset E3) : Prop := ∀ x ∈ X, ∃ u : E3, ∀ y ∈ X, y ≠ x → ⟪u, y⟫ < ⟪u, x⟫

/-- `X` is not contained in a plane. -/
def NonCoplanar (X : Finset E3) : Prop :=
  ∃ a ∈ X, ∃ b ∈ X, ∃ c ∈ X, ∃ d ∈ X, det3 (b - a) (c - a) (d - a) ≠ 0

/-- The edges of `X`: exposed subsets with exactly two points. -/
def edges (X : Finset E3) : Finset (Finset E3) := X.powerset.filter (fun Z => IsExp X Z ∧ Z.card = 2)

/-- The facets of `X`: exposed subsets with at least three points, other than `X` itself. -/
def facets (X : Finset E3) : Finset (Finset E3) :=
  X.powerset.filter (fun Z => IsExp X Z ∧ 3 ≤ Z.card ∧ Z ≠ X)

/-- `u` strictly exposes the point `v` of `X`. -/
def Strict (X : Finset E3) (u v : E3) : Prop := v ∈ X ∧ ∀ w ∈ X, w ≠ v → ⟪u, w⟫ < ⟪u, v⟫

/-- The scale of the central projection from `v`: `⟪u, v - w⟫` (positive for `w ≠ v` when `u` exposes `v`). -/
def lam (u v w : E3) : ℝ := ⟪u, v - w⟫

/-- Central projection from `v` onto the plane `⟪u, x⟫ = ⟪u, v⟫ - 1`. -/
def proj (u v w : E3) : E3 := v + (lam u v w)⁻¹ • (w - v)

/-- The vertex figure of `X` at `v` (for an exposing direction `u`): the other points projected from `v`. -/
def fig (X : Finset E3) (u v : E3) : Finset E3 := (X.erase v).image (proj u v)

lemma proj_injOn {X : Finset E3} {u v : E3} (hX : ConvexPos X) (hs : Strict X u v) :
    Set.InjOn (proj u v) (X.erase v) := by
  intro w hw z hz heq
  obtain ⟨hwv, hwX⟩ := Finset.mem_erase.mp hw
  obtain ⟨hzv, hzX⟩ := Finset.mem_erase.mp hz
  have hwpos : 0 < (lam u v w)⁻¹ := by
    apply inv_pos.mpr
    unfold lam
    rw [inner_sub_right]
    exact sub_pos.mpr (hs.2 w hwX hwv)
  have hzpos : 0 < (lam u v z)⁻¹ := by
    apply inv_pos.mpr
    unfold lam
    rw [inner_sub_right]
    exact sub_pos.mpr (hs.2 z hzX hzv)
  have he (a : E3) :
      (lam u v w)⁻¹ * (⟪a, w⟫ - ⟪a, v⟫) =
        (lam u v z)⁻¹ * (⟪a, z⟫ - ⟪a, v⟫) := by
    have h := congrArg (fun x : E3 => ⟪a, x⟫) heq
    simpa only [proj, inner_add_right, real_inner_smul_right, inner_sub_right,
      add_right_inj] using h
  by_contra hne
  rcases le_total (lam u v w)⁻¹ (lam u v z)⁻¹ with hle | hle
  · obtain ⟨a, ha⟩ := hX z hzX
    have hv := ha v hs.1 hzv.symm
    have hw' := ha w hwX hne
    have hlt := mul_lt_mul_of_pos_left (sub_lt_sub_right hw' ⟪a, v⟫) hwpos
    have hle' := mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hv.le)
    linarith only [he a, hlt, hle']
  · obtain ⟨a, ha⟩ := hX w hwX
    have hv := ha v hs.1 hwv.symm
    have hz' := ha z hzX (Ne.symm hne)
    have hlt := mul_lt_mul_of_pos_left (sub_lt_sub_right hz' ⟪a, v⟫) hzpos
    have hle' := mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hv.le)
    linarith only [he a, hlt, hle']

namespace CodexW20607

lemma shift_det (a b c d v : E3) :
    det3 (b - a) (c - a) (d - a) =
      det3 (b - v) (c - v) (d - v) - det3 (a - v) (c - v) (d - v) -
      det3 (b - v) (a - v) (d - v) - det3 (b - v) (c - v) (a - v) := by
  simp only [det3, PiLp.sub_apply]
  ring

lemma triple {X : Finset E3} (hN : NonCoplanar X) (v : E3) :
    ∃ a ∈ X, ∃ b ∈ X, ∃ c ∈ X, det3 (a - v) (b - v) (c - v) ≠ 0 := by
  by_contra h
  push_neg at h
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hn⟩ := hN
  apply hn
  rw [shift_det a b c d v, h b hb c hc d hd, h a ha c hc d hd,
    h b hb a ha d hd, h b hb c hc a ha]
  ring

lemma scale_det (a b c : E3) (r s t : ℝ) :
    det3 (r • a) (s • b) (t • c) = r * s * t * det3 a b c := by
  simp only [det3, PiLp.smul_apply, smul_eq_mul]
  ring

lemma diff_det (a b c : E3) : det3 (b - a) (c - a) a = det3 a b c := by
  simp only [det3, PiLp.sub_apply]
  ring

lemma level {X : Finset E3} {u v w : E3} (hs : Strict X u v)
    (hw : w ∈ X.erase v) : ⟪u, proj u v w - v⟫ = -1 := by
  obtain ⟨hwv, hwX⟩ := Finset.mem_erase.mp hw
  have hp : 0 < lam u v w := by
    unfold lam
    rw [inner_sub_right]
    exact sub_pos.mpr (hs.2 w hwX hwv)
  have hn : ⟪u, w - v⟫ = -lam u v w := by
    simp only [lam, inner_sub_right]
    ring
  simp only [proj, add_sub_cancel_left, real_inner_smul_right, hn]
  rw [mul_neg, inv_mul_cancel₀ (ne_of_gt hp)]

lemma wide {u a b c : E3} (ha : ⟪u, a⟫ = -1) (hb : ⟪u, b⟫ = -1)
    (hc : ⟪u, c⟫ = -1) (hd : det3 a b c ≠ 0) :
    det3 u (b - a) (c - a) ≠ 0 := by
  have hu : u ≠ 0 := by
    intro h
    simp [h] at ha
  have hab : ⟪u, b - a⟫ = 0 := by rw [inner_sub_right, hb, ha]; ring
  have hac : ⟪u, c - a⟫ = 0 := by rw [inner_sub_right, hc, ha]; ring
  intro hz
  have h := congrArg (fun x : E3 => ⟪u, x⟫) (cramer u (b - a) (c - a) a)
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right,
    hab, hac, hz, inner_zero_right, mul_zero, zero_mul, sub_zero, add_zero, diff_det] at h
  exact (mul_ne_zero hd (inner_self_ne_zero.mpr hu)) h

end CodexW20607

/-- The vertex figure of a non-coplanar set is a planar set (normal `u`) not contained in a line. -/
lemma fig_planar {X : Finset E3} {u v : E3} (hN : NonCoplanar X) (hs : Strict X u v) :
    Planar (fig X u v) u := by
  obtain ⟨a, ha, b, hb, c, hc, hd⟩ := CodexW20607.triple hN v
  have hav : a ≠ v := by
    intro h
    apply hd
    simp [h, det3]
  have hbv : b ≠ v := by
    intro h
    apply hd
    simp [h, det3]
  have hcv : c ≠ v := by
    intro h
    apply hd
    simp [h, det3]
  have hae : a ∈ X.erase v := Finset.mem_erase.mpr ⟨hav, ha⟩
  have hbe : b ∈ X.erase v := Finset.mem_erase.mpr ⟨hbv, hb⟩
  have hce : c ∈ X.erase v := Finset.mem_erase.mpr ⟨hcv, hc⟩
  have hp (w : E3) (hw : w ∈ X.erase v) : lam u v w ≠ 0 := by
    apply ne_of_gt
    unfold lam
    rw [inner_sub_right]
    exact sub_pos.mpr (hs.2 w (Finset.mem_erase.mp hw).2 (Finset.mem_erase.mp hw).1)
  have hla := CodexW20607.level hs hae
  have hlb := CodexW20607.level hs hbe
  have hlc := CodexW20607.level hs hce
  have hu : u ≠ 0 := by
    intro h
    simp [h] at hla
  refine ⟨hu, ?_, ?_⟩
  · intro y hy z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hz
    have hlp := CodexW20607.level hs hp
    have hlq := CodexW20607.level hs hq
    simp only [inner_sub_right] at hlp hlq ⊢
    linarith
  · refine ⟨proj u v a, Finset.mem_image.mpr ⟨a, hae, rfl⟩,
      proj u v b, Finset.mem_image.mpr ⟨b, hbe, rfl⟩,
      proj u v c, Finset.mem_image.mpr ⟨c, hce, rfl⟩, ?_⟩
    have hd' : det3 (proj u v a - v) (proj u v b - v) (proj u v c - v) ≠ 0 := by
      simp only [proj, add_sub_cancel_left, CodexW20607.scale_det]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (inv_ne_zero (hp a hae))
        (inv_ne_zero (hp b hbe))) (inv_ne_zero (hp c hce))) hd
    have hw := CodexW20607.wide hla hlb hlc hd'
    simpa only [sub_sub_sub_cancel_right] using hw

namespace CodexW64764

lemma proj_diff (a u v w : E3) :
    ⟪a, proj u v w⟫ - ⟪a, v⟫ =
      (lam u v w)⁻¹ * (⟪a, w⟫ - ⟪a, v⟫) := by
  simp [proj, inner_add_right, inner_smul_right, inner_sub_right]

lemma proj_order {u v w : E3} (h : ⟪u, w⟫ < ⟪u, v⟫) (a : E3) :
    (⟪a, proj u v w⟫ ≤ ⟪a, v⟫ ↔ ⟪a, w⟫ ≤ ⟪a, v⟫) ∧
    (⟪a, proj u v w⟫ = ⟪a, v⟫ ↔ ⟪a, w⟫ = ⟪a, v⟫) := by
  have hp : 0 < (lam u v w)⁻¹ := by
    apply inv_pos.mpr
    simpa [lam, inner_sub_right] using sub_pos.mpr h
  have hd := proj_diff a u v w
  constructor
  · constructor <;> intro hle <;> nlinarith
  · constructor <;> intro he <;> nlinarith

lemma proj_flat {u v w : E3} (h : ⟪u, w⟫ < ⟪u, v⟫) :
    ⟪u, proj u v w⟫ = ⟪u, v⟫ - 1 := by
  have hp : lam u v w ≠ 0 := by
    have : 0 < lam u v w := by
      simpa [lam, inner_sub_right] using sub_pos.mpr h
    exact ne_of_gt this
  have hd := proj_diff u u v w
  have he : ⟪u, w⟫ - ⟪u, v⟫ = -(lam u v w) := by
    simp [lam, inner_sub_right]
  rw [he, mul_neg, inv_mul_cancel₀ hp] at hd
  linarith

lemma mem_ex_level {Y : Finset E3} {a y : E3} {t : ℝ}
    (hle : ∀ z ∈ Y, ⟪a, z⟫ ≤ t) (hat : ∃ z ∈ Y, ⟪a, z⟫ = t) :
    y ∈ ex Y a ↔ y ∈ Y ∧ ⟪a, y⟫ = t := by
  rw [mem_ex]
  constructor
  · rintro ⟨hy, hm⟩
    obtain ⟨z, hz, he⟩ := hat
    exact ⟨hy, le_antisymm (hle y hy) (he ▸ hm z hz)⟩
  · rintro ⟨hy, he⟩
    exact ⟨hy, fun z hz => he ▸ hle z hz⟩

end CodexW64764

/-- Exposed subsets through `v` correspond to exposed subsets of the vertex figure. -/
lemma isExp_fig_iff {X : Finset E3} {u v : E3} (hX : ConvexPos X) (hs : Strict X u v)
    {W : Finset E3} (hW : W ⊆ X.erase v) (hWne : W.Nonempty) :
    IsExp X (insert v W) ↔ IsExp (fig X u v) (W.image (proj u v)) := by
  have hstrict : ∀ w ∈ X.erase v, ⟪u, w⟫ < ⟪u, v⟫ := by
    intro w hw
    exact hs.2 w (Finset.mem_erase.mp hw).2 (Finset.mem_erase.mp hw).1
  have himg : ∀ w ∈ X.erase v, proj u v w ∈ W.image (proj u v) ↔ w ∈ W := by
    intro w hw
    constructor
    · intro hy
      obtain ⟨z, hz, he⟩ := Finset.mem_image.mp hy
      have hzW : z = w := proj_injOn hX hs (hW hz) hw he
      exact hzW ▸ hz
    · intro hwW
      exact Finset.mem_image.mpr ⟨w, hwW, rfl⟩
  obtain ⟨w₀, hw₀⟩ := hWne
  have hw₀X := hW hw₀
  have hy₀ : proj u v w₀ ∈ fig X u v := Finset.mem_image.mpr ⟨w₀, hw₀X, rfl⟩
  constructor
  · rintro ⟨a, ha⟩
    have hv : v ∈ ex X a := by rw [← ha]; exact Finset.mem_insert_self _ _
    have hmax : ∀ w ∈ X, ⟪a, w⟫ ≤ ⟪a, v⟫ := (mem_ex.mp hv).2
    have hlevel : ∀ w ∈ X.erase v, w ∈ W ↔ ⟪a, w⟫ = ⟪a, v⟫ := by
      intro w hw
      have he := CodexW64764.mem_ex_level hmax ⟨v, hs.1, rfl⟩ (y := w)
      rw [← ha] at he
      simpa [Finset.mem_insert, (Finset.mem_erase.mp hw).1,
        (Finset.mem_erase.mp hw).2] using he
    have hmaxfig : ∀ y ∈ fig X u v, ⟪a, y⟫ ≤ ⟪a, v⟫ := by
      intro y hy
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
      exact (CodexW64764.proj_order (hstrict w hw) a).1.mpr
        (hmax w (Finset.mem_erase.mp hw).2)
    have he₀ : ⟪a, proj u v w₀⟫ = ⟪a, v⟫ :=
      (CodexW64764.proj_order (hstrict w₀ hw₀X) a).2.mpr ((hlevel w₀ hw₀X).mp hw₀)
    refine ⟨a, ?_⟩
    ext y
    rw [CodexW64764.mem_ex_level hmaxfig ⟨proj u v w₀, hy₀, he₀⟩]
    constructor
    · intro hy
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
      exact ⟨Finset.mem_image.mpr ⟨w, hW hw, rfl⟩,
        (CodexW64764.proj_order (hstrict w (hW hw)) a).2.mpr
          ((hlevel w (hW hw)).mp hw)⟩
    · rintro ⟨hy, he⟩
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_image.mpr ⟨w, (hlevel w hw).mpr
        ((CodexW64764.proj_order (hstrict w hw) a).2.mp he), rfl⟩
  · rintro ⟨a, ha⟩
    let M : ℝ := ⟪a, proj u v w₀⟫
    let b : E3 := a + (M - ⟪a, v⟫) • u
    have hy₀ex : proj u v w₀ ∈ ex (fig X u v) a := by
      rw [← ha]
      exact Finset.mem_image.mpr ⟨w₀, hw₀, rfl⟩
    have hmax : ∀ y ∈ fig X u v, ⟪a, y⟫ ≤ M := (mem_ex.mp hy₀ex).2
    have hlevel : ∀ w ∈ X.erase v, w ∈ W ↔ ⟪a, proj u v w⟫ = M := by
      intro w hw
      have hy : proj u v w ∈ fig X u v := Finset.mem_image.mpr ⟨w, hw, rfl⟩
      have he := CodexW64764.mem_ex_level hmax ⟨proj u v w₀, hy₀, rfl⟩
        (y := proj u v w)
      rw [← ha, himg w hw] at he
      simpa [hy] using he
    have hb : ∀ w ∈ X.erase v,
        ⟪b, proj u v w⟫ - ⟪b, v⟫ = ⟪a, proj u v w⟫ - M := by
      intro w hw
      dsimp [b]
      simp only [inner_add_left, real_inner_smul_left]
      rw [CodexW64764.proj_flat (hstrict w hw)]
      ring
    have hmaxb : ∀ w ∈ X, ⟪b, w⟫ ≤ ⟪b, v⟫ := by
      intro w hw
      by_cases he : w = v
      · subst w; exact le_rfl
      · have hwE : w ∈ X.erase v := Finset.mem_erase.mpr ⟨he, hw⟩
        apply (CodexW64764.proj_order (hstrict w hwE) b).1.mp
        have hm := hmax (proj u v w) (Finset.mem_image.mpr ⟨w, hwE, rfl⟩)
        have hd := hb w hwE
        linarith
    refine ⟨b, ?_⟩
    ext w
    rw [CodexW64764.mem_ex_level hmaxb ⟨v, hs.1, rfl⟩]
    by_cases he : w = v
    · subst w
      simp [hs.1]
    · constructor
      · intro hw
        have hwW : w ∈ W := (Finset.mem_insert.mp hw).resolve_left he
        have hwE := hW hwW
        refine ⟨(Finset.mem_erase.mp hwE).2, ?_⟩
        apply (CodexW64764.proj_order (hstrict w hwE) b).2.mp
        have hd := hb w hwE
        have hm := (hlevel w hwE).mp hwW
        linarith
      · rintro ⟨hw, heq⟩
        have hwE : w ∈ X.erase v := Finset.mem_erase.mpr ⟨he, hw⟩
        apply Finset.mem_insert_of_mem
        apply (hlevel w hwE).mpr
        have hd := hb w hwE
        have hm := (CodexW64764.proj_order (hstrict w hwE) b).2.mpr heq
        linarith

lemma proj_lt_iff {u v w c : E3} (h : ⟪u, w⟫ < ⟪u, v⟫) :
    ⟪c, proj u v w⟫ < ⟪c, v⟫ ↔ ⟪c, w⟫ < ⟪c, v⟫ := by
  have hl : 0 < lam u v w := by
    unfold lam; rw [inner_sub_right]; linarith
  have key : ⟪c, proj u v w⟫ = ⟪c, v⟫ + (lam u v w)⁻¹ * ⟪c, w - v⟫ := by
    unfold proj; rw [inner_add_right, real_inner_smul_right]
  rw [key, inner_sub_right]
  constructor
  · intro h1
    by_contra h2
    have h2 := not_lt.mp h2
    have : 0 ≤ (lam u v w)⁻¹ * (⟪c, w⟫ - ⟪c, v⟫) :=
      mul_nonneg (inv_nonneg.mpr hl.le) (by linarith)
    linarith
  · intro h1
    have : (lam u v w)⁻¹ * (⟪c, w⟫ - ⟪c, v⟫) < 0 :=
      mul_neg_of_pos_of_neg (inv_pos.mpr hl) (by linarith)
    linarith

lemma proj_eq_iff {u v w c : E3} (h : ⟪u, w⟫ < ⟪u, v⟫) :
    ⟪c, proj u v w⟫ = ⟪c, v⟫ ↔ ⟪c, w⟫ = ⟪c, v⟫ := by
  have hl : 0 < lam u v w := by
    unfold lam; rw [inner_sub_right]; linarith
  have key : ⟪c, proj u v w⟫ = ⟪c, v⟫ + (lam u v w)⁻¹ * ⟪c, w - v⟫ := by
    unfold proj; rw [inner_add_right, real_inner_smul_right]
  rw [key, inner_sub_right]
  constructor
  · intro h1
    have h2 : (lam u v w)⁻¹ * (⟪c, w⟫ - ⟪c, v⟫) = 0 := by linarith
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd h3 (inv_ne_zero hl.ne')
    · linarith
  · intro h1
    rw [h1]; ring

/-- Edges at `v` correspond to vertices of the vertex figure (with any condition on the projected endpoint). -/
theorem fig_edges_filter {X : Finset E3} {u v : E3} (hX : ConvexPos X) (hN : NonCoplanar X)
    (hs : Strict X u v) (q : E3 → Prop) :
    ((edges X).filter (fun Z => v ∈ Z ∧ ∀ w ∈ Z, w ≠ v → q (proj u v w))).card =
      ((pverts (fig X u v)).filter q).card := by
  let S := (X.erase v).filter (fun w => IsExp X {v, w} ∧ q (proj u v w))
  have hE : (edges X).filter
      (fun Z => v ∈ Z ∧ ∀ w ∈ Z, w ≠ v → q (proj u v w)) =
      S.image (fun w => ({v, w} : Finset E3)) := by
    ext Z
    constructor
    · intro hZ
      rcases Finset.mem_filter.mp hZ with ⟨hZe, hv, hq⟩
      rcases Finset.mem_filter.mp hZe with ⟨hZX, hExp, hcard⟩
      have hsub : Z ⊆ X := Finset.mem_powerset.mp hZX
      have herase : (Z.erase v).card = 1 := by
        rw [Finset.card_erase_of_mem hv, hcard]
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp herase
      have hwm : w ∈ Z.erase v := by rw [hw]; simp
      have hwn : w ≠ v := (Finset.mem_erase.mp hwm).1
      have hwZ : w ∈ Z := (Finset.mem_erase.mp hwm).2
      have hpair : ({v, w} : Finset E3) = Z := by
        rw [← hw, Finset.insert_erase hv]
      apply Finset.mem_image.mpr
      refine ⟨w, ?_, hpair⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_erase.mpr ⟨hwn, hsub hwZ⟩, ?_⟩
      exact ⟨hpair.symm ▸ hExp, hq w hwZ hwn⟩
    · intro hZ
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hZ
      rcases Finset.mem_filter.mp hw with ⟨hwX, hExp, hq⟩
      rcases Finset.mem_erase.mp hwX with ⟨hwn, hwX⟩
      apply Finset.mem_filter.mpr
      refine ⟨?_, by simp, ?_⟩
      · apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_powerset.mpr ?_, hExp, Finset.card_pair hwn.symm⟩
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hs.1
        · exact Finset.mem_singleton.mp hz ▸ hwX
      · intro z hz hzn
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact (hzn rfl).elim
        · simpa only [Finset.mem_singleton.mp hz] using hq
  have hV : (pverts (fig X u v)).filter q = S.image (proj u v) := by
    ext y
    constructor
    · intro hy
      rcases Finset.mem_filter.mp hy with ⟨hyV, hq⟩
      rcases Finset.mem_filter.mp hyV with ⟨hyF, hExp⟩
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hyF
      apply Finset.mem_image.mpr
      refine ⟨w, Finset.mem_filter.mpr ⟨hw, ?_, hq⟩, rfl⟩
      apply (isExp_fig_iff hX hs (W := {w}) ?_ (Finset.singleton_nonempty w)).mpr
      · simpa only [Finset.image_singleton] using hExp
      · exact Finset.singleton_subset_iff.mpr hw
    · intro hy
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hy
      rcases Finset.mem_filter.mp hw with ⟨hwX, hExp, hq⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩, hq⟩
      · exact Finset.mem_image.mpr ⟨w, hwX, rfl⟩
      · have h := (isExp_fig_iff hX hs (W := {w})
            (Finset.singleton_subset_iff.mpr hwX) (Finset.singleton_nonempty w)).mp hExp
        simpa only [Finset.image_singleton] using h
  have hEi : Set.InjOn (fun w => ({v, w} : Finset E3)) S := by
    intro a ha b hb hab
    have han : a ≠ v := (Finset.mem_erase.mp (Finset.mem_filter.mp ha).1).1
    change ({v, a} : Finset E3) = {v, b} at hab
    have ham : a ∈ ({v, b} : Finset E3) := by
      rw [← hab]
      simp
    rcases Finset.mem_insert.mp ham with hav | hab
    · exact (han hav).elim
    · exact Finset.mem_singleton.mp hab
  have hVi : Set.InjOn (proj u v) S := by
    intro a ha b hb hab
    exact proj_injOn hX hs (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 hab
  rw [hE, hV, Finset.card_image_of_injOn hEi, Finset.card_image_of_injOn hVi]

/-- Facets at `v` correspond to edges of the vertex figure (with any condition on the projected points). -/
theorem fig_facets_filter {X : Finset E3} {u v : E3} (hX : ConvexPos X) (hN : NonCoplanar X)
    (hs : Strict X u v) (q : E3 → Prop) :
    ((facets X).filter (fun Z => v ∈ Z ∧ ∀ w ∈ Z, w ≠ v → q (proj u v w))).card =
      ((pedges (fig X u v)).filter (fun Z => ∀ z ∈ Z, q z)).card := by
  have hinj := proj_injOn hX hs
  have hcard {W : Finset E3} (hW : W ⊆ X.erase v) :
      (W.image (proj u v)).card = W.card :=
    card_image_of_injOn (hinj.mono hW)
  have hfaith {A B : Finset E3} (hA : A ⊆ X.erase v) (hB : B ⊆ X.erase v)
      (he : A.image (proj u v) = B.image (proj u v)) : A = B :=
    image_injOn_powerset_of_injOn hinj (mem_powerset.mpr hA) (mem_powerset.mpr hB) he
  refine card_bij (fun Z _ => (Z.erase v).image (proj u v)) ?_ ?_ ?_
  · intro Z hZ
    simp only [mem_filter, facets, mem_powerset] at hZ
    rcases hZ with ⟨⟨hZX, he, hc, hne⟩, hv, hq⟩
    have hW := erase_subset_erase v hZX
    have hcW := card_erase_add_one hv
    have hWne : (Z.erase v).Nonempty := card_pos.mp (by omega)
    have heF := (isExp_fig_iff hX hs hW hWne).mp (by simpa only [insert_erase hv] using he)
    apply mem_filter.mpr
    constructor
    · apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (image_subset_image hW), heF, ?_, ?_⟩
      · rw [hcard hW]
        omega
      · intro hfull
        have hsame := hfaith hW (Subset.refl _) hfull
        apply hne
        calc
          Z = insert v (Z.erase v) := (insert_erase hv).symm
          _ = insert v (X.erase v) := congrArg (insert v) hsame
          _ = X := insert_erase hs.1
    · intro z hz
      rcases mem_image.mp hz with ⟨w, hw, rfl⟩
      exact hq w (mem_erase.mp hw).2 (mem_erase.mp hw).1
  · intro A hA B hB heq
    simp only [mem_filter, facets, mem_powerset] at hA hB
    have he := hfaith (erase_subset_erase v hA.1.1)
      (erase_subset_erase v hB.1.1) heq
    calc
      A = insert v (A.erase v) := (insert_erase hA.2.1).symm
      _ = insert v (B.erase v) := congrArg (insert v) he
      _ = B := insert_erase hB.2.1
  · intro Z hZ
    simp only [mem_filter, pedges, mem_powerset] at hZ
    rcases hZ with ⟨⟨hZF, he, hc, hne⟩, hq⟩
    let W := (X.erase v).filter (fun w => proj u v w ∈ Z)
    have hW : W ⊆ X.erase v := filter_subset _ _
    have hvW : v ∉ W := fun hv => (mem_erase.mp (hW hv)).1 rfl
    have himg : W.image (proj u v) = Z := by
      apply Subset.antisymm
      · intro z hz
        rcases mem_image.mp hz with ⟨w, hw, rfl⟩
        exact (mem_filter.mp hw).2
      · intro z hz
        rcases mem_image.mp (hZF hz) with ⟨w, hw, hwz⟩
        exact mem_image.mpr ⟨w, mem_filter.mpr ⟨hw, by simpa [hwz] using hz⟩, hwz⟩
    have hcW : 2 ≤ W.card := by
      rw [← hcard hW, himg]
      exact hc
    have hWne : W.Nonempty := card_pos.mp (by omega)
    have heX : IsExp X (insert v W) :=
      (isExp_fig_iff hX hs hW hWne).mpr (by simpa [himg] using he)
    have herase : (insert v W).erase v = W := by simp [hvW]
    refine ⟨insert v W, ?_, ?_⟩
    · simp only [mem_filter, facets, mem_powerset]
      refine ⟨⟨?_, heX, ?_, ?_⟩, mem_insert_self _ _, ?_⟩
      · intro w hw
        rcases mem_insert.mp hw with rfl | hw
        · exact hs.1
        · exact mem_of_mem_erase (hW hw)
      · rw [card_insert_of_notMem hvW]
        omega
      · intro hfull
        apply hne
        calc
          Z = W.image (proj u v) := himg.symm
          _ = ((insert v W).erase v).image (proj u v) := by rw [herase]
          _ = fig X u v := by rw [hfull]; rfl
      · intro w hw hwv
        exact hq _ (mem_filter.mp ((mem_insert.mp hw).resolve_left hwv)).2
    · rw [herase, himg]

/-- Differences of distinct points of a finite set. -/
def offDiff (S : Finset E3) : Finset E3 :=
  ((S ×ˢ S).filter (fun p => p.1 ≠ p.2)).image (fun p => p.1 - p.2)

lemma zero_not_mem_offDiff (S : Finset E3) : (0 : E3) ∉ offDiff S := by
  intro h
  obtain ⟨p, hp, hp0⟩ := mem_image.1 h
  exact (mem_filter.1 hp).2 (sub_eq_zero.mp hp0)

lemma sub_mem_offDiff {S : Finset E3} {a b : E3} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    a - b ∈ offDiff S :=
  mem_image.2 ⟨(a, b), mem_filter.2 ⟨mem_product.2 ⟨ha, hb⟩, hab⟩, rfl⟩

lemma convexPos_mono {X F : Finset E3} (hX : ConvexPos X) (hF : F ⊆ X) : ConvexPos F := by
  intro x hx
  obtain ⟨u, hu⟩ := hX x (hF hx)
  exact ⟨u, fun y hy hyx => hu y (hF hy) hyx⟩

/-- A planar set has at least three points. -/
lemma three_le_card_of_planar {Y : Finset E3} {n : E3} (hY : Planar Y n) : 3 ≤ Y.card := by
  obtain ⟨a, ha, b, hb, c, hc, hdet⟩ := hY.wide
  have hab : a ≠ b := by
    rintro rfl
    apply hdet
    simp only [det3, sub_self, PiLp.zero_apply]
    ring
  have hac : a ≠ c := by
    rintro rfl
    apply hdet
    simp only [det3, sub_self, PiLp.zero_apply]
    ring
  have hbc : b ≠ c := by
    rintro rfl
    apply hdet
    simp only [det3]
    ring
  have hsub : ({a, b, c} : Finset E3) ⊆ Y := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have h := card_le_card hsub
  rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc] at h
  exact h

/-! ## Part 4. The sweep -/

/-- A sweep direction: `c` separates the points of `X` and the points of every vertex figure. -/
theorem exists_sweep {X : Finset E3} (hX : ConvexPos X) (U : E3 → E3)
    (hU : ∀ v ∈ X, Strict X (U v) v) :
    ∃ c : E3, Set.InjOn (fun x => ⟪c, x⟫) (X : Set E3) ∧
      ∀ v ∈ X, Set.InjOn (fun y => ⟪c, y⟫) (fig X (U v) v : Set E3) := by
  classical
  have h0 : (0 : E3) ∉ offDiff X ∪ X.biUnion (fun v => offDiff (fig X (U v) v)) := by
    intro h
    rcases mem_union.1 h with h | h
    · exact zero_not_mem_offDiff X h
    · obtain ⟨v, -, h⟩ := mem_biUnion.1 h
      exact zero_not_mem_offDiff _ h
  obtain ⟨c, hc⟩ := exists_generic _ h0
  have key : ∀ S : Finset E3, offDiff S ⊆ offDiff X ∪ X.biUnion (fun v => offDiff (fig X (U v) v)) →
      Set.InjOn (fun x => ⟪c, x⟫) (S : Set E3) := by
    intro S hS a ha b hb hab
    by_contra hne
    apply hc _ (hS (sub_mem_offDiff ha hb hne))
    simp only at hab
    rw [inner_sub_right, hab, sub_self]
  refine ⟨c, key X subset_union_left, fun v hv => key _ ?_⟩
  intro x hx
  exact mem_union_right _ (mem_biUnion.2 ⟨v, hv, hx⟩)

/-- Counting a family of nonempty subsets of `X` by their highest points. -/
theorem card_eq_sum_top {X : Finset E3} (S : Finset (Finset E3)) (c : E3)
    (hinj : Set.InjOn (fun x => ⟪c, x⟫) (X : Set E3)) (hS : ∀ Z ∈ S, Z.Nonempty ∧ Z ⊆ X) :
    S.card = ∑ v ∈ X, (S.filter (fun Z => v ∈ Z ∧ ∀ w ∈ Z, w ≠ v → ⟪c, w⟫ < ⟪c, v⟫)).card := by
  classical
  have htop : ∀ Z ∈ S, ∃ v, (v ∈ Z ∧ ∀ w ∈ Z, w ≠ v → ⟪c, w⟫ < ⟪c, v⟫) ∧
      ∀ v', (v' ∈ Z ∧ ∀ w ∈ Z, w ≠ v' → ⟪c, w⟫ < ⟪c, v'⟫) → v' = v := by
    intro Z hZ
    obtain ⟨hne, hsub⟩ := hS Z hZ
    obtain ⟨v, hv, hmax⟩ := Z.exists_max_image (fun z => ⟪c, z⟫) hne
    refine ⟨v, ⟨hv, fun w hw hwv => lt_of_le_of_ne (hmax w hw)
      (fun h => hwv (hinj (hsub hw) (hsub hv) h))⟩, ?_⟩
    rintro v' ⟨hv', hmax'⟩
    by_contra hne'
    have h1 := hmax' v hv (Ne.symm hne')
    have h2 := hmax v' hv'
    linarith
  rw [card_eq_sum_ones S]
  simp only [card_filter]
  rw [Finset.sum_comm]
  refine sum_congr rfl (fun Z hZ => ?_)
  obtain ⟨v, hvP, huniq⟩ := htop Z hZ
  rw [sum_eq_single v]
  · rw [if_pos hvP]
  · intro b _ hbv
    rw [if_neg]
    intro hb'
    exact hbv (huniq b hb')
  · intro hvX
    exact absurd ((hS Z hZ).2 hvP.1) hvX

/-- The local count at a vertex: `1 - (edges down from v) + (facets topped at v)` is `1` at the highest and at
the lowest vertex and `0` elsewhere. -/
theorem local_count {X : Finset E3} {u v c : E3} (hX : ConvexPos X) (hN : NonCoplanar X)
    (hs : Strict X u v) (hinj : Set.InjOn (fun x => ⟪c, x⟫) (X : Set E3))
    (hinjF : Set.InjOn (fun y => ⟪c, y⟫) (fig X u v : Set E3)) :
    (1 : ℤ) - ((edges X).filter (fun Z => v ∈ Z ∧ ∀ w ∈ Z, w ≠ v → ⟪c, w⟫ < ⟪c, v⟫)).card +
        ((facets X).filter (fun Z => v ∈ Z ∧ ∀ w ∈ Z, w ≠ v → ⟪c, w⟫ < ⟪c, v⟫)).card =
      (if ∀ w ∈ X, ⟪c, w⟫ ≤ ⟪c, v⟫ then 1 else 0) + (if ∀ w ∈ X, ⟪c, v⟫ ≤ ⟪c, w⟫ then 1 else 0) := by
  let Y := fig X u v
  let D := ((pverts Y).filter (fun y => ⟪c, y⟫ < ⟪c, v⟫)).card
  let B := ((pedges Y).filter (fun Z => ∀ z ∈ Z, ⟪c, z⟫ < ⟪c, v⟫)).card
  let k := (pverts Y).card
  have hP : Planar Y u := fig_planar hN hs
  have hY : Y.Nonempty := by
    obtain ⟨a, ha, b, hb, d, hd, hwide⟩ := hP.wide
    exact ⟨a, ha⟩
  have hsub : pverts Y ⊆ Y := filter_subset _ _
  have hlev : ∀ y ∈ Y, ⟪c, y⟫ ≠ ⟪c, v⟫ := by
    intro y hy
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hy
    obtain ⟨hwv, hwX⟩ := mem_erase.mp hw
    intro heq
    exact hwv (hinj hwX hs.1 ((proj_eq_iff (hs.2 w hwX hwv)).mp heq))
  have hpred (Z : Finset E3) (hZ : Z ⊆ X) :
      (v ∈ Z ∧ ∀ w ∈ Z, w ≠ v → ⟪c, w⟫ < ⟪c, v⟫) ↔
      (v ∈ Z ∧ ∀ w ∈ Z, w ≠ v → ⟪c, proj u v w⟫ < ⟪c, v⟫) := by
    constructor
    · intro h
      exact ⟨h.1, fun w hw hne => (proj_lt_iff (hs.2 w (hZ hw) hne)).mpr (h.2 w hw hne)⟩
    · intro h
      exact ⟨h.1, fun w hw hne => (proj_lt_iff (hs.2 w (hZ hw) hne)).mp (h.2 w hw hne)⟩
  have he : ((edges X).filter (fun Z => v ∈ Z ∧
      ∀ w ∈ Z, w ≠ v → ⟪c, w⟫ < ⟪c, v⟫)).card = D := by
    calc
      _ = ((edges X).filter (fun Z => v ∈ Z ∧
          ∀ w ∈ Z, w ≠ v → ⟪c, proj u v w⟫ < ⟪c, v⟫)).card := by
        congr 1
        apply filter_congr
        intro Z hZ
        exact hpred Z (mem_powerset.mp (mem_filter.mp hZ).1)
      _ = D := fig_edges_filter hX hN hs (fun y => ⟪c, y⟫ < ⟪c, v⟫)
  have hf : ((facets X).filter (fun Z => v ∈ Z ∧
      ∀ w ∈ Z, w ≠ v → ⟪c, w⟫ < ⟪c, v⟫)).card = B := by
    calc
      _ = ((facets X).filter (fun Z => v ∈ Z ∧
          ∀ w ∈ Z, w ≠ v → ⟪c, proj u v w⟫ < ⟪c, v⟫)).card := by
        congr 1
        apply filter_congr
        intro Z hZ
        exact hpred Z (mem_powerset.mp (mem_filter.mp hZ).1)
      _ = B := fig_facets_filter hX hN hs (fun y => ⟪c, y⟫ < ⟪c, v⟫)
  have hcount := hP.count_below c ⟪c, v⟫
    (fun a ha b hb hab => hinjF (hsub ha) (hsub hb) hab)
    (fun y hy => hlev y (hsub hy))
  have hk : 0 < k := by
    obtain ⟨y, hy, hv, hm⟩ := exists_vert_max hY c
    exact card_pos.mpr ⟨y, mem_filter.mpr ⟨hy, hv⟩⟩
  have htop : D = k ↔ ∀ w ∈ X, ⟪c, w⟫ ≤ ⟪c, v⟫ := by
    constructor
    · intro hD
      have hall : ∀ y ∈ pverts Y, ⟪c, y⟫ < ⟪c, v⟫ := card_filter_eq_iff.mp hD
      obtain ⟨y, hy, hv, hm⟩ := exists_vert_max hY c
      have hyl := hall y (mem_filter.mpr ⟨hy, hv⟩)
      intro w hw
      by_cases hwv : w = v
      · subst w
        exact le_rfl
      · have hp : proj u v w ∈ Y := mem_image.mpr ⟨w, mem_erase.mpr ⟨hwv, hw⟩, rfl⟩
        exact ((proj_lt_iff (hs.2 w hw hwv)).mp (lt_of_le_of_lt (hm _ hp) hyl)).le
    · intro htop
      apply card_filter_eq_iff.mpr
      intro y hy
      obtain ⟨w, hw, rfl⟩ := mem_image.mp (hsub hy)
      obtain ⟨hwv, hwX⟩ := mem_erase.mp hw
      apply (proj_lt_iff (hs.2 w hwX hwv)).mpr
      exact lt_of_le_of_ne (htop w hwX) (fun heq => hwv (hinj hwX hs.1 heq))
  have hbot : D = 0 ↔ ∀ w ∈ X, ⟪c, v⟫ ≤ ⟪c, w⟫ := by
    constructor
    · intro hD
      have hall : ∀ y ∈ pverts Y, ¬ ⟪c, y⟫ < ⟪c, v⟫ := card_filter_eq_zero_iff.mp hD
      obtain ⟨y, hy, hv, hm⟩ := exists_vert_max hY (-c)
      have hyl : ⟪c, v⟫ < ⟪c, y⟫ :=
        lt_of_le_of_ne (le_of_not_gt (hall y (mem_filter.mpr ⟨hy, hv⟩)))
          (Ne.symm (hlev y hy))
      intro w hw
      by_cases hwv : w = v
      · subst w
        exact le_rfl
      · have hp : proj u v w ∈ Y := mem_image.mpr ⟨w, mem_erase.mpr ⟨hwv, hw⟩, rfl⟩
        have hmin := hm _ hp
        simp only [inner_neg_left] at hmin
        have hnot : ¬ ⟪c, proj u v w⟫ < ⟪c, v⟫ := by linarith
        exact le_of_not_gt (fun hlt => hnot ((proj_lt_iff (hs.2 w hw hwv)).mpr hlt))
    · intro hbot
      apply card_filter_eq_zero_iff.mpr
      intro y hy
      obtain ⟨w, hw, rfl⟩ := mem_image.mp (hsub hy)
      obtain ⟨hwv, hwX⟩ := mem_erase.mp hw
      intro hlt
      exact (not_lt_of_ge (hbot w hwX)) ((proj_lt_iff (hs.2 w hwX hwv)).mp hlt)
  have hDle : D ≤ k := card_filter_le _ _
  rw [he, hf]
  by_cases ht : ∀ w ∈ X, ⟪c, w⟫ ≤ ⟪c, v⟫
  · have hD : D = k := htop.mpr ht
    have hB : B = k := (hcount.2.1 hD).trans hP.card_pverts_eq.symm
    have hn : ¬ ∀ w ∈ X, ⟪c, v⟫ ≤ ⟪c, w⟫ := by
      intro hb
      have := hbot.mpr hb
      omega
    simp only [if_pos ht, if_neg hn]
    rw [hD, hB]
    omega
  · by_cases hb : ∀ w ∈ X, ⟪c, v⟫ ≤ ⟪c, w⟫
    · have hD : D = 0 := hbot.mpr hb
      have hB : B = 0 := hcount.1 hD
      simp only [if_neg ht, if_pos hb]
      rw [hD, hB]
      norm_num
    · have hDpos : 0 < D := Nat.pos_of_ne_zero (fun hz => hb (hbot.mp hz))
      have hDlt : D < k := lt_of_le_of_ne hDle (fun heq => ht (htop.mp heq))
      have hB : B + 1 = D := hcount.2.2 hDpos hDlt
      simp only [if_neg ht, if_neg hb]
      omega

/-- **Euler's formula** for a finite point set in convex position spanning `ℝ³`:
`V - E + F = 2`, with edges and facets its exposed subsets of dimension one and two. -/
theorem euler_finset {X : Finset E3} (hX : ConvexPos X) (hN : NonCoplanar X) :
    (X.card : ℤ) - (edges X).card + (facets X).card = 2 := by
  classical
  let U : E3 → E3 := fun v => if h : v ∈ X then Classical.choose (hX v h) else 0
  have hU : ∀ v ∈ X, Strict X (U v) v := by
    intro v hv
    refine ⟨hv, fun w hw hwv => ?_⟩
    simp only [U, dif_pos hv]
    exact Classical.choose_spec (hX v hv) w hw hwv
  obtain ⟨c, hcX, hcF⟩ := exists_sweep hX U hU
  have hloc := fun v (hv : v ∈ X) => local_count hX hN (hU v hv) hcX (hcF v hv)
  have hE := card_eq_sum_top (edges X) c hcX (fun Z hZ => by
    simp only [edges, mem_filter, mem_powerset] at hZ
    exact ⟨card_pos.mp (by omega), hZ.1⟩)
  have hF := card_eq_sum_top (facets X) c hcX (fun Z hZ => by
    simp only [facets, mem_filter, mem_powerset] at hZ
    exact ⟨card_pos.mp (by omega), hZ.1⟩)
  have hXne : X.Nonempty := by
    obtain ⟨a, ha, -⟩ := hN
    exact ⟨a, ha⟩
  have hmax1 : ∑ v ∈ X, (if ∀ w ∈ X, ⟪c, w⟫ ≤ ⟪c, v⟫ then (1 : ℤ) else 0) = 1 := by
    obtain ⟨m, hm, hmax⟩ := X.exists_max_image (fun z => ⟪c, z⟫) hXne
    rw [sum_eq_single m]
    · rw [if_pos hmax]
    · intro b hb hbm
      rw [if_neg]
      intro hb'
      exact hbm (hcX hb hm (le_antisymm (hmax b hb) (hb' m hm)))
    · intro hmX; exact absurd hm hmX
  have hmin1 : ∑ v ∈ X, (if ∀ w ∈ X, ⟪c, v⟫ ≤ ⟪c, w⟫ then (1 : ℤ) else 0) = 1 := by
    obtain ⟨m, hm, hmin⟩ := X.exists_min_image (fun z => ⟪c, z⟫) hXne
    rw [sum_eq_single m]
    · rw [if_pos hmin]
    · intro b hb hbm
      rw [if_neg]
      intro hb'
      exact hbm (hcX hb hm (le_antisymm (hb' m hm) (hmin b hb)))
    · intro hmX; exact absurd hm hmX
  calc (X.card : ℤ) - (edges X).card + (facets X).card
      = ∑ v ∈ X, ((1 : ℤ) -
          ((edges X).filter (fun Z => v ∈ Z ∧ ∀ w ∈ Z, w ≠ v → ⟪c, w⟫ < ⟪c, v⟫)).card +
          ((facets X).filter (fun Z => v ∈ Z ∧ ∀ w ∈ Z, w ≠ v → ⟪c, w⟫ < ⟪c, v⟫)).card) := by
        rw [hE, hF]
        push_cast
        rw [sum_add_distrib, sum_sub_distrib]
        simp
    _ = ∑ v ∈ X, ((if ∀ w ∈ X, ⟪c, w⟫ ≤ ⟪c, v⟫ then (1 : ℤ) else 0) +
          (if ∀ w ∈ X, ⟪c, v⟫ ≤ ⟪c, w⟫ then (1 : ℤ) else 0)) := sum_congr rfl hloc
    _ = 2 := by rw [sum_add_distrib, hmax1, hmin1]; norm_num

/-! ## Part 5. Convex polyhedra as sets (the definitions of `Polytopes3D`, copied verbatim) -/

/-- A convex polyhedron: the convex hull of finitely many points of `ℝ³`, with nonempty interior. -/
def IsConvexPolyhedron (P : Set E3) : Prop :=
  ∃ S : Finset E3, P = convexHull ℝ (S : Set E3) ∧ (interior P).Nonempty

/-- `F` is the face of `P` cut out by a supporting plane: the points of `P` where the nonzero linear
functional `x ↦ ⟪u, x⟫` attains its maximum over `P`. -/
def IsSupportedFace (P F : Set E3) : Prop :=
  ∃ u : E3, u ≠ 0 ∧ F = {x ∈ P | ∀ y ∈ P, ⟪u, y⟫ ≤ ⟪u, x⟫}

/-- A facet of `P`: a face cut out by a supporting plane whose affine span is two-dimensional. -/
def IsFacet (P F : Set E3) : Prop :=
  IsSupportedFace P F ∧ Module.finrank ℝ (vectorSpan ℝ F) = 2

/-- An edge of `P`: a face cut out by a supporting plane whose affine span is a line. -/
def IsEdge (P F : Set E3) : Prop :=
  IsSupportedFace P F ∧ Module.finrank ℝ (vectorSpan ℝ F) = 1

/-- The face of `P` exposed by the vector `u`. -/
def expo (P : Set E3) (u : E3) : Set E3 := {x ∈ P | ∀ y ∈ P, ⟪u, y⟫ ≤ ⟪u, x⟫}

/-- Faces of a polytope are polytopes: the face of `convexHull S` exposed by `u` is the convex hull of the points
of `S` where `⟪u, ·⟫` is maximal. -/
lemma expo_convexHull (S : Finset E3) (u : E3) :
    expo (convexHull ℝ (S : Set E3)) u =
      convexHull ℝ ((S.filter (fun p => ∀ q ∈ S, ⟪u, q⟫ ≤ ⟪u, p⟫) : Finset E3) : Set E3) := by
  classical
  let F : Finset E3 := S.filter (fun p => ∀ q ∈ S, ⟪u, q⟫ ≤ ⟪u, p⟫)
  have hhalf (m : ℝ) : Convex ℝ {z : E3 | ⟪u, z⟫ ≤ m} := by
    intro v hv w hw a b ha hb hab
    simp only [Set.mem_ofPred_eq, inner_add_right, real_inner_smul_right] at *
    have h := add_le_add (mul_le_mul_of_nonneg_left hv ha)
      (mul_le_mul_of_nonneg_left hw hb)
    calc
      a * ⟪u, v⟫ + b * ⟪u, w⟫ ≤ a * m + b * m := h
      _ = m := by rw [← add_mul, hab, one_mul]
  have hcv : Convex ℝ (expo (convexHull ℝ (S : Set E3)) u) := by
    intro v hv w hw a b ha hb hab
    refine ⟨(convex_convexHull ℝ _) hv.1 hw.1 ha hb hab, ?_⟩
    intro z hz
    simp only [inner_add_right, real_inner_smul_right]
    have h := add_le_add (mul_le_mul_of_nonneg_left (hv.2 z hz) ha)
      (mul_le_mul_of_nonneg_left (hw.2 z hz) hb)
    calc
      ⟪u, z⟫ = a * ⟪u, z⟫ + b * ⟪u, z⟫ := by rw [← add_mul, hab, one_mul]
      _ ≤ a * ⟪u, v⟫ + b * ⟪u, w⟫ := h
  change expo (convexHull ℝ (S : Set E3)) u = convexHull ℝ (F : Set E3)
  apply Set.Subset.antisymm
  · intro x hx
    let T : Set E3 := {z | ⟪u, z⟫ ≤ ⟪u, x⟫ ∧
      (⟪u, z⟫ = ⟪u, x⟫ → z ∈ convexHull ℝ (F : Set E3))}
    have hST : (S : Set E3) ⊆ T := by
      intro z hz
      refine ⟨hx.2 z (subset_convexHull ℝ _ hz), ?_⟩
      intro he
      apply subset_convexHull ℝ _
      change z ∈ F
      refine Finset.mem_filter.mpr ⟨hz, ?_⟩
      intro q hq
      rw [he]
      exact hx.2 q (subset_convexHull ℝ _ hq)
    have hT : Convex ℝ T := by
      apply convex_iff_forall_pos.mpr
      intro v hv w hw a b ha hb hab
      have hvle : ⟪u, v⟫ ≤ ⟪u, x⟫ := hv.1
      have hwle : ⟪u, w⟫ ≤ ⟪u, x⟫ := hw.1
      refine ⟨(hhalf ⟪u, x⟫) hvle hwle ha.le hb.le hab, ?_⟩
      intro he
      simp only [inner_add_right, real_inner_smul_right] at he
      have hM : a * ⟪u, x⟫ + b * ⟪u, x⟫ = ⟪u, x⟫ := by
        rw [← add_mul, hab, one_mul]
      have hvEq : ⟪u, v⟫ = ⟪u, x⟫ := by
        apply le_antisymm hvle
        apply (mul_le_mul_iff_right₀ ha).mp
        have hw' := mul_le_mul_of_nonneg_left hwle hb.le
        linarith only [he, hM, hw']
      have hwEq : ⟪u, w⟫ = ⟪u, x⟫ := by
        apply le_antisymm hwle
        apply (mul_le_mul_iff_right₀ hb).mp
        have hv' := mul_le_mul_of_nonneg_left hvle ha.le
        linarith only [he, hM, hv']
      exact (convex_convexHull ℝ _) (hv.2 hvEq) (hw.2 hwEq) ha.le hb.le hab
    exact (convexHull_min hST hT hx.1).2 rfl
  · apply convexHull_min _ hcv
    intro p hp
    obtain ⟨hpS, hpmax⟩ := Finset.mem_filter.mp hp
    refine ⟨subset_convexHull ℝ _ hpS, ?_⟩
    exact convexHull_min (fun q hq => hpmax q hq) (hhalf ⟪u, p⟫)

/-- A convex polyhedron is the convex hull of its vertices. -/
lemma convexHull_extremePoints_eq {P : Set E3} (hP : IsConvexPolyhedron P) :
    convexHull ℝ (Set.extremePoints ℝ P) = P := by
  obtain ⟨S, rfl, _⟩ := hP
  have hfin : (Set.extremePoints ℝ (convexHull ℝ (S : Set E3))).Finite :=
    S.finite_toSet.subset extremePoints_convexHull_subset
  have hclosed := (hfin.isCompact_convexHull ℝ).isClosed
  rw [← hclosed.closure_eq]
  exact closure_convexHull_extremePoints (S.finite_toSet.isCompact_convexHull ℝ)
    (convex_convexHull ℝ _)

/-- The vertices of `P` as a finset (empty if there are infinitely many extreme points). -/
def vset (P : Set E3) : Finset E3 :=
  if h : (Set.extremePoints ℝ P).Finite then h.toFinset else ∅

lemma vset_coe {P : Set E3} (hP : IsConvexPolyhedron P) :
    (vset P : Set E3) = Set.extremePoints ℝ P := by
  obtain ⟨S, rfl, _⟩ := hP
  have hfin : (Set.extremePoints ℝ (convexHull ℝ (S : Set E3))).Finite :=
    S.finite_toSet.subset extremePoints_convexHull_subset
  unfold vset
  rw [dif_pos hfin]
  exact hfin.coe_toFinset

lemma convexHull_vset {P : Set E3} (hP : IsConvexPolyhedron P) :
    convexHull ℝ (vset P : Set E3) = P := by
  rw [vset_coe hP]
  exact convexHull_extremePoints_eq hP

/-- The vertices of a convex polyhedron are in convex position. -/
lemma convexPos_vset {P : Set E3} (hP : IsConvexPolyhedron P) : ConvexPos (vset P) := by
  intro x hx
  have hxext : x ∈ Set.extremePoints ℝ P := by
    rw [← vset_coe hP]
    exact hx
  have hsub : convexHull ℝ ((vset P).erase x : Set E3) ⊆ P := by
    calc
      convexHull ℝ ((vset P).erase x : Set E3) ⊆
          convexHull ℝ (vset P : Set E3) := by
        apply convexHull_mono
        intro y hy
        exact (Finset.mem_erase.mp hy).2
      _ = P := convexHull_vset hP
  have hnot : x ∉ convexHull ℝ ((vset P).erase x : Set E3) := by
    intro hmem
    have hext := inter_extremePoints_subset_extremePoints_of_subset hsub ⟨hmem, hxext⟩
    have hxerase : x ∈ ((vset P).erase x : Set E3) :=
      extremePoints_convexHull_subset hext
    exact (Finset.mem_erase.mp hxerase).1 rfl
  obtain ⟨f, a, hf, ha⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ ((vset P).erase x : Set E3))
    (((vset P).erase x).finite_toSet.isCompact_convexHull ℝ).isClosed hnot
  refine ⟨(InnerProductSpace.toDual ℝ E3).symm f, ?_⟩
  intro y hy hyx
  simp only [InnerProductSpace.toDual_symm_apply]
  exact (hf y (subset_convexHull ℝ _ (Finset.mem_erase.mpr ⟨hyx, hy⟩))).trans ha

namespace CodexW39254

lemma hull_zero {S : Set E3} {f : E3 → ℝ}
    (hf : ∀ x y : E3, ∀ s t : ℝ, s + t = 1 →
      f (s • x + t • y) = s * f x + t * f y)
    (hz : ∀ x ∈ S, f x = 0) : ∀ x ∈ convexHull ℝ S, f x = 0 := by
  apply convexHull_min hz
  intro x hx y hy s t hs ht hst
  change f (s • x + t • y) = 0
  rw [hf x y s t hst, hx, hy, mul_zero, mul_zero, add_zero]

lemma hull_flat {S : Set E3}
    (h : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
      det3 (b - a) (c - a) (d - a) = 0) :
    ∀ a ∈ convexHull ℝ S, ∀ b ∈ convexHull ℝ S,
      ∀ c ∈ convexHull ℝ S, ∀ d ∈ convexHull ℝ S,
        det3 (b - a) (c - a) (d - a) = 0 := by
  intro a ha b hb c hc d hd
  refine CodexW39254.hull_zero
    (f := fun a => det3 (b - a) (c - a) (d - a)) ?_ ?_ a ha
  · intro x y s t hst
    have ht : t = 1 - s := by linarith
    subst t
    simp only [det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · intro a ha
    refine CodexW39254.hull_zero
      (f := fun b => det3 (b - a) (c - a) (d - a)) ?_ ?_ b hb
    · intro x y s t hst
      have ht : t = 1 - s := by linarith
      subst t
      simp only [det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    · intro b hb
      refine CodexW39254.hull_zero
        (f := fun c => det3 (b - a) (c - a) (d - a)) ?_ ?_ c hc
      · intro x y s t hst
        have ht : t = 1 - s := by linarith
        subst t
        simp only [det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      · intro c hc
        refine CodexW39254.hull_zero
          (f := fun d => det3 (b - a) (c - a) (d - a)) ?_ ?_ d hd
        · intro x y s t hst
          have ht : t = 1 - s := by linarith
          subst t
          simp only [det3, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        · exact h a ha b hb c hc

end CodexW39254

/-- The vertices of a convex polyhedron are not coplanar (its interior is nonempty). -/
lemma nonCoplanar_vset {P : Set E3} (hP : IsConvexPolyhedron P) : NonCoplanar (vset P) := by
  by_contra hn
  have hz : ∀ a ∈ (vset P : Set E3), ∀ b ∈ (vset P : Set E3),
      ∀ c ∈ (vset P : Set E3), ∀ d ∈ (vset P : Set E3),
        det3 (b - a) (c - a) (d - a) = 0 := by
    intro a ha b hb c hc d hd
    by_contra h
    exact hn ⟨a, ha, b, hb, c, hc, d, hd, h⟩
  have hflat := CodexW39254.hull_flat hz
  rw [convexHull_vset hP] at hflat
  obtain ⟨S, hS, x, hx⟩ := hP
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hpt (i : Fin 3) : x + (PiLp.single 2 i (r / 2) : E3) ∈ P := by
    apply hball
    simp only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left,
      PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    linarith
  have he := hflat x (interior_subset hx)
    (x + (PiLp.single 2 0 (r / 2) : E3)) (hpt 0)
    (x + (PiLp.single 2 1 (r / 2) : E3)) (hpt 1)
    (x + (PiLp.single 2 2 (r / 2) : E3)) (hpt 2)
  simp [det3, PiLp.single_apply] at he
  exact (ne_of_gt hr) he

namespace CodexW58135

lemma span_hull (Z : Finset E3) :
    vectorSpan ℝ (convexHull ℝ (Z : Set E3)) = vectorSpan ℝ (Z : Set E3) := by
  rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]

lemma strict_half (u : E3) (r : ℝ) : Convex ℝ {z : E3 | ⟪u, z⟫ < r} := by
  apply convex_iff_forall_pos.mpr
  intro a ha b hb t s ht hs hts
  simp only [Set.mem_ofPred_eq, inner_add_right, real_inner_smul_right] at *
  calc
    t * ⟪u, a⟫ + s * ⟪u, b⟫ < t * r + s * r :=
      add_lt_add (mul_lt_mul_of_pos_left ha ht) (mul_lt_mul_of_pos_left hb hs)
    _ = r := by rw [← add_mul, hts, one_mul]

lemma hull_mem {X Z : Finset E3} (hX : ConvexPos X) (hZ : Z ⊆ X)
    {x : E3} (hx : x ∈ X) : x ∈ convexHull ℝ (Z : Set E3) ↔ x ∈ Z := by
  refine ⟨?_, fun h => subset_convexHull ℝ (Z : Set E3) h⟩
  intro hh
  by_contra hn
  obtain ⟨u, hu⟩ := hX x hx
  have hs : (Z : Set E3) ⊆ {y : E3 | ⟪u, y⟫ < ⟪u, x⟫} := by
    intro y hy
    exact hu y (hZ hy) (fun he => hn (he ▸ hy))
  exact (lt_irrefl ⟪u, x⟫) (convexHull_min hs (strict_half u _) hh)

lemma no_middle {X : Finset E3} (hX : ConvexPos X) {a b c : E3}
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hab : a ≠ b) (hcb : c ≠ b) :
    ¬ Wbtw ℝ a b c := by
  intro hw
  obtain ⟨u, hu⟩ := hX b hb
  have hh := (strict_half u ⟪u, b⟫).segment_subset (hu a ha hab) (hu c hc hcb)
    hw.mem_segment
  exact (lt_irrefl ⟪u, b⟫) hh

lemma dim_card {X Z : Finset E3} (hX : ConvexPos X) (hZ : Z ⊆ X) :
    Module.finrank ℝ (vectorSpan ℝ (convexHull ℝ (Z : Set E3))) = 1 ↔ Z.card = 2 := by
  rw [span_hull]
  constructor
  · intro hd
    have hlo : 1 < Z.card := by
      by_contra hn
      have hs := Finset.card_le_one_iff_subsingleton.mp (Nat.le_of_not_gt hn)
      rw [vectorSpan_of_subsingleton ℝ hs] at hd
      simp at hd
    have hhi : Z.card ≤ 2 := by
      by_contra hn
      obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
        Finset.two_lt_card_iff.mp (Nat.lt_of_not_ge hn)
      have hcol : Collinear ℝ (Z : Set E3) := collinear_iff_finrank_le_one.mpr hd.le
      have hsub : ({a, b, c} : Set E3) ⊆ (Z : Set E3) := by
        intro x hx
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      rcases (hcol.subset hsub).wbtw_or_wbtw_or_wbtw with h | h | h
      · exact no_middle hX (hZ ha) (hZ hb) (hZ hc) hab hbc.symm h
      · exact no_middle hX (hZ hb) (hZ hc) (hZ ha) hbc hac h
      · exact no_middle hX (hZ hc) (hZ ha) (hZ hb) hac.symm hab.symm h
    omega
  · intro h
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp h
    rw [Finset.coe_pair, vectorSpan_pair]
    exact finrank_span_singleton (sub_ne_zero.mpr hab)

lemma not_two {X : Finset E3} (hN : NonCoplanar X) : X.card ≠ 2 := by
  intro h
  obtain ⟨p, q, hpq, rfl⟩ := Finset.card_eq_two.mp h
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hn⟩ := hN
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc hd
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> rcases hd with rfl | rfl <;>
    simp [det3, PiLp.sub_apply] at hn <;> ring_nf at hn <;> contradiction

end CodexW58135

/-- The edges of a convex polyhedron are the hulls of the edges of its vertex set. -/
lemma ncard_isEdge {P : Set E3} (hP : IsConvexPolyhedron P) :
    {F : Set E3 | IsEdge P F}.ncard = (edges (vset P)).card := by
  let X := vset P
  have hX : ConvexPos X := convexPos_vset hP
  have hN : NonCoplanar X := nonCoplanar_vset hP
  have hp : P = convexHull ℝ (X : Set E3) := (convexHull_vset hP).symm
  let f : Finset E3 → Set E3 := fun Z => convexHull ℝ (Z : Set E3)
  have heq : {F : Set E3 | IsEdge P F} = f '' (edges X : Set (Finset E3)) := by
    ext F
    constructor
    · rintro ⟨⟨u, hu, hF⟩, hd⟩
      have hf : F = convexHull ℝ (ex X u : Set E3) := by
        rw [hF, hp]
        exact expo_convexHull X u
      refine ⟨ex X u, ?_, hf.symm⟩
      simp only [Finset.mem_coe, edges, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨ex_subset X u, ⟨u, rfl⟩, ?_⟩
      apply (CodexW58135.dim_card hX (ex_subset X u)).mp
      rw [← hf]
      exact hd
    · rintro ⟨Z, hZ, rfl⟩
      obtain ⟨hsub, ⟨u, hu⟩, hcard⟩ :=
        (show Z ⊆ X ∧ IsExp X Z ∧ Z.card = 2 by
          simpa only [Finset.mem_coe, edges, Finset.mem_filter, Finset.mem_powerset] using hZ)
      have hune : u ≠ 0 := by
        intro hzero
        have he : Z = X := by simpa [ex, hzero] using hu
        exact CodexW58135.not_two hN (he ▸ hcard)
      refine ⟨⟨u, hune, ?_⟩, (CodexW58135.dim_card hX hsub).mpr hcard⟩
      change convexHull ℝ (Z : Set E3) = expo P u
      rw [hp, expo_convexHull]
      simpa only [ex] using congrArg (fun W : Finset E3 => convexHull ℝ (W : Set E3)) hu
  have hinj : Set.InjOn f (edges X : Set (Finset E3)) := by
    intro A hA B hB he
    change convexHull ℝ (A : Set E3) = convexHull ℝ (B : Set E3) at he
    have ha : A ⊆ X := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
    have hb : B ⊆ X := Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1
    apply Finset.Subset.antisymm
    · intro x hx
      apply (CodexW58135.hull_mem hX hb (ha hx)).mp
      rw [← he]
      exact subset_convexHull ℝ _ hx
    · intro x hx
      apply (CodexW58135.hull_mem hX ha (hb hx)).mp
      rw [he]
      exact subset_convexHull ℝ _ hx
  rw [heq, hinj.ncard_image, Set.ncard_coe_finset]

namespace CodexW41574

lemma hull_span (Z : Finset E3) :
    vectorSpan ℝ (convexHull ℝ (Z : Set E3)) = vectorSpan ℝ (Z : Set E3) := by
  rw [← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]

lemma hull_mem {X Z : Finset E3} (hX : ConvexPos X) (hZ : Z ⊆ X)
    {x : E3} (hx : x ∈ X) (hh : x ∈ convexHull ℝ (Z : Set E3)) : x ∈ Z := by
  by_contra hn
  obtain ⟨u, hu⟩ := hX x hx
  have hc : Convex ℝ {y : E3 | ⟪u, y⟫ < ⟪u, x⟫} :=
    (convex_Iio _).linear_preimage (innerSL ℝ u).toLinearMap
  have hs : (Z : Set E3) ⊆ {y : E3 | ⟪u, y⟫ < ⟪u, x⟫} := by
    intro y hy
    exact hu y (hZ hy) (fun he => hn (he ▸ hy))
  exact (lt_irrefl ⟪u, x⟫) (convexHull_min hs hc hh)

lemma not_between {X : Finset E3} (hX : ConvexPos X) {a b c : E3}
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X) (hab : a ≠ b) (hcb : c ≠ b)
    (h : Wbtw ℝ a b c) : False := by
  have hs : ({a, c} : Finset E3) ⊆ X := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hm : b ∈ convexHull ℝ (({a, c} : Finset E3) : Set E3) := by
    simpa only [Finset.coe_pair, convexHull_pair] using h.mem_segment
  have := CodexW41574.hull_mem hX hs hb hm
  simpa [hab.symm, hcb.symm] using this

lemma rank_lower {X : Finset E3} (hX : ConvexPos X) (h3 : 3 ≤ X.card) :
    2 ≤ Module.finrank ℝ (vectorSpan ℝ (X : Set E3)) := by
  by_contra hn
  have hr : Module.finrank ℝ (vectorSpan ℝ (X : Set E3)) ≤ 1 := by omega
  have hcol : Collinear ℝ (X : Set E3) := collinear_iff_finrank_le_one.mpr hr
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp (by omega : 2 < X.card)
  have ht : Collinear ℝ ({a, b, c} : Set E3) := hcol.subset (by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> assumption)
  rcases ht.wbtw_or_wbtw_or_wbtw with h | h | h
  · exact CodexW41574.not_between hX ha hb hc hab hbc.symm h
  · exact CodexW41574.not_between hX hb hc ha hbc hac h
  · exact CodexW41574.not_between hX hc ha hb hac.symm hab.symm h

lemma rank_card {Z : Finset E3} (hZ : Z.Nonempty)
    (hr : Module.finrank ℝ (vectorSpan ℝ (Z : Set E3)) = 2) : 3 ≤ Z.card := by
  obtain ⟨a, ha⟩ := hZ
  have hh : Module.finrank ℝ (vectorSpan ℝ (Z : Set E3)) ≤ (Z.erase a).card := by
    rw [vectorSpan_eq_span_vsub_finset_right_ne ℝ ha]
    exact (finrank_span_finset_le_card _).trans (Finset.card_image_le)
  rw [Finset.card_erase_of_mem ha] at hh
  omega

lemma rank_upper {X : Finset E3} {u : E3} (hu : u ≠ 0) (hX : X.Nonempty) :
    Module.finrank ℝ (vectorSpan ℝ (ex X u : Set E3)) ≤ 2 := by
  obtain ⟨a, ha⟩ := ex_nonempty hX u
  have hs : vectorSpan ℝ (ex X u : Set E3) ≤
      (Submodule.span ℝ ({u} : Set E3))ᗮ := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ (show a ∈ (ex X u : Set E3) from ha)]
    apply Submodule.span_le.mpr
    rintro _ ⟨b, hb, rfl⟩
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    change ⟪u, b - a⟫ = 0
    rw [inner_sub_right]
    exact sub_eq_zero.mpr (le_antisymm ((mem_ex.mp ha).2 b (mem_ex.mp hb).1)
      ((mem_ex.mp hb).2 a (mem_ex.mp ha).1))
  have hd := (Submodule.span ℝ ({u} : Set E3)).finrank_add_finrank_orthogonal
  have h1 : Module.finrank ℝ (Submodule.span ℝ ({u} : Set E3)) = 1 :=
    finrank_span_singleton hu
  have hdim : Module.finrank ℝ E3 = 3 := by simp
  have hm := Submodule.finrank_mono hs
  omega

lemma ex_proper {X : Finset E3} (hN : NonCoplanar X) {u : E3} (hu : u ≠ 0) :
    ex X u ≠ X := by
  intro heq
  have hf (a : E3) (ha : a ∈ X) (b : E3) (hb : b ∈ X) : ⟪u, b - a⟫ = 0 := by
    have ha' : a ∈ ex X u := heq.symm ▸ ha
    have hb' : b ∈ ex X u := heq.symm ▸ hb
    rw [inner_sub_right]
    exact sub_eq_zero.mpr (le_antisymm ((mem_ex.mp ha').2 b hb)
      ((mem_ex.mp hb').2 a ha))
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hdet⟩ := hN
  have hh := congrArg (fun x : E3 => ⟪u, x⟫) (cramer (b - a) (c - a) (d - a) u)
  simp only [inner_sub_right, inner_add_right, real_inner_smul_right,
    hf a ha b hb, hf a ha c hc, hf a ha d hd, mul_zero, zero_sub, zero_add,
    sub_zero, inner_zero_right, neg_eq_zero] at hh
  exact hu (inner_self_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hdet))

lemma hull_inj {X : Finset E3} (hX : ConvexPos X) {Z W : Finset E3}
    (hZ : Z ⊆ X) (hW : W ⊆ X)
    (hh : convexHull ℝ (Z : Set E3) = convexHull ℝ (W : Set E3)) : Z = W := by
  apply Finset.Subset.antisymm
  · intro x hx
    apply CodexW41574.hull_mem hX hW (hZ hx)
    rw [← hh]
    exact subset_convexHull ℝ _ hx
  · intro x hx
    apply CodexW41574.hull_mem hX hZ (hW hx)
    rw [hh]
    exact subset_convexHull ℝ _ hx

end CodexW41574

/-- The facets of a convex polyhedron are the hulls of the facets of its vertex set. -/
lemma ncard_isFacet {P : Set E3} (hP : IsConvexPolyhedron P) :
    {F : Set E3 | IsFacet P F}.ncard = (facets (vset P)).card := by
  let X := vset P
  have hX : ConvexPos X := convexPos_vset hP
  have hN : NonCoplanar X := nonCoplanar_vset hP
  have hne : X.Nonempty := by
    obtain ⟨a, ha, _⟩ := hN
    exact ⟨a, ha⟩
  have hP' : convexHull ℝ (X : Set E3) = P := convexHull_vset hP
  let f : Finset E3 → Set E3 := fun Z => convexHull ℝ (Z : Set E3)
  have heq : {F : Set E3 | IsFacet P F} = ((facets X).image f : Set (Set E3)) := by
    ext F
    constructor
    · rintro ⟨⟨u, hu, hF⟩, hr⟩
      have hF' : F = f (ex X u) := by
        change F = convexHull ℝ (ex X u : Set E3)
        rw [ex, ← expo_convexHull, hP']
        exact hF
      have hr' : Module.finrank ℝ (vectorSpan ℝ (ex X u : Set E3)) = 2 := by
        rw [hF'] at hr
        exact (CodexW41574.hull_span (ex X u)) ▸ hr
      have hm : ex X u ∈ facets X := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_powerset.mpr (ex_subset X u), ⟨u, rfl⟩, ?_, ?_⟩
        · exact CodexW41574.rank_card (ex_nonempty hne u) hr'
        · exact CodexW41574.ex_proper hN hu
      exact Finset.mem_image.mpr ⟨ex X u, hm, hF'.symm⟩
    · intro hF
      obtain ⟨Z, hZ, rfl⟩ := Finset.mem_image.mp hF
      obtain ⟨hZX, ⟨u, hZu⟩, h3, hp⟩ := Finset.mem_filter.mp hZ
      have hsub : Z ⊆ X := Finset.mem_powerset.mp hZX
      have hu : u ≠ 0 := by
        intro hz
        subst u
        apply hp
        simpa [ex] using hZu
      have hcv : ConvexPos Z := fun x hx => by
        obtain ⟨v, hv⟩ := hX x (hsub hx)
        exact ⟨v, fun y hy hxy => hv y (hsub hy) hxy⟩
      refine ⟨⟨u, hu, ?_⟩, ?_⟩
      · change convexHull ℝ (Z : Set E3) = expo P u
        rw [hZu, ex, ← expo_convexHull, hP']
      · change Module.finrank ℝ (vectorSpan ℝ (convexHull ℝ (Z : Set E3))) = 2
        rw [CodexW41574.hull_span]
        apply Nat.le_antisymm
        · rw [hZu]
          exact CodexW41574.rank_upper hu hne
        · exact CodexW41574.rank_lower hcv h3
  rw [heq, Set.ncard_coe_finset]
  apply Finset.card_image_of_injOn
  intro Z hZ W hW hh
  exact CodexW41574.hull_inj hX
    (Finset.mem_powerset.mp (Finset.mem_filter.mp hZ).1)
    (Finset.mem_powerset.mp (Finset.mem_filter.mp hW).1) hh

/-- **Euler's formula** for convex polyhedra in `ℝ³`: vertices - edges + facets = 2. -/
theorem euler {P : Set E3} (hP : IsConvexPolyhedron P) :
    ((Set.extremePoints ℝ P).ncard : ℤ) - ({F : Set E3 | IsEdge P F}.ncard : ℤ) +
      ({F : Set E3 | IsFacet P F}.ncard : ℤ) = 2 := by
  have h1 : (Set.extremePoints ℝ P).ncard = (vset P).card := by
    rw [← vset_coe hP, Set.ncard_coe_finset]
  rw [h1, ncard_isEdge hP, ncard_isFacet hP]
  exact euler_finset (convexPos_vset hP) (nonCoplanar_vset hP)

/-! ## Part 6. Incidences and corollaries of Euler's formula -/

/-- In convex position every point of a subset is a vertex of it. -/
lemma pverts_of_subset {X F : Finset E3} (hX : ConvexPos X) (hF : F ⊆ X) : pverts F = F := by
  ext z
  simp only [pverts, mem_filter, and_iff_left_iff_imp]
  intro hz
  obtain ⟨u, hu⟩ := hX z (hF hz)
  refine ⟨u, ?_⟩
  ext y
  simp only [mem_singleton, mem_ex]
  constructor
  · rintro rfl
    exact ⟨hz, fun w hw => by
      by_cases hwy : w = y
      · rw [hwy]
      · exact (hu w (hF hw) hwy).le⟩
  · rintro ⟨hy, hmax⟩
    by_contra hne
    have := hu y (hF hy) hne
    have := hmax z hz
    linarith

namespace CodexW33252

lemma det_cross (a b c d : E3) :
    det3 a b (cross c d) = ⟪a, c⟫ * ⟪b, d⟫ - ⟪a, d⟫ * ⟪b, c⟫ := by
  simp [det3, cross, inner3]
  ring

lemma parallel {n d e : E3} (hn : n ≠ 0) (hd : d ≠ 0)
    (hnd : ⟪n, d⟫ = 0) (hne : ⟪n, e⟫ = 0) (hz : det3 n d e = 0) :
    ∃ t : ℝ, e = t • d := by
  have hnpos : 0 < ⟪n, n⟫ := real_inner_self_pos.mpr hn
  have hdpos : 0 < ⟪d, d⟫ := real_inner_self_pos.mpr hd
  have h := cramer n d e (cross n d)
  rw [det_cross, det_cross, det_cross, hz] at h
  have hdn : ⟪d, n⟫ = 0 := by rw [real_inner_comm]; exact hnd
  have hen : ⟪e, n⟫ = 0 := by rw [real_inner_comm]; exact hne
  simp only [hnd, hne, hdn, hen, zero_mul, mul_zero, sub_zero, zero_sub, zero_smul,
    zero_sub, sub_zero] at h
  refine ⟨⟪e, d⟫ / ⟪d, d⟫, ?_⟩
  ext i
  have hi := congrArg (fun x : E3 => x i) h
  simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
    PiLp.zero_apply] at hi
  simp only [PiLp.smul_apply, smul_eq_mul]
  apply (mul_left_cancel₀ (ne_of_gt hdpos))
  field_simp
  nlinarith only [hi, hnpos]

lemma no_line {X : Finset E3} (hX : ConvexPos X) {a b c : E3}
    (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ ∃ t : ℝ, c - a = t • (b - a) := by
  rintro ⟨t, ht⟩
  obtain ⟨u, hu⟩ := hX a ha
  obtain ⟨v, hv⟩ := hX b hb
  obtain ⟨w, hw⟩ := hX c hc
  have huba := hu b hb hab.symm
  have huca := hu c hc hac.symm
  have hvab := hv a ha hab
  have hvcb := hv c hc hbc.symm
  have hwac := hw a ha hac
  have hwbc := hw b hb hbc
  have heq (q : E3) : ⟪q, c⟫ - ⟪q, a⟫ = t * (⟪q, b⟫ - ⟪q, a⟫) := by
    have hh := congrArg (fun x => ⟪q, x⟫) ht
    simpa only [inner_sub_right, real_inner_smul_right] using hh
  have htpos : 0 < t := by
    by_contra h
    have := mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt h) (sub_nonpos.mpr huba.le)
    linarith [heq u]
  have htlt : t < 1 := by
    by_contra h
    have := mul_nonneg (sub_nonneg.mpr (le_of_not_gt h)) (sub_nonneg.mpr hvab.le)
    nlinarith [heq v]
  have hneg := mul_pos htpos (sub_pos.mpr hwbc)
  nlinarith [heq w, mul_pos (sub_pos.mpr htlt) (sub_pos.mpr hwac)]

end CodexW33252

/-- A facet is a planar set (normal: its exposing direction). -/
lemma facet_planar {X F : Finset E3} (hX : ConvexPos X) (hN : NonCoplanar X) (hF : F ∈ facets X) :
    ∃ n : E3, Planar F n := by
  obtain ⟨hsub, hex, hcard, hproper⟩ := Finset.mem_filter.mp hF
  have hsub' : F ⊆ X := Finset.mem_powerset.mp hsub
  obtain ⟨n, hnF⟩ := hex
  have hn : n ≠ 0 := by
    intro hz
    apply hproper
    simpa [hz, ex] using hnF
  have hflat : ∀ y ∈ F, ∀ z ∈ F, ⟪n, y - z⟫ = 0 := by
    intro y hy z hz
    have hy' := mem_ex.mp (hnF ▸ hy)
    have hz' := mem_ex.mp (hnF ▸ hz)
    rw [inner_sub_right]
    exact sub_eq_zero.mpr (le_antisymm (hz'.2 y hy'.1) (hy'.2 z hz'.1))
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ :=
    Finset.two_lt_card_iff.mp (show 2 < F.card by omega)
  refine ⟨n, hn, hflat, a, ha, b, hb, c, hc, ?_⟩
  intro hz
  exact CodexW33252.no_line hX (hsub' ha) (hsub' hb) (hsub' hc) hab hac hbc
    (CodexW33252.parallel hn (sub_ne_zero.mpr hab.symm)
      (hflat b hb a ha) (hflat c hc a ha) hz)

/-- The edges of a facet, as a polygon, are exactly the edges of `X` inside it. -/
lemma facet_pedges {X F : Finset E3} (hX : ConvexPos X) (hN : NonCoplanar X) (hF : F ∈ facets X) :
    pedges F = (edges X).filter (fun e => e ⊆ F) := by
  have hFdata : F ⊆ X ∧ IsExp X F ∧ 3 ≤ F.card ∧ F ≠ X := by
    simpa only [facets, mem_filter, mem_powerset] using hF
  obtain ⟨n, hn⟩ := facet_planar hX hN hF
  have hv : pverts F = F := pverts_of_subset hX hFdata.1
  ext e
  constructor
  · intro he
    have hedata : e ⊆ F ∧ IsExp F e ∧ 2 ≤ e.card ∧ e ≠ F := by
      simpa only [pedges, mem_filter, mem_powerset] using he
    obtain ⟨a, b, hab, hend, _⟩ := hn.edge_ends he
    have hfilter : e.filter (fun z => z ∈ pverts F) = e := by
      apply filter_eq_self.mpr
      intro z hz
      rw [hv]
      exact hedata.1 hz
    rw [hfilter] at hend
    have hcard : e.card = 2 := by
      rw [hend]
      simp [hab]
    apply mem_filter.mpr
    refine ⟨?_, hedata.1⟩
    apply mem_filter.mpr
    exact ⟨mem_powerset.mpr (hedata.1.trans hFdata.1),
      hFdata.2.1.trans hedata.2.1, hcard⟩
  · intro he
    obtain ⟨heX, heF⟩ := mem_filter.mp he
    have hedata : e ⊆ X ∧ IsExp X e ∧ e.card = 2 := by
      simpa only [edges, mem_filter, mem_powerset] using heX
    have hne : e.Nonempty := card_pos.mp (by omega)
    obtain ⟨u, hu⟩ := hedata.2.1
    have hrestrict : ex F u = ex X u :=
      ex_of_subset hFdata.1 (hu ▸ heF) (hu ▸ hne)
    have hex : IsExp F e := ⟨u, hu.trans hrestrict.symm⟩
    have hproper : e ≠ F := by
      intro h
      have hc := hedata.2.2
      rw [h] at hc
      omega
    simpa only [pedges, mem_filter, mem_powerset] using
      (show e ⊆ F ∧ IsExp F e ∧ 2 ≤ e.card ∧ e ≠ F from
        ⟨heF, hex, by omega, hproper⟩)

/-- Every edge lies on exactly two facets. -/
theorem edge_two_facets {X e : Finset E3} (hX : ConvexPos X) (hN : NonCoplanar X)
    (he : e ∈ edges X) : ((facets X).filter (fun F => e ⊆ F)).card = 2 := by
  obtain ⟨heX, heExp, heCard⟩ : e ⊆ X ∧ IsExp X e ∧ e.card = 2 := by
    simpa only [edges, mem_filter, mem_powerset] using he
  obtain ⟨v, w, hvw, rfl⟩ := Finset.card_eq_two.mp heCard
  have hvX : v ∈ X := heX (by simp)
  have hwX : w ∈ X := heX (by simp)
  have hwv : w ≠ v := Ne.symm hvw
  obtain ⟨u, hu⟩ := hX v hvX
  have hs : Strict X u v := ⟨hvX, hu⟩
  have hwErase : w ∈ X.erase v := mem_erase.mpr ⟨hwv, hwX⟩
  have hsub : ({w} : Finset E3) ⊆ X.erase v := singleton_subset_iff.mpr hwErase
  have hyExp : IsExp (fig X u v) {proj u v w} := by
    simpa only [image_singleton] using
      (isExp_fig_iff hX hs hsub (singleton_nonempty w)).mp heExp
  have hy : proj u v w ∈ pverts (fig X u v) := by
    apply mem_filter.mpr
    exact ⟨mem_image.mpr ⟨w, hwErase, rfl⟩, hyExp⟩
  have htwo := (fig_planar hN hs).vert_two_edges hy
  have htotal := fig_facets_filter hX hN hs (fun _ => True)
  simp only [implies_true, and_true, filter_true] at htotal
  have hinj := proj_injOn hX hs
  have havoid (F : Finset E3) (hF : F ∈ facets X) :
      (∀ z ∈ F, z ≠ v → proj u v z ≠ proj u v w) ↔ w ∉ F := by
    have hFX : F ⊆ X := mem_powerset.mp (mem_filter.mp hF).1
    constructor
    · intro h hwF
      exact h w hwF hwv rfl
    · intro h z hz hzv heq
      have hzw : z = w := hinj (mem_erase.mpr ⟨hzv, hFX hz⟩) hwErase heq
      exact h (hzw ▸ hz)
  have hexclude := fig_facets_filter hX hN hs (fun z => z ≠ proj u v w)
  have hexclude2 :
      ((facets X).filter (fun F => v ∈ F ∧ w ∉ F)).card =
        ((pedges (fig X u v)).filter (fun Z => proj u v w ∉ Z)).card := by
    convert hexclude using 1
    · congr 1
      ext F
      by_cases hF : F ∈ facets X
      · simp only [mem_filter, hF, true_and, havoid F hF]
      · simp only [mem_filter, hF, false_and]
    · congr 1
      ext Z
      simp only [mem_filter]
      constructor
      · rintro ⟨hZ, h⟩
        refine ⟨hZ, ?_⟩
        intro z hz heq
        exact h (heq ▸ hz)
      · rintro ⟨hZ, h⟩
        exact ⟨hZ, fun hz => h _ hz rfl⟩
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (facets X).filter (fun F => v ∈ F)) (fun F : Finset E3 => w ∈ F)
  have hsplitFig := Finset.card_filter_add_card_filter_not
    (s := pedges (fig X u v)) (fun Z : Finset E3 => proj u v w ∈ Z)
  simp only [filter_filter] at hsplit
  simp only [insert_subset_iff, singleton_subset_iff]
  omega

namespace CodexW24041

lemma segment_face {Y Z : Finset E3} {a b x : E3} (hZ : IsExp Y Z)
    (ha : a ∈ Z) (hb : b ∈ Z) (hx : x ∈ Y) (hs : x ∈ segment ℝ a b) :
    x ∈ Z := by
  obtain ⟨u, rfl⟩ := hZ
  obtain ⟨haY, haMax⟩ := mem_ex.mp ha
  obtain ⟨hbY, hbMax⟩ := mem_ex.mp hb
  have hab : ⟪u, b⟫ = ⟪u, a⟫ := le_antisymm (haMax b hbY) (hbMax a haY)
  refine mem_ex.mpr ⟨hx, ?_⟩
  obtain ⟨r, s, hr, hs, hrs, rfl⟩ := hs
  intro z hz
  simp only [inner_add_right, real_inner_smul_right, hab]
  rw [← add_mul, hrs, one_mul]
  exact haMax z hz

lemma other_end {Y Z : Finset E3} {n y : E3} (hY : Planar Y n)
    (hZ : Z ∈ pedges Y) (hy : y ∈ pverts Y) (hyZ : y ∈ Z) :
    ∃ a, a ≠ y ∧ a ∈ pverts Y ∧ a ∈ Z ∧ ∀ z ∈ Z, z ∈ segment ℝ y a := by
  obtain ⟨a, b, hab, he, hseg⟩ := hY.edge_ends hZ
  have ha : a ∈ Z ∧ a ∈ pverts Y := Finset.mem_filter.mp (by rw [he]; simp)
  have hb : b ∈ Z ∧ b ∈ pverts Y := Finset.mem_filter.mp (by rw [he]; simp)
  have hyab : y = a ∨ y = b := by
    have hm : y ∈ Z.filter (fun z => z ∈ pverts Y) := Finset.mem_filter.mpr ⟨hyZ, hy⟩
    rw [he] at hm
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  rcases hyab with rfl | rfl
  · exact ⟨b, hab.symm, hb.2, hb.1, hseg⟩
  · refine ⟨a, hab, ha.2, ha.1, ?_⟩
    intro z hz
    rw [segment_symm]
    exact hseg z hz

lemma planar_three {Y : Finset E3} {n : E3} (hY : Planar Y n) :
    3 ≤ (pverts Y).card := by
  have hne : Y.Nonempty := by
    obtain ⟨a, ha, _⟩ := hY.wide
    exact ⟨a, ha⟩
  obtain ⟨y, hyY, hyE, _⟩ := exists_vert_max hne (0 : E3)
  have hy : y ∈ pverts Y := Finset.mem_filter.mpr ⟨hyY, hyE⟩
  obtain ⟨Z₁, h1, Z₂, h2, h12, hy1, hy2, _⟩ := hY.vert_structure hy
  obtain ⟨a, hay, ha, ha1, hs1⟩ := CodexW24041.other_end hY h1 hy hy1
  obtain ⟨b, hby, hb, hb2, hs2⟩ := CodexW24041.other_end hY h2 hy hy2
  have h1sub : Z₁ ⊆ Y := Finset.mem_powerset.mp (Finset.mem_filter.mp h1).1
  have h2sub : Z₂ ⊆ Y := Finset.mem_powerset.mp (Finset.mem_filter.mp h2).1
  have h1exp : IsExp Y Z₁ := (Finset.mem_filter.mp h1).2.1
  have h2exp : IsExp Y Z₂ := (Finset.mem_filter.mp h2).2.1
  have hab : a ≠ b := by
    intro he
    subst b
    apply h12
    apply Finset.Subset.antisymm
    · intro z hz
      exact CodexW24041.segment_face h2exp hy2 hb2 (h1sub hz) (hs1 z hz)
    · intro z hz
      exact CodexW24041.segment_face h1exp hy1 ha1 (h2sub hz) (hs2 z hz)
  have hsub : ({y, a, b} : Finset E3) ⊆ pverts Y := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hy
    · exact ha
    · exact hb
  have hc : ({y, a, b} : Finset E3).card = 3 :=
    Finset.card_triple_eq_three_iff.mpr ⟨hay.symm, hby.symm, hab⟩
  rw [← hc]
  exact Finset.card_le_card hsub

end CodexW24041

/-- Every vertex lies on at least three edges. -/
theorem three_le_deg {X : Finset E3} {v : E3} (hX : ConvexPos X) (hN : NonCoplanar X) (hv : v ∈ X) :
    3 ≤ ((edges X).filter (fun e => v ∈ e)).card := by
  obtain ⟨u, hu⟩ := hX v hv
  have hs : Strict X u v := ⟨hv, hu⟩
  have hc := fig_edges_filter hX hN hs (fun _ => True)
  simp only [implies_true, and_true, Finset.filter_true] at hc
  rw [hc]
  exact CodexW24041.planar_three (fig_planar hN hs)

/-- A facet has as many edges as vertices. -/
theorem facet_card_edges {X F : Finset E3} (hX : ConvexPos X) (hN : NonCoplanar X)
    (hF : F ∈ facets X) : ((edges X).filter (fun e => e ⊆ F)).card = F.card := by
  obtain ⟨n, hn⟩ := facet_planar hX hN hF
  have hFX : F ⊆ X := by
    simp only [facets, mem_filter, mem_powerset] at hF
    exact hF.1
  rw [← facet_pedges hX hN hF, ← hn.card_pverts_eq, pverts_of_subset hX hFX]

/-- Double counting edge-facet incidences: the facet sizes add up to twice the number of edges. -/
theorem sum_card_facets {X : Finset E3} (hX : ConvexPos X) (hN : NonCoplanar X) :
    ∑ F ∈ facets X, F.card = 2 * (edges X).card := by
  have h1 : ∑ F ∈ facets X, F.card = ∑ F ∈ facets X, ((edges X).filter (fun e => e ⊆ F)).card :=
    sum_congr rfl (fun F hF => (facet_card_edges hX hN hF).symm)
  have h2 : ∑ F ∈ facets X, ((edges X).filter (fun e => e ⊆ F)).card =
      ∑ e ∈ edges X, ((facets X).filter (fun F => e ⊆ F)).card := by
    simp only [card_filter]
    exact Finset.sum_comm
  rw [h1, h2, sum_congr rfl (fun e he => edge_two_facets hX hN he), sum_const, smul_eq_mul, mul_comm]

/-- Double counting vertex-edge incidences: the degrees add up to twice the number of edges. -/
theorem sum_deg (X : Finset E3) :
    ∑ v ∈ X, ((edges X).filter (fun e => v ∈ e)).card = 2 * (edges X).card := by
  have hE : ∀ e ∈ edges X, (X.filter (fun v => v ∈ e)).card = 2 := by
    intro e he
    simp only [edges, mem_filter, mem_powerset] at he
    have : X.filter (fun v => v ∈ e) = e := by
      ext v
      simp only [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨he.1 h, h⟩⟩
    rw [this, he.2.2]
  have hsum : ∑ v ∈ X, ((edges X).filter (fun e => v ∈ e)).card =
      ∑ e ∈ edges X, (X.filter (fun v => v ∈ e)).card := by
    simp only [card_filter]
    exact Finset.sum_comm
  rw [hsum, sum_congr rfl hE, sum_const, smul_eq_mul, mul_comm]

/-- `E ≤ 3V - 6`. -/
theorem edges_le {X : Finset E3} (hX : ConvexPos X) (hN : NonCoplanar X) :
    (edges X).card + 6 ≤ 3 * X.card := by
  have hE := euler_finset hX hN
  have hS := sum_card_facets hX hN
  have h3F : 3 * (facets X).card ≤ ∑ F ∈ facets X, F.card := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum (fun F hF => by
      simp only [facets, mem_filter] at hF
      exact hF.2.2.1)
  omega

/-- `F ≤ 2V - 4`. -/
theorem facets_le {X : Finset E3} (hX : ConvexPos X) (hN : NonCoplanar X) :
    (facets X).card + 4 ≤ 2 * X.card := by
  have hE := euler_finset hX hN
  have hS := sum_card_facets hX hN
  have h3F : 3 * (facets X).card ≤ ∑ F ∈ facets X, F.card := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum (fun F hF => by
      simp only [facets, mem_filter] at hF
      exact hF.2.2.1)
  omega

/-- Some facet has at most five sides. -/
theorem exists_small_facet {X : Finset E3} (hX : ConvexPos X) (hN : NonCoplanar X) :
    ∃ F ∈ facets X, F.card ≤ 5 := by
  by_contra h
  have h6 : ∀ F ∈ facets X, 6 ≤ F.card := fun F hF => by
    by_contra h'
    exact h ⟨F, hF, by omega⟩
  have hE := euler_finset hX hN
  have hS := sum_card_facets hX hN
  have hD := sum_deg X
  have h6F : 6 * (facets X).card ≤ ∑ F ∈ facets X, F.card := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum h6
  have h3V : 3 * X.card ≤ ∑ v ∈ X, ((edges X).filter (fun e => v ∈ e)).card := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum (fun v hv => three_le_deg hX hN hv)
  omega

/-- Some vertex lies on at most five edges. -/
theorem exists_small_vertex {X : Finset E3} (hX : ConvexPos X) (hN : NonCoplanar X) :
    ∃ v ∈ X, ((edges X).filter (fun e => v ∈ e)).card ≤ 5 := by
  by_contra h
  have h6 : ∀ v ∈ X, 6 ≤ ((edges X).filter (fun e => v ∈ e)).card := fun v hv => by
    by_contra h'
    exact h ⟨v, hv, by omega⟩
  have hE := euler_finset hX hN
  have hS := sum_card_facets hX hN
  have hD := sum_deg X
  have h6V : 6 * X.card ≤ ∑ v ∈ X, ((edges X).filter (fun e => v ∈ e)).card := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum h6
  have h3F : 3 * (facets X).card ≤ ∑ F ∈ facets X, F.card := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum (fun F hF => by
      simp only [facets, mem_filter] at hF
      exact hF.2.2.1)
  omega

/-! ## Part P. MathOverflow 376267: vertices of a convex polyhedron visible from an outside point -/

/-- `V ≤ 2F - 4`. -/
theorem verts_le {X : Finset E3} (hX : ConvexPos X) (hN : NonCoplanar X) :
    X.card + 4 ≤ 2 * (facets X).card := by
  have hE := euler_finset hX hN
  have hD := sum_deg X
  have h3V : 3 * X.card ≤ ∑ v ∈ X, ((edges X).filter (fun e => v ∈ e)).card := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum (fun v hv => three_le_deg hX hN hv)
  omega

lemma stmt_poly_iff (P : Set E3) : OMA.S_mo_376267.IsPolytope3 P ↔ IsConvexPolyhedron P := by
  unfold OMA.S_mo_376267.IsPolytope3 IsConvexPolyhedron
  constructor
  · rintro ⟨⟨S, hS⟩, hi⟩
    exact ⟨S, hS, hi⟩
  · rintro ⟨S, hS, hi⟩
    exact ⟨⟨S, hS⟩, hi⟩

/-- The statement's facets (nonempty exposed faces of dimension two) are the facets `IsFacet`. -/
lemma stmt_facets_eq {P : Set E3} (hP : (interior P).Nonempty) :
    OMA.S_mo_376267.facets P = {F : Set E3 | IsFacet P F} := by
  have hspan : affineSpan ℝ P = ⊤ := by
    apply top_unique
    rw [← isOpen_interior.affineSpan_eq_top hP]
    exact affineSpan_mono ℝ interior_subset
  have hdim : Module.finrank ℝ (vectorSpan ℝ P) = 3 := by
    rw [← direction_affineSpan, hspan, AffineSubspace.direction_top]
    simp
  ext F
  change (IsExposed ℝ P F ∧ F.Nonempty ∧ Module.finrank ℝ (vectorSpan ℝ F) = 2) ↔
    IsSupportedFace P F ∧ Module.finrank ℝ (vectorSpan ℝ F) = 2
  constructor
  · rintro ⟨hF, hne, hdimF⟩
    obtain ⟨l, hl⟩ := hF hne
    let u : E3 := (InnerProductSpace.toDual ℝ E3).symm l
    have hu : ∀ x : E3, ⟪u, x⟫ = l x := fun x =>
      InnerProductSpace.toDual_symm_apply
    have hface : F = {x ∈ P | ∀ y ∈ P, ⟪u, y⟫ ≤ ⟪u, x⟫} := by
      simpa only [hu] using hl
    refine ⟨⟨u, ?_, hface⟩, hdimF⟩
    intro hz
    have hFP : F = P := by simpa [hz] using hface
    rw [hFP, hdim] at hdimF
    omega
  · rintro ⟨⟨u, hu, hface⟩, hdimF⟩
    have hne : F.Nonempty := by
      by_contra h
      have hzero : F = ∅ := Set.not_nonempty_iff_eq_empty.mp h
      rw [hzero, vectorSpan_empty] at hdimF
      simpa using hdimF
    refine ⟨?_, hne, hdimF⟩
    intro _
    exact ⟨(InnerProductSpace.toDual ℝ E3) u, hface⟩

/-- Upper bound: a convex polyhedron with `F` facets has at most `2F - 4` vertices, so at most that many are
visible from any point. -/
theorem visible_le {P : Set E3} (O : E3) (hP : OMA.S_mo_376267.IsPolytope3 P) :
    (OMA.S_mo_376267.visibleVertices P O).ncard + 4 ≤ 2 * (OMA.S_mo_376267.facets P).ncard := by
  have hP' := (stmt_poly_iff P).1 hP
  have hint : (interior P).Nonempty := hP.2
  have h1 : (OMA.S_mo_376267.visibleVertices P O).ncard ≤ (Set.extremePoints ℝ P).ncard := by
    apply Set.ncard_le_ncard
    · intro v hv
      exact hv.1
    · rw [← vset_coe hP']
      exact (vset P).finite_toSet
  have h2 : (Set.extremePoints ℝ P).ncard = (vset P).card := by
    rw [← vset_coe hP', Set.ncard_coe_finset]
  have h3 : (OMA.S_mo_376267.facets P).ncard = (facets (vset P)).card := by
    rw [stmt_facets_eq hint, ncard_isFacet hP']
  have h4 := verts_le (convexPos_vset hP') (nonCoplanar_vset hP')
  omega

/-- For a finite set in convex position, the extreme points of its hull are its points. -/
lemma extremePoints_hull {X : Finset E3} (hX : ConvexPos X) :
    Set.extremePoints ℝ (convexHull ℝ (X : Set E3)) = (X : Set E3) := by
  apply Set.Subset.antisymm extremePoints_convexHull_subset
  intro x hx
  have hv : x ∈ pverts X := by
    rw [pverts_of_subset hX (Finset.Subset.refl X)]
    exact hx
  obtain ⟨u, hu⟩ := (Finset.mem_filter.mp hv).2
  have he : expo (convexHull ℝ (X : Set E3)) u = {x} := by
    rw [expo_convexHull]
    change convexHull ℝ (ex X u : Set E3) = {x}
    rw [← hu]
    simp
  have hf : IsExposed ℝ (convexHull ℝ (X : Set E3)) {x} := by
    intro _
    refine ⟨InnerProductSpace.toDual ℝ E3 u, ?_⟩
    change {x} = expo (convexHull ℝ (X : Set E3)) u
    exact he.symm
  exact hf.isExtreme.mem_extremePoints

lemma vset_hull {X : Finset E3} (hX : ConvexPos X) : vset (convexHull ℝ (X : Set E3)) = X := by
  unfold vset
  have hfin : (Set.extremePoints ℝ (convexHull ℝ (X : Set E3))).Finite := by
    rw [extremePoints_hull hX]
    exact X.finite_toSet
  rw [dif_pos hfin]
  ext x
  rw [Set.Finite.mem_toFinset, extremePoints_hull hX, Finset.mem_coe]

/-- The hull of a non-coplanar finite set is a three-dimensional polytope (nonempty interior). -/
lemma isPolytope3_hull {X : Finset E3} (hN : NonCoplanar X) :
    OMA.S_mo_376267.IsPolytope3 (convexHull ℝ (X : Set E3)) := by
  refine ⟨⟨X, rfl⟩, ?_⟩
  apply (convex_convexHull ℝ (X : Set E3)).interior_nonempty_iff_affineSpan_eq_top.mpr
  rw [affineSpan_convexHull]
  obtain ⟨a, ha, b, hb, c, hc, d, hd, hdet⟩ := hN
  let A := affineSpan ℝ (X : Set E3)
  have haA : a ∈ A := mem_affineSpan ℝ ha
  have hbA : b ∈ A := mem_affineSpan ℝ hb
  have hcA : c ∈ A := mem_affineSpan ℝ hc
  have hdA : d ∈ A := mem_affineSpan ℝ hd
  have hbD : b - a ∈ A.direction := AffineSubspace.vsub_mem_direction hbA haA
  have hcD : c - a ∈ A.direction := AffineSubspace.vsub_mem_direction hcA haA
  have hdD : d - a ∈ A.direction := AffineSubspace.vsub_mem_direction hdA haA
  apply (AffineSubspace.direction_eq_top_iff_of_nonempty ⟨a, haA⟩).mp
  apply top_unique
  intro x hx
  apply (A.direction.smul_mem_iff hdet).mp
  rw [← sub_eq_zero.mp (cramer (b - a) (c - a) (d - a) x)]
  exact A.direction.add_mem
    (A.direction.sub_mem (A.direction.smul_mem _ hbD) (A.direction.smul_mem _ hcD))
    (A.direction.smul_mem _ hdD)

lemma stmt_facets_hull {X : Finset E3} (hX : ConvexPos X) (hN : NonCoplanar X) :
    (OMA.S_mo_376267.facets (convexHull ℝ (X : Set E3))).ncard = (facets X).card := by
  have hP := isPolytope3_hull hN
  have hP' := (stmt_poly_iff _).1 hP
  rw [stmt_facets_eq hP.2, ncard_isFacet hP', vset_hull hX]

/-- Seeing a point through a supporting plane: if `x ∈ X` maximises `⟪u, ·⟫` on `X` and `O` is strictly beyond that
level, the segment from `O` to `x` meets the hull of `X` only at `x`. -/
lemma visible_of_beyond {X : Finset E3} {x O u : E3} (hx : x ∈ X) (hmax : ∀ y ∈ X, ⟪u, y⟫ ≤ ⟪u, x⟫)
    (hO : ⟪u, x⟫ < ⟪u, O⟫) : segment ℝ O x ∩ convexHull ℝ (X : Set E3) = {x} := by
  have hc : Convex ℝ {z : E3 | ⟪u, z⟫ ≤ ⟪u, x⟫} := by
    intro v hv w hw a b ha hb hab
    simp only [Set.mem_ofPred_eq, inner_add_right, real_inner_smul_right] at *
    calc
      a * ⟪u, v⟫ + b * ⟪u, w⟫ ≤ a * ⟪u, x⟫ + b * ⟪u, x⟫ :=
        add_le_add (mul_le_mul_of_nonneg_left hv ha) (mul_le_mul_of_nonneg_left hw hb)
      _ = ⟪u, x⟫ := by rw [← add_mul, hab, one_mul]
  have hbound : ∀ z ∈ convexHull ℝ (X : Set E3), ⟪u, z⟫ ≤ ⟪u, x⟫ :=
    fun z hz => convexHull_min (fun y hy => hmax y hy) hc hz
  apply Set.ext
  intro z
  constructor
  · rintro ⟨hz, hzP⟩
    obtain ⟨a, b, ha, hb, hab, he⟩ := hz
    have hzle := hbound z hzP
    rw [← he, inner_add_right, real_inner_smul_right, real_inner_smul_right] at hzle
    have hlevel : a * ⟪u, x⟫ + b * ⟪u, x⟫ = ⟪u, x⟫ := by
      rw [← add_mul, hab, one_mul]
    have ha0 : a = 0 := by
      by_contra hne
      have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm hne)
      have hp := mul_pos hap (sub_pos.mpr hO)
      nlinarith
    have hb1 : b = 1 := by linarith
    have hxz : x = z := by simpa only [ha0, hb1, zero_smul, one_smul, zero_add] using he
    exact Set.mem_singleton_iff.mpr hxz.symm
  · intro hz
    have hzx : z = x := Set.mem_singleton_iff.mp hz
    subst z
    exact ⟨right_mem_segment ℝ O x, subset_convexHull ℝ (X : Set E3) hx⟩

/-! ### The frustum over a polygon on the parabola -/

/-- The apex of the cone that the frustum truncates. -/
def apexA : E3 := WithLp.toLp 2 ![0, 0, 2]

/-- Bottom vertices: points of the parabola `y = x²` in the plane `z = 0`. -/
def pb (k : ℕ) : E3 := WithLp.toLp 2 ![(k : ℝ), (k : ℝ) ^ 2, 0]

/-- The point halfway from the apex to `b` (the top vertices). -/
def half (b : E3) : E3 := apexA + (1 / 2 : ℝ) • (b - apexA)

/-- The bottom polygon with `n` vertices. -/
def botN (n : ℕ) : Finset E3 := (Finset.range n).image pb

/-- The frustum's vertex set: the bottom polygon and its image halfway to the apex. -/
def frus (n : ℕ) : Finset E3 := botN n ∪ (botN n).image half

lemma botN_card (n : ℕ) : (botN n).card = n := by
  have hinj : Function.Injective pb := by
    intro a b h
    have hc := congrArg (fun x : E3 => x 0) h
    have hab : (a : ℝ) = (b : ℝ) := by
      simpa [pb] using hc
    exact Nat.cast_injective hab
  rw [botN, Finset.card_image_of_injective _ hinj, Finset.card_range]

lemma botN_convexPos (n : ℕ) : ConvexPos (botN n) := by
  intro x hx
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
  refine ⟨WithLp.toLp 2 ![2 * (k : ℝ), -1, 0], ?_⟩
  intro y hy hne
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
  have hjk : j ≠ k := by
    intro h
    exact hne (congrArg pb h)
  have hjkR : (j : ℝ) ≠ (k : ℝ) := by
    exact_mod_cast hjk
  have hsq : 0 < ((j : ℝ) - (k : ℝ)) ^ 2 :=
    sq_pos_of_ne_zero (sub_ne_zero.mpr hjkR)
  simp only [inner3, pb, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  nlinarith

lemma botN_planar {n : ℕ} (hn : 3 ≤ n) : Planar (botN n) (WithLp.toLp 2 ![0, 0, 1]) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h₂ := congrArg (fun v : E3 => v 2) h
    norm_num [Matrix.cons_val_two] at h₂
  · intro y hy z hz
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
    simp [inner3, pb]
  · have hm : ∀ k < n, pb k ∈ botN n := by
      intro k hk
      exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩
    refine ⟨pb 0, hm 0 (by omega), pb 1, hm 1 (by omega),
      pb 2, hm 2 (by omega), ?_⟩
    norm_num [det3, pb, Matrix.cons_val_two]

lemma frus_card (n : ℕ) : (frus n).card = 2 * n := by
  have hinj : Function.Injective half := by
    intro a b h
    ext i
    have hc := congrArg (fun x : E3 => x i) h
    simp [half] at hc
    linarith
  have hd : Disjoint (botN n) ((botN n).image half) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨y, hy, h⟩
    rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
    have hc := congrArg (fun x : E3 => x 2) h
    change (2 : ℝ) + 1 / 2 * (0 - 2) = 0 at hc
    norm_num at hc
  rw [frus, Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective _ hinj, botN_card]
  omega

lemma frus_convexPos {n : ℕ} (hn : 3 ≤ n) : ConvexPos (frus n) := by
  intro x hx
  rcases Finset.mem_union.mp hx with hx | hx
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    refine ⟨WithLp.toLp 2 ![2 * (k : ℝ), -1, -((k : ℝ) ^ 2 + 1)], ?_⟩
    intro y hy hne
    rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      have hjk : j ≠ k := fun h => hne (congrArg pb h)
      have hd : (j : ℝ) - (k : ℝ) ≠ 0 := by
        apply sub_ne_zero.mpr
        exact_mod_cast hjk
      simp [inner3, pb]
      nlinarith [sq_pos_of_ne_zero hd]
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
      simp [inner3, pb, half, apexA]
      nlinarith [sq_nonneg ((j : ℝ) - (k : ℝ)), sq_nonneg (k : ℝ)]
  · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hb
    refine ⟨WithLp.toLp 2 ![2 * (k : ℝ), -1, (k : ℝ) ^ 2 + 1], ?_⟩
    intro y hy hne
    rcases Finset.mem_union.mp hy with hy | hy
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      simp [inner3, pb, half, apexA]
      nlinarith [sq_nonneg ((j : ℝ) - (k : ℝ)), sq_nonneg (k : ℝ)]
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
      have hjk : j ≠ k := fun h => hne (congrArg (fun i => half (pb i)) h)
      have hd : (j : ℝ) - (k : ℝ) ≠ 0 := by
        apply sub_ne_zero.mpr
        exact_mod_cast hjk
      simp [inner3, pb, half, apexA]
      nlinarith [sq_pos_of_ne_zero hd]

lemma frus_nonCoplanar {n : ℕ} (hn : 3 ≤ n) : NonCoplanar (frus n) := by
  have hb (k : ℕ) (hk : k < n) : pb k ∈ botN n :=
    Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩
  have h0 : pb 0 ∈ botN n := hb 0 (by omega)
  have h1 : pb 1 ∈ botN n := hb 1 (by omega)
  have h2 : pb 2 ∈ botN n := hb 2 (by omega)
  refine ⟨pb 0, Finset.mem_union_left _ h0,
    pb 1, Finset.mem_union_left _ h1,
    pb 2, Finset.mem_union_left _ h2,
    half (pb 0), Finset.mem_union_right _ (Finset.mem_image.mpr ⟨pb 0, h0, rfl⟩), ?_⟩
  norm_num [det3, pb, half, apexA, Matrix.cons_val_two]

/-- The faces of the frustum through its bottom faces. Let `b₀` maximise `⟪u, ·⟫` on a finite set `B` in the plane
`z = 0`. The face of `B ∪ half B` exposed by `u` is: the bottom face if the apex is lower than `b₀`, its image if the
apex is higher, and both together if the apex is level with `b₀`. -/
lemma ex_frustum {B : Finset E3} (hB : ∀ b ∈ B, b 2 = 0) {u b₀ : E3} (hb₀ : b₀ ∈ ex B u) :
    (⟪u, apexA⟫ < ⟪u, b₀⟫ → ex (B ∪ B.image half) u = ex B u) ∧
      (⟪u, b₀⟫ < ⟪u, apexA⟫ → ex (B ∪ B.image half) u = (ex B u).image half) ∧
      (⟪u, apexA⟫ = ⟪u, b₀⟫ → ex (B ∪ B.image half) u = ex B u ∪ (ex B u).image half) := by
  have hh (b : E3) : ⟪u, half b⟫ = (⟪u, apexA⟫ + ⟪u, b⟫) / 2 := by
    simp only [half, inner_add_right, real_inner_smul_right, inner_sub_right]
    ring
  obtain ⟨hb₀B, hb₀max⟩ := mem_ex.mp hb₀
  have hbot (b : E3) (hb : b ∈ B) (he : b ∈ ex (B ∪ B.image half) u) :
      b ∈ ex B u := by
    exact mem_ex.mpr ⟨hb, fun z hz => (mem_ex.mp he).2 z (Finset.mem_union_left _ hz)⟩
  have htop (b : E3) (hb : b ∈ B) (he : half b ∈ ex (B ∪ B.image half) u) :
      b ∈ ex B u := by
    apply mem_ex.mpr
    refine ⟨hb, ?_⟩
    intro z hz
    have hz' := (mem_ex.mp he).2 (half z)
      (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z, hz, rfl⟩))
    rw [hh z, hh b] at hz'
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    apply Finset.ext
    intro x
    constructor
    · intro hx
      rcases Finset.mem_union.mp (mem_ex.mp hx).1 with hxB | hxH
      · exact hbot x hxB hx
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hxH
        have hmax := (mem_ex.mp hx).2 b₀ (Finset.mem_union_left _ hb₀B)
        have hbmax := hb₀max b hb
        rw [hh b] at hmax
        linarith
    · intro hx
      obtain ⟨hxB, hxmax⟩ := mem_ex.mp hx
      apply mem_ex.mpr
      refine ⟨Finset.mem_union_left _ hxB, ?_⟩
      intro z hz
      rcases Finset.mem_union.mp hz with hzB | hzH
      · exact hxmax z hzB
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hzH
        have hbmax := hxmax b hb
        have hbase := hxmax b₀ hb₀B
        rw [hh b]
        linarith
  · intro hlt
    apply Finset.ext
    intro x
    constructor
    · intro hx
      rcases Finset.mem_union.mp (mem_ex.mp hx).1 with hxB | hxH
      · have hmax := (mem_ex.mp hx).2 (half b₀)
          (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b₀, hb₀B, rfl⟩))
        have hxmax := hb₀max x hxB
        rw [hh b₀] at hmax
        linarith
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hxH
        exact Finset.mem_image.mpr ⟨b, htop b hb hx, rfl⟩
    · intro hx
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hbB, hbmax⟩ := mem_ex.mp hb
      apply mem_ex.mpr
      refine ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hbB, rfl⟩), ?_⟩
      intro z hz
      rcases Finset.mem_union.mp hz with hzB | hzH
      · have hzmax := hb₀max z hzB
        have hbase := hbmax b₀ hb₀B
        rw [hh b]
        linarith
      · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hzH
        have hcmax := hbmax c hc
        rw [hh c, hh b]
        linarith
  · intro heq
    apply Finset.ext
    intro x
    constructor
    · intro hx
      rcases Finset.mem_union.mp (mem_ex.mp hx).1 with hxB | hxH
      · exact Finset.mem_union_left _ (hbot x hxB hx)
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hxH
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, htop b hb hx, rfl⟩)
    · intro hx
      rcases Finset.mem_union.mp hx with hxB | hxH
      · obtain ⟨hxB, hxmax⟩ := mem_ex.mp hxB
        apply mem_ex.mpr
        refine ⟨Finset.mem_union_left _ hxB, ?_⟩
        intro z hz
        rcases Finset.mem_union.mp hz with hzB | hzH
        · exact hxmax z hzB
        · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hzH
          have hbmax := hxmax b hb
          have hbase := hxmax b₀ hb₀B
          rw [hh b]
          linarith
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hxH
        obtain ⟨hbB, hbmax⟩ := mem_ex.mp hb
        apply mem_ex.mpr
        refine ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hbB, rfl⟩), ?_⟩
        intro z hz
        rcases Finset.mem_union.mp hz with hzB | hzH
        · have hzmax := hb₀max z hzB
          have hbase := hbmax b₀ hb₀B
          rw [hh b]
          linarith
        · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hzH
          have hcmax := hbmax c hc
          rw [hh c, hh b]
          linarith

namespace CodexW72713

lemma edge_card {B : Finset E3} {v : E3} (hP : Planar B v)
    (hC : ConvexPos B) {W : Finset E3} (hW : W ∈ pedges B) : W.card = 2 := by
  have hsub : W ⊆ B := mem_powerset.mp (mem_filter.mp hW).1
  obtain ⟨a, b, hab, he, _⟩ := hP.edge_ends hW
  have hv : pverts B = B := pverts_of_subset hC (Subset.refl B)
  have hf : W.filter (fun z => z ∈ pverts B) = W := by
    rw [hv]
    exact filter_eq_self.mpr hsub
  rw [hf] at he
  rw [he, card_pair hab]

lemma large_ex {B : Finset E3} {v u : E3} (hP : Planar B v)
    (hC : ConvexPos B) (hc : 3 ≤ (ex B u).card) : ex B u = B := by
  by_contra hne
  have he : ex B u ∈ pedges B := by
    apply mem_filter.mpr
    exact ⟨mem_powerset.mpr (ex_subset B u), ⟨u, rfl⟩, by omega, hne⟩
  have := CodexW72713.edge_card hP hC he
  omega

end CodexW72713

/-- The frustum over an `n`-gon has `n + 2` facets: the two bases and one side per edge of the base. -/
theorem facets_frus {n : ℕ} (hn : 3 ≤ n) : (facets (frus n)).card = n + 2 := by
  have hP := botN_planar hn
  have hC := botN_convexPos n
  have hB : ∀ b ∈ botN n, b 2 = 0 := by
    intro b hb
    obtain ⟨k, _, rfl⟩ := mem_image.mp hb
    simp [pb]
  have hne : (botN n).Nonempty := by
    apply card_pos.mp
    rw [botN_card]
    omega
  let S : Finset (Finset E3) :=
    insert (botN n) (insert ((botN n).image half)
      ((pedges (botN n)).image (fun W => W ∪ W.image half)))
  have hsub : facets (frus n) ⊆ S := by
    intro Z hZ
    obtain ⟨_, ⟨u, rfl⟩, hc, hp⟩ := mem_filter.mp hZ
    obtain ⟨b, hb⟩ := ex_nonempty hne u
    obtain ⟨hlo, hhi, heq⟩ := ex_frustum hB hb
    rcases lt_trichotomy ⟪u, apexA⟫ ⟪u, b⟫ with hl | he | hh
    · have hz : ex (frus n) u = ex (botN n) u := hlo hl
      rw [hz] at hc ⊢
      have hw := CodexW72713.large_ex hP hC hc
      simp [S, hw]
    · have hz : ex (frus n) u = ex (botN n) u ∪ (ex (botN n) u).image half := heq he
      have hc' : 2 ≤ (ex (botN n) u).card := by
        have hi : ((ex (botN n) u).image half).card ≤ (ex (botN n) u).card := card_image_le
        have hu := card_union_le (ex (botN n) u) ((ex (botN n) u).image half)
        rw [hz] at hc
        omega
      have hp' : ex (botN n) u ≠ botN n := by
        intro hw
        apply hp
        rw [hz, hw]
        rfl
      have hw : ex (botN n) u ∈ pedges (botN n) := by
        apply mem_filter.mpr
        exact ⟨mem_powerset.mpr (ex_subset _ _), ⟨u, rfl⟩, hc', hp'⟩
      apply mem_insert_of_mem
      apply mem_insert_of_mem
      exact mem_image.mpr ⟨ex (botN n) u, hw, hz.symm⟩
    · have hz : ex (frus n) u = (ex (botN n) u).image half := hhi hh
      have hc' : 3 ≤ (ex (botN n) u).card := by
        rw [hz] at hc
        exact hc.trans card_image_le
      have hw := CodexW72713.large_ex hP hC hc'
      rw [hz, hw]
      exact mem_insert_of_mem (mem_insert_self _ _)
  have he : (pedges (botN n)).card = n := by
    rw [← hP.card_pverts_eq, pverts_of_subset hC (Subset.refl _), botN_card]
  have hupper : (facets (frus n)).card ≤ n + 2 := by
    have h₁ := card_le_card hsub
    have h₂ := card_insert_le (botN n)
      (insert ((botN n).image half) ((pedges (botN n)).image (fun W => W ∪ W.image half)))
    have h₃ := card_insert_le ((botN n).image half)
      ((pedges (botN n)).image (fun W => W ∪ W.image half))
    have h₄ : ((pedges (botN n)).image (fun W => W ∪ W.image half)).card ≤ n := by
      calc
        _ ≤ (pedges (botN n)).card := card_image_le
        _ = n := he
    change (facets (frus n)).card ≤
      (insert (botN n) (insert ((botN n).image half)
        ((pedges (botN n)).image (fun W => W ∪ W.image half)))).card at h₁
    omega
  have hlower := verts_le (frus_convexPos hn) (frus_nonCoplanar hn)
  rw [frus_card] at hlower
  omega

/-- A point above the apex sees every vertex of the frustum. -/
theorem frus_visible {n : ℕ} (hn : 3 ≤ n) :
    ∃ O : E3, O ∉ convexHull ℝ (frus n : Set E3) ∧
      ∀ x ∈ frus n, segment ℝ O x ∩ convexHull ℝ (frus n : Set E3) = {x} := by
  let O : E3 := WithLp.toLp 2 ![0, -1, 2]
  let u : ℕ → E3 := fun k => WithLp.toLp 2 ![2 * (k : ℝ), -1, (k : ℝ) ^ 2 / 2]
  have hb (k j : ℕ) : ⟪u k, pb j⟫ = 2 * (k : ℝ) * (j : ℝ) - (j : ℝ) ^ 2 := by
    simp [u, pb, inner3, sub_eq_add_neg]
  have ha (k : ℕ) : ⟪u k, apexA⟫ = (k : ℝ) ^ 2 := by
    simp [u, apexA, inner3]
  have hh (k j : ℕ) :
      ⟪u k, half (pb j)⟫ = ((k : ℝ) ^ 2 + 2 * (k : ℝ) * (j : ℝ) - (j : ℝ) ^ 2) / 2 := by
    rw [half, inner_add_right, real_inner_smul_right, inner_sub_right, hb, ha]
    ring
  have ho (k : ℕ) : ⟪u k, O⟫ = (k : ℝ) ^ 2 + 1 := by
    simp [u, O, inner3]
    ring
  have hm (k : ℕ) : ∀ y ∈ frus n, ⟪u k, y⟫ ≤ (k : ℝ) ^ 2 := by
    intro y hy
    rcases mem_union.mp hy with hy | hy
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
      rw [hb]
      nlinarith [sq_nonneg ((k : ℝ) - (j : ℝ))]
    · obtain ⟨b, hbmem, rfl⟩ := mem_image.mp hy
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hbmem
      rw [hh]
      nlinarith [sq_nonneg ((k : ℝ) - (j : ℝ))]
  have hvis : ∀ x ∈ frus n,
      segment ℝ O x ∩ convexHull ℝ (frus n : Set E3) = {x} := by
    intro x hx
    have he : ∃ k : ℕ, ⟪u k, x⟫ = (k : ℝ) ^ 2 := by
      rcases mem_union.mp hx with hx | hx
      · obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
        refine ⟨k, ?_⟩
        rw [hb]
        ring
      · obtain ⟨b, hbmem, rfl⟩ := mem_image.mp hx
        obtain ⟨k, hk, rfl⟩ := mem_image.mp hbmem
        refine ⟨k, ?_⟩
        rw [hh]
        ring
    obtain ⟨k, hk⟩ := he
    apply visible_of_beyond hx (u := u k)
    · rw [hk]
      exact hm k
    · rw [hk, ho]
      linarith
  refine ⟨O, ?_, hvis⟩
  intro hO
  have hz : pb 0 ∈ frus n := by
    apply mem_union_left
    exact mem_image.mpr ⟨0, mem_range.mpr (by omega), rfl⟩
  have hmem : O ∈ segment ℝ O (pb 0) ∩ convexHull ℝ (frus n : Set E3) :=
    ⟨left_mem_segment ℝ O (pb 0), hO⟩
  rw [hvis (pb 0) hz] at hmem
  have heq := congrArg (fun x : E3 => x 2) (Set.mem_singleton_iff.mp hmem)
  change (2 : ℝ) = 0 at heq
  norm_num at heq

/-! ### Four facets: a tetrahedron seen from beyond two faces -/

/-- The corners of the standard tetrahedron. -/
def tet : Finset E3 :=
  {WithLp.toLp 2 ![0, 0, 0], WithLp.toLp 2 ![1, 0, 0], WithLp.toLp 2 ![0, 1, 0], WithLp.toLp 2 ![0, 0, 1]}

theorem tet_good : ConvexPos tet ∧ NonCoplanar tet ∧ (facets tet).card = 4 ∧ tet.card = 4 ∧
    ∃ O : E3, O ∉ convexHull ℝ (tet : Set E3) ∧
      ∀ x ∈ tet, segment ℝ O x ∩ convexHull ℝ (tet : Set E3) = {x} := by
  have hX : ConvexPos tet := by
    intro x hx
    simp only [tet, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · refine ⟨WithLp.toLp 2 ![-1, -1, -1], ?_⟩
      intro y hy hne
      simp only [tet, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> simp only [inner3] at * <;>
        norm_num [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at *
    · refine ⟨WithLp.toLp 2 ![1, 0, 0], ?_⟩
      intro y hy hne
      simp only [tet, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> simp only [inner3] at * <;>
        norm_num [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at *
    · refine ⟨WithLp.toLp 2 ![0, 1, 0], ?_⟩
      intro y hy hne
      simp only [tet, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> simp only [inner3] at * <;>
        norm_num [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at *
    · refine ⟨WithLp.toLp 2 ![0, 0, 1], ?_⟩
      intro y hy hne
      simp only [tet, mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl <;> simp only [inner3] at * <;>
        norm_num [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at *
  have hN : NonCoplanar tet := by
    refine ⟨WithLp.toLp 2 ![0, 0, 0], by simp [tet],
      WithLp.toLp 2 ![1, 0, 0], by simp [tet],
      WithLp.toLp 2 ![0, 1, 0], by simp [tet],
      WithLp.toLp 2 ![0, 0, 1], by simp [tet], ?_⟩
    norm_num [det3, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have hc : tet.card = 4 := by
    norm_num [tet, (WithLp.toLp_injective 2).eq_iff]
  have hf : (facets tet).card = 4 := by
    have hupper := facets_le hX hN
    have hlower := verts_le hX hN
    omega
  let O : E3 := WithLp.toLp 2 ![2, 2, -1]
  have hv : ∀ x ∈ tet, segment ℝ O x ∩ convexHull ℝ (tet : Set E3) = {x} := by
    intro x hx
    simp only [tet, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · apply visible_of_beyond (u := WithLp.toLp 2 ![0, 0, -1])
      · simp [tet]
      · intro y hy
        simp only [tet, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl <;> norm_num [inner3, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      · norm_num [O, inner3, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    · apply visible_of_beyond (u := WithLp.toLp 2 ![0, 0, -1])
      · simp [tet]
      · intro y hy
        simp only [tet, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl <;> norm_num [inner3, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      · norm_num [O, inner3, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    · apply visible_of_beyond (u := WithLp.toLp 2 ![0, 0, -1])
      · simp [tet]
      · intro y hy
        simp only [tet, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl <;> norm_num [inner3, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      · norm_num [O, inner3, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    · apply visible_of_beyond (u := WithLp.toLp 2 ![1, 1, 1])
      · simp [tet]
      · intro y hy
        simp only [tet, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl <;> norm_num [inner3, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      · norm_num [O, inner3, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  refine ⟨hX, hN, hf, hc, O, ?_, hv⟩
  intro hO
  have he := hv (WithLp.toLp 2 ![0, 0, 0]) (by simp [tet])
  have hm : O ∈ segment ℝ O (WithLp.toLp 2 ![0, 0, 0]) ∩
      convexHull ℝ (tet : Set E3) := ⟨left_mem_segment ℝ _ _, hO⟩
  rw [he] at hm
  have heq := Set.mem_singleton_iff.mp hm
  have hcoord := congrArg (fun z : E3 => z 0) heq
  norm_num [O] at hcoord

/-! ### Assembly -/

theorem exists_good (N : ℕ) (hN : 4 ≤ N) :
    ∃ X : Finset E3, ConvexPos X ∧ NonCoplanar X ∧ (facets X).card = N ∧ X.card = 2 * N - 4 ∧
      ∃ O : E3, O ∉ convexHull ℝ (X : Set E3) ∧
        ∀ x ∈ X, segment ℝ O x ∩ convexHull ℝ (X : Set E3) = {x} := by
  by_cases h4 : N = 4
  · subst h4
    obtain ⟨hc, hn, hf, hcard, O, hO, hvis⟩ := tet_good
    exact ⟨tet, hc, hn, hf, by rw [hcard], O, hO, hvis⟩
  · have hn : 3 ≤ N - 2 := by omega
    obtain ⟨O, hO, hvis⟩ := frus_visible hn
    refine ⟨frus (N - 2), frus_convexPos hn, frus_nonCoplanar hn, ?_, ?_, O, hO, hvis⟩
    · rw [facets_frus hn]
      omega
    · rw [frus_card]
      omega

lemma visibleVertices_hull {X : Finset E3} {O : E3} (hX : ConvexPos X)
    (hvis : ∀ x ∈ X, segment ℝ O x ∩ convexHull ℝ (X : Set E3) = {x}) :
    OMA.S_mo_376267.visibleVertices (convexHull ℝ (X : Set E3)) O = (X : Set E3) := by
  ext v
  simp only [OMA.S_mo_376267.visibleVertices, Set.mem_setOf_eq, extremePoints_hull hX, Finset.mem_coe]
  constructor
  · rintro ⟨hv, -⟩
    exact hv
  · intro hv
    exact ⟨hv, hvis v hv⟩

end

end PolytopeEuler

theorem OMA.solution : type_of% @OMA.S_mo_376267.main := by
  intro N hN
  refine ⟨?_, ?_⟩
  · obtain ⟨X, hX, hNc, hfac, hcard, O, hO, hvis⟩ := PolytopeEuler.exists_good N hN
    refine ⟨convexHull ℝ (X : Set PolytopeEuler.E3), O, PolytopeEuler.isPolytope3_hull hNc, ?_, hO, ?_⟩
    · rw [PolytopeEuler.stmt_facets_hull hX hNc, hfac]
    · rw [PolytopeEuler.visibleVertices_hull hX hvis, Set.ncard_coe_finset, hcard]
  · rintro k ⟨P, O, hP, hF, hO, rfl⟩
    have := PolytopeEuler.visible_le O hP
    omega
