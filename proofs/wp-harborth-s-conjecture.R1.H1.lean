import OMAReductions.R_wp_harborth_s_conjecture_R1
import Mathlib

/-!
# Fary's Theorem for Finite Simple Planar Graphs

We prove `OMA.R_wp_harborth_s_conjecture_R1.H1`: every finite simple graph `G` admitting a
crossing-free topological plane drawing (`IsPlanar G`) admits a crossing-free plane straight-line
drawing (`IsPlaneStraightLineDrawing G pos`).

## Proof overview
1. **Topological-to-lattice-minor bridge:** Adapted from the Apache-2.0 lattice-corridor and
   branch-partition machinery in `proofs/wp-barnette-s-conjecture.lean` (originally from
   OpenAI's `openai/math` repository). Every finite planar graph `G` is realized as a minor of a
   finite `(n + 1) x (m + 1)` rectangular grid graph (`n, m >= 1`).
2. **Combinatorial genus-0 dart maps:** We represent planar embeddings combinatorially via finite
   dart maps `(D, alpha, sigma)` with face permutation `phi = sigma * alpha` satisfying Euler's
   formula `V + F = E + 2`. The rectangular grid has an explicit genus-0 dart map. Contracting
   internal edges of an extended connected branch partition yields a connected genus-0 map whose
   underlying simple graph contains `G`; deleting self-loops and parallel edges makes it simple,
   and iteratively inserting leaves and chords produces a simple connected genus-0 triangulation
   `T` containing `G` as a subgraph.
3. **Contractible edge lemma:** Using exactness of the dual coboundary on genus-0 maps
   (`im(delta) = ker(partial)`), any simple triangulation `T` on at least 4 vertices has an
   interior neighbor `u` of an outer vertex `v0` such that `v0 u` lies in no separating triangle,
   so contracting `v0 u` and removing the two resulting parallel edges yields a smaller simple
   triangulation `T'`.
4. **Direct face-region induction and straight-line embedding:** By strong induction on `|V(T)|`
   along edge uncontraction, we assign each vertex `z` a 3-coloring `reg z : F_int(T) -> Fin 3`
   of the interior faces such that for every edge `a b` and every vertex `z != a, b`, some color
   `c : Fin 3` satisfies `R a c ⊂ R z c` and `R b c ⊂ R z c`. Counting faces in each color class
   gives barycentric coordinates `(f_0(z), f_1(z), f_2(z))` with constant sum `|F_int(T)|`, and
   projecting to `(f_0(z), f_1(z))` yields a plane straight-line drawing of `T` (hence of `G`) by
   elementary linear inequalities and pigeonhole on `Fin 3`.

-- Credit: @carterleffen
-/

namespace FaryProof

open OMA.S_wp_harborth_s_conjecture

-- ============================================================================
-- Section 1: Topological Plane Embeddings to Finite Grid Minors
-- (Adapted from Apache-2.0 Barnette lattice-minor bridge, OpenAI openai/math)
-- ============================================================================

section TopoBridge
open scoped unitInterval

structure PlaneEmbedding {V : Type*} (G : SimpleGraph V) where
  point : V → ℝ × ℝ
  point_injective : Function.Injective point
  arc : ∀ (v w : V), G.Adj v w → Path (point v) (point w)
  arc_injective : ∀ (v w : V) (h : G.Adj v w), Function.Injective (arc v w h)
  arc_reverse : ∀ (v w : V) (h : G.Adj v w), arc w v h.symm = (arc v w h).symm
  arc_avoids_vertices : ∀ (v w : V) (h : G.Adj v w) (t : unitInterval) (z : V),
    arc v w h t = point z → (t = 0 ∧ z = v) ∨ (t = 1 ∧ z = w)
  interiors_disjoint : ∀ (v w x y : V) (h : G.Adj v w) (k : G.Adj x y)
    (t s : unitInterval), t ≠ 0 → t ≠ 1 → s ≠ 0 → s ≠ 1 →
    arc v w h t = arc x y k s → (v = x ∧ w = y) ∨ (v = y ∧ w = x)

private def planeToProd (p : Plane) : ℝ × ℝ := (p 0, p 1)

private lemma planeToProd_injective : Function.Injective planeToProd := by
  intro p q h
  ext i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

private lemma planeToProd_continuous : Continuous planeToProd :=
  Continuous.prodMk ((EuclideanSpace.proj (0 : Fin 2)).continuous)
    ((EuclideanSpace.proj (1 : Fin 2)).continuous)

private theorem planeEmbeddingOfIsPlanar {V : Type} {G : SimpleGraph V}
    (hp : IsPlanar G) : Nonempty (PlaneEmbedding G) := by
  classical
  obtain ⟨pos, A, hi, hinj, hend, hav, hdis⟩ := hp
  let pos' : V → ℝ × ℝ := fun v => planeToProd (pos v)
  have hi' : Function.Injective pos' := planeToProd_injective.comp hi
  let e {v w : V} (h : G.Adj v w) : G.edgeSet := ⟨s(v, w), h⟩
  have rev {v w : V} (h : G.Adj v w) : e h.symm = e h := Subtype.ext (Sym2.eq_swap ..)
  have ends {v w : V} (h : G.Adj v w) :
      (pos v = A (e h) 0 ∧ pos w = A (e h) 1) ∨ (pos v = A (e h) 1 ∧ pos w = A (e h) 0) :=
    Sym2.eq_iff.mp (hend (e h))
  let f {v w : V} (h : G.Adj v w) : unitInterval → unitInterval :=
    if pos v = A (e h) 0 then id else unitInterval.symm
  let p {v w : V} (h : G.Adj v w) : Path (pos' v) (pos' w) := {
    toFun := fun t => planeToProd (A (e h) (f h t))
    continuous_toFun := planeToProd_continuous.comp
      ((A (e h)).continuous.comp (by
        dsimp [f]; split <;> first | exact continuous_id | exact unitInterval.continuous_symm))
    source' := by
      rcases ends h with ⟨a, b⟩ | ⟨a, b⟩
      · simp [pos', f, a]
      · have hn : pos v ≠ A (e h) 0 := fun he => h.ne (hi (he.trans b.symm))
        simp only [pos', f, if_neg hn, unitInterval.symm_zero]
        exact congrArg planeToProd a.symm
    target' := by
      rcases ends h with ⟨a, b⟩ | ⟨a, b⟩
      · simp [pos', f, a, b]
      · have hn : pos v ≠ A (e h) 0 := fun he => h.ne (hi (he.trans b.symm))
        simp [pos', f, hn, b] }
  have interior {v w : V} (h : G.Adj v w) (t : unitInterval) (h0 : t ≠ 0) (h1 : t ≠ 1) :
      ((f h t : unitInterval) : ℝ) ∈ Set.Ioo 0 1 := by
    have a : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (fun he => h0 (Subtype.ext he.symm))
    have b : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 (fun he => h1 (Subtype.ext he))
    dsimp [f]; split
    · exact ⟨a, b⟩
    · exact ⟨by change 0 < 1 - (t : ℝ); linarith, by change 1 - (t : ℝ) < 1; linarith⟩
  refine ⟨⟨pos', hi', fun _ _ h => p h, ?_, ?_, ?_, ?_⟩⟩
  · intro v w h
    exact planeToProd_injective.comp ((hinj (e h)).comp (by
      dsimp [f]; split <;> first | exact Function.injective_id | exact unitInterval.symm_bijective.injective))
  · intro v w h
    apply Path.ext; funext t
    change planeToProd (A (e h.symm) (f h.symm t)) =
      planeToProd (A (e h) (f h (unitInterval.symm t)))
    congr 1
    dsimp only [f]; rw [rev h]
    rcases ends h with ⟨a, b⟩ | ⟨a, b⟩
    · have hn : pos w ≠ A (e h) 0 := fun he => h.ne (hi (a.trans he.symm))
      simp [a, hn]
    · have hn : pos v ≠ A (e h) 0 := fun he => h.ne (hi (he.trans b.symm))
      simp [b, hn]
  · intro v w h t z he
    by_cases h0 : t = 0
    · subst t; exact Or.inl ⟨rfl, hi' (he.symm.trans (p h).source)⟩
    by_cases h1 : t = 1
    · subst t; exact Or.inr ⟨rfl, hi' (he.symm.trans (p h).target)⟩
    exact False.elim (hav _ _ (interior h t h0 h1) z (planeToProd_injective he))
  · intro v w x y h k t s a b c d he
    apply Sym2.eq_iff.mp
    have he' : A (e h) (f h t) = A (e k) (f k s) := planeToProd_injective he
    exact congrArg Subtype.val (show e h = e k from by
      by_contra hn
      exact hdis _ _ hn _ _ (interior h t a b) (interior k s c d) he')

namespace PlaneEmbedding
noncomputable section

variable {V : Type*} {G : SimpleGraph V} (E : PlaneEmbedding G)

def curve (d : G.Dart) : Path (E.point d.fst) (E.point d.snd) :=
  E.arc d.fst d.snd d.adj

@[local simp] theorem curve_zero (d : G.Dart) : E.curve d 0 = E.point d.fst :=
  (E.curve d).source

@[local simp] theorem curve_one (d : G.Dart) : E.curve d 1 = E.point d.snd :=
  (E.curve d).target

theorem curve_injective (d : G.Dart) : Function.Injective (E.curve d) :=
  E.arc_injective d.fst d.snd d.adj

theorem curve_symm (d : G.Dart) (t : unitInterval) :
    E.curve d.symm t = E.curve d (unitInterval.symm t) := by
  change E.arc d.snd d.fst d.adj.symm t = _
  rw [E.arc_reverse]
  rfl

theorem curve_eq_point_iff (d : G.Dart) (t : unitInterval) (v : V) :
    E.curve d t = E.point v ↔ (t = 0 ∧ v = d.fst) ∨ (t = 1 ∧ v = d.snd) := by
  constructor
  · exact E.arc_avoids_vertices d.fst d.snd d.adj t v
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

theorem curve_eq_curve_interior {d e : G.Dart} {t s : unitInterval}
    (ht₀ : t ≠ 0) (ht₁ : t ≠ 1) (hs₀ : s ≠ 0) (hs₁ : s ≠ 1)
    (h : E.curve d t = E.curve e s) : d = e ∨ d = e.symm := by
  rcases E.interiors_disjoint d.fst d.snd e.fst e.snd d.adj e.adj
    t s ht₀ ht₁ hs₀ hs₁ h with h | h
  · exact Or.inl (SimpleGraph.Dart.ext _ _ (Prod.ext h.1 h.2))
  · exact Or.inr (SimpleGraph.Dart.ext _ _ (Prod.ext h.1 h.2))

private def third : unitInterval := ⟨1 / 3, by norm_num⟩
private def twoThirds : unitInterval := ⟨2 / 3, by norm_num⟩

def trace (d : G.Dart) (a b : unitInterval) : Set (ℝ × ℝ) :=
  (E.curve d) '' Set.Icc a b

theorem trace_compact (d : G.Dart) (a b : unitInterval) : IsCompact (E.trace d a b) :=
  isCompact_Icc.image (E.curve d).continuous

theorem trace_preconnected (d : G.Dart) (a b : unitInterval) : IsPreconnected (E.trace d a b) :=
  isPreconnected_Icc.image _ (E.curve d).continuous.continuousOn

def branch (v : V) : Set (ℝ × ℝ) :=
  {E.point v} ∪ ⋃ d : {d : G.Dart // d.fst = v}, E.trace d.val 0 third

def core (d : G.Dart) : Set (ℝ × ℝ) := E.trace d third twoThirds

theorem branch_point (v : V) : E.point v ∈ E.branch v := Or.inl rfl

theorem branch_compact [Finite V] (v : V) : IsCompact (E.branch v) := by
  classical
  have : Finite G.Dart := Finite.of_injective SimpleGraph.Dart.toProd
    SimpleGraph.Dart.toProd_injective
  exact isCompact_singleton.union (isCompact_iUnion fun d => E.trace_compact d.val 0 third)

theorem core_compact (d : G.Dart) : IsCompact (E.core d) := E.trace_compact _ _ _

theorem core_preconnected (d : G.Dart) : IsPreconnected (E.core d) := E.trace_preconnected _ _ _

private theorem initial_meeting {d e : G.Dart} {t s : unitInterval}
    (ht : (t : ℝ) ≤ 1 / 3) (hs : (s : ℝ) ≤ 1 / 3)
    (h : E.curve d t = E.curve e s) : d.fst = e.fst := by
  have ht₁ : t ≠ 1 := by intro heq; subst t; norm_num at ht
  have hs₁ : s ≠ 1 := by intro heq; subst s; norm_num at hs
  by_cases ht₀ : t = 0
  · subst t; rw [E.curve_zero] at h
    rcases (E.curve_eq_point_iff e s d.fst).mp h.symm with h | h
    · exact h.2
    · exact (hs₁ h.1).elim
  by_cases hs₀ : s = 0
  · subst s; rw [E.curve_zero] at h
    rcases (E.curve_eq_point_iff d t e.fst).mp h with h | h
    · exact h.2.symm
    · exact (ht₁ h.1).elim
  rcases E.curve_eq_curve_interior ht₀ ht₁ hs₀ hs₁ h with heq | heq
  · exact congrArg (fun d : G.Dart => d.fst) heq
  · subst d; rw [E.curve_symm] at h
    have hp := congrArg Subtype.val (E.curve_injective e h)
    simp only [unitInterval.coe_symm_eq] at hp
    linarith

theorem branch_disjoint {v w : V} (hvw : v ≠ w) : Disjoint (E.branch v) (E.branch w) := by
  rw [Set.disjoint_left]
  intro p hp hq
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · exact hvw (E.point_injective (hp.symm.trans hq))
  · obtain ⟨⟨d, hd⟩, t, ht, heq⟩ := Set.mem_iUnion.mp hq
    have ha : E.curve d t = E.point v := heq.trans hp
    rcases (E.curve_eq_point_iff d t v).mp ha with ha | ha
    · exact hvw (ha.2.trans hd)
    · have : (1 : unitInterval) ≤ third := ha.1 ▸ ht.2
      change (1 : ℝ) ≤ 1 / 3 at this; norm_num at this
  · obtain ⟨⟨d, hd⟩, t, ht, heq⟩ := Set.mem_iUnion.mp hp
    have ha : E.curve d t = E.point w := heq.trans hq
    rcases (E.curve_eq_point_iff d t w).mp ha with ha | ha
    · exact hvw (hd.symm.trans ha.2.symm)
    · have : (1 : unitInterval) ≤ third := ha.1 ▸ ht.2
      change (1 : ℝ) ≤ 1 / 3 at this; norm_num at this
  · obtain ⟨⟨d, hd⟩, t, ht, heq⟩ := Set.mem_iUnion.mp hp
    obtain ⟨⟨e, he⟩, s, hs, heq'⟩ := Set.mem_iUnion.mp hq
    exact hvw (hd.symm.trans ((E.initial_meeting ht.2 hs.2 (heq.trans heq'.symm)).trans he))

private theorem middle_nonendpoint {t : unitInterval} (ht : t ∈ Set.Icc third twoThirds) :
    t ≠ 0 ∧ t ≠ 1 := by
  constructor
  · intro h; have hh : (1 : ℝ) / 3 ≤ t := ht.1; rw [h] at hh; norm_num at hh
  · intro h; have hh : (t : ℝ) ≤ 2 / 3 := ht.2; rw [h] at hh; norm_num at hh

theorem core_avoids_vertices (d : G.Dart) (v : V) : E.point v ∉ E.core d := by
  rintro ⟨t, ht, heq⟩
  have hn := middle_nonendpoint ht
  rcases (E.curve_eq_point_iff d t v).mp heq with h | h
  · exact hn.1 h.1
  · exact hn.2 h.1

theorem core_disjoint {d e : G.Dart} (hde : d.edge ≠ e.edge) :
    Disjoint (E.core d) (E.core e) := by
  rw [Set.disjoint_left]
  rintro p ⟨t, ht, heq⟩ ⟨s, hs, heq'⟩
  obtain ⟨ht₀, ht₁⟩ := middle_nonendpoint ht
  obtain ⟨hs₀, hs₁⟩ := middle_nonendpoint hs
  rcases E.curve_eq_curve_interior ht₀ ht₁ hs₀ hs₁ (heq.trans heq'.symm) with h | h
  · exact hde (congrArg SimpleGraph.Dart.edge h)
  · exact hde ((congrArg SimpleGraph.Dart.edge h).trans e.edge_symm)

theorem branch_core_disjoint {v : V} {e : G.Dart}
    (hv₁ : v ≠ e.fst) (hv₂ : v ≠ e.snd) : Disjoint (E.branch v) (E.core e) := by
  rw [Set.disjoint_left]
  intro p hp hq
  rcases hp with hp | hp
  · exact E.core_avoids_vertices e v (hp ▸ hq)
  obtain ⟨⟨d, hd⟩, t, ht, heq⟩ := Set.mem_iUnion.mp hp
  obtain ⟨s, hs, heq'⟩ := hq
  have h : E.curve d t = E.curve e s := heq.trans heq'.symm
  obtain ⟨hs₀, hs₁⟩ := middle_nonendpoint hs
  have ht₁ : t ≠ 1 := by
    intro heq; have hh : (t : ℝ) ≤ 1 / 3 := ht.2; rw [heq] at hh; norm_num at hh
  by_cases ht₀ : t = 0
  · subst t; rw [E.curve_zero] at h
    rcases (E.curve_eq_point_iff e s d.fst).mp h.symm with h | h
    · exact hs₀ h.1
    · exact hs₁ h.1
  rcases E.curve_eq_curve_interior ht₀ ht₁ hs₀ hs₁ h with h | h
  · exact hv₁ (hd.symm.trans (congrArg (fun d : G.Dart => d.fst) h))
  · exact hv₂ (hd.symm.trans (congrArg (fun d : G.Dart => d.fst) h))

theorem branch_preconnected (v : V) : IsPreconnected (E.branch v) := by
  apply isPreconnected_of_forall (E.point v)
  intro y hy
  rcases hy with hy | hy
  · exact ⟨{E.point v}, Set.subset_union_left, rfl, hy, isPreconnected_singleton⟩
  · obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hy
    refine ⟨E.trace d.val 0 third, fun x hx => Or.inr (Set.mem_iUnion.mpr ⟨d, hx⟩),
      ?_, hd, E.trace_preconnected _ _ _⟩
    refine ⟨0, ⟨le_rfl, by change (0 : ℝ) ≤ 1 / 3; norm_num⟩, ?_⟩
    simpa only [E.curve_zero] using congrArg E.point d.property

theorem branch_connected (v : V) : IsConnected (E.branch v) :=
  ⟨⟨_, E.branch_point v⟩, E.branch_preconnected v⟩

private theorem third_le_twoThirds : third ≤ twoThirds := by
  change (1 : ℝ) / 3 ≤ 2 / 3; norm_num

private theorem symm_third : unitInterval.symm third = twoThirds := by
  apply Subtype.ext; change 1 - (1 : ℝ) / 3 = 2 / 3; norm_num

theorem core_connected (d : G.Dart) : IsConnected (E.core d) :=
  ⟨⟨E.curve d third, third, ⟨le_rfl, third_le_twoThirds⟩, rfl⟩, E.core_preconnected d⟩

theorem branch_core_meets (d : G.Dart) :
    (E.branch d.fst ∩ E.core d).Nonempty ∧ (E.branch d.snd ∩ E.core d).Nonempty := by
  constructor
  · refine ⟨E.curve d third, ?_, third, ⟨le_rfl, third_le_twoThirds⟩, rfl⟩
    refine Or.inr (Set.mem_iUnion.mpr ⟨⟨d, rfl⟩, third, ⟨by change (0 : ℝ) ≤ 1 / 3; norm_num, le_rfl⟩, rfl⟩)
  · refine ⟨E.curve d twoThirds, ?_, twoThirds, ⟨third_le_twoThirds, le_rfl⟩, rfl⟩
    refine Or.inr (Set.mem_iUnion.mpr ⟨⟨d.symm, rfl⟩, third,
      ⟨by change (0 : ℝ) ≤ 1 / 3; norm_num, le_rfl⟩, by rw [E.curve_symm, symm_third]⟩)

theorem finite_positive_radius {ι : Type*} [Finite ι] (r : ι → ℝ)
    (hr : ∀ i, 0 < r i) : ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ r i := by
  classical
  let _ := Fintype.ofFinite ι
  have aux (s : Finset ι) : ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ s, δ ≤ r i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert a s _ ih =>
      obtain ⟨δ, hδ, h⟩ := ih
      refine ⟨min δ (r a), lt_min hδ (hr a), ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h i hi)
  obtain ⟨δ, hδ, h⟩ := aux Finset.univ
  exact ⟨δ, hδ, fun i => h i (Finset.mem_univ i)⟩

theorem uniform_thickening {ι : Type*} [Finite ι] (K : ι → Set (ℝ × ℝ))
    (hK : ∀ i, IsCompact (K i)) (R : ι → ι → Prop)
    (hR : ∀ i j, R i j → Disjoint (K i) (K j)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i j, R i j →
      Disjoint (Metric.thickening δ (K i)) (Metric.thickening δ (K j)) := by
  classical
  let J := {p : ι × ι // R p.1 p.2}
  have hex (p : J) : ∃ δ : ℝ, 0 < δ ∧
      Disjoint (Metric.thickening δ (K p.val.1)) (Metric.thickening δ (K p.val.2)) :=
    (hR _ _ p.property).exists_thickenings (hK _) (hK _).isClosed
  choose r hr hd using hex
  obtain ⟨δ, hδ, hle⟩ := finite_positive_radius r hr
  refine ⟨δ, hδ, ?_⟩
  intro i j hij
  let p : J := ⟨(i, j), hij⟩
  exact (hd p).mono (Metric.thickening_mono (hle p) _) (Metric.thickening_mono (hle p) _)

end
end PlaneEmbedding

namespace SquareGrid
noncomputable section

def graph : SimpleGraph (ℤ × ℤ) where
  Adj a b := ((a.1 + 1 = b.1 ∨ b.1 + 1 = a.1) ∧ a.2 = b.2) ∨
    ((a.2 + 1 = b.2 ∨ b.2 + 1 = a.2) ∧ a.1 = b.1)
  symm := ⟨by
    intro a b h
    rcases h with ⟨h, he⟩ | ⟨h, he⟩
    · exact Or.inl ⟨h.symm, he.symm⟩
    · exact Or.inr ⟨h.symm, he.symm⟩⟩
  loopless := ⟨by intro a h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> omega⟩

def cell (δ : ℝ) (z : ℤ × ℤ) : Set (ℝ × ℝ) :=
  Set.Icc (δ * z.1) (δ * ((z.1 : ℝ) + 1)) ×ˢ Set.Icc (δ * z.2) (δ * ((z.2 : ℝ) + 1))

def cells (δ : ℝ) (K : Set (ℝ × ℝ)) : Set (ℤ × ℤ) :=
  {z | (cell δ z ∩ K).Nonempty}

theorem cell_closed (δ : ℝ) (z : ℤ × ℤ) : IsClosed (cell δ z) :=
  isClosed_Icc.prod isClosed_Icc

theorem cell_cover {δ : ℝ} (hδ : 0 < δ) (p : ℝ × ℝ) : ∃ z, p ∈ cell δ z := by
  refine ⟨(⌊p.1 / δ⌋, ⌊p.2 / δ⌋), ?_⟩
  constructor <;> constructor
  · exact by simpa only [mul_comm] using (le_div_iff₀ hδ).mp (Int.floor_le (p.1 / δ))
  · exact le_of_lt (by simpa only [mul_comm] using (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one (p.1 / δ)))
  · exact by simpa only [mul_comm] using (le_div_iff₀ hδ).mp (Int.floor_le (p.2 / δ))
  · exact le_of_lt (by simpa only [mul_comm] using (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one (p.2 / δ)))

theorem subset_union_cells {δ : ℝ} (hδ : 0 < δ) (K : Set (ℝ × ℝ)) :
    K ⊆ ⋃ z : cells δ K, cell δ z.val := by
  intro p hp
  obtain ⟨z, hz⟩ := cell_cover hδ p
  exact Set.mem_iUnion.mpr ⟨⟨z, p, hz, hp⟩, hz⟩

private theorem int_bound_of_cell {δ R : ℝ} (hδ : 0 < δ) {a : ℤ} {x : ℝ}
    (hx : -R ≤ x ∧ x ≤ R) (ha : δ * a ≤ x ∧ x ≤ δ * ((a : ℝ) + 1)) :
    -(R / δ + 1) ≤ (a : ℝ) ∧ (a : ℝ) ≤ R / δ + 1 := by
  have hu : (a : ℝ) ≤ R / δ := (le_div_iff₀ hδ).mpr (by nlinarith [ha.1, hx.2])
  have hl : -R / δ ≤ (a : ℝ) + 1 := (div_le_iff₀ hδ).mpr (by nlinarith [ha.2, hx.1])
  rw [neg_div] at hl
  constructor <;> linarith

theorem cells_finite {δ : ℝ} (hδ : 0 < δ) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) : (cells δ K).Finite := by
  obtain ⟨R, _, hR⟩ := hK.isBounded.exists_pos_norm_le
  obtain ⟨N, hN⟩ := exists_int_ge (R / δ + 1)
  apply ((Set.finite_Icc (-N) N).prod (Set.finite_Icc (-N) N)).subset
  rintro z ⟨p, hp, hpK⟩
  have hp₁ : -R ≤ p.1 ∧ p.1 ≤ R := abs_le.mp ((norm_fst_le p).trans (hR p hpK))
  have hp₂ : -R ≤ p.2 ∧ p.2 ≤ R := abs_le.mp ((norm_snd_le p).trans (hR p hpK))
  obtain ⟨hz₁, hz₁'⟩ := int_bound_of_cell hδ hp₁ hp.1
  obtain ⟨hz₂, hz₂'⟩ := int_bound_of_cell hδ hp₂ hp.2
  have hb₁ : (-(N : ℝ)) ≤ z.1 ∧ (z.1 : ℝ) ≤ N := by constructor <;> linarith
  have hb₂ : (-(N : ℝ)) ≤ z.2 ∧ (z.2 : ℝ) ≤ N := by constructor <;> linarith
  exact ⟨⟨by exact_mod_cast hb₁.1, by exact_mod_cast hb₁.2⟩,
    ⟨by exact_mod_cast hb₂.1, by exact_mod_cast hb₂.2⟩⟩

theorem dist_le_of_mem_cell {δ : ℝ} {z : ℤ × ℤ} {p q : ℝ × ℝ}
    (hp : p ∈ cell δ z) (hq : q ∈ cell δ z) : dist p q ≤ δ := by
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
  constructor <;> rw [abs_le] <;> constructor <;>
    nlinarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2, hq.1.1, hq.1.2, hq.2.1, hq.2.2]

theorem cell_subset_thickening {δ ε : ℝ} (hδε : δ < ε) {K : Set (ℝ × ℝ)}
    {z : ℤ × ℤ} (hz : z ∈ cells δ K) : cell δ z ⊆ Metric.thickening ε K := by
  obtain ⟨q, hq, hqK⟩ := hz
  intro p hp
  exact Metric.mem_thickening_iff.mpr ⟨q, hqK, (dist_le_of_mem_cell hp hq).trans_lt hδε⟩

theorem cells_disjoint {δ ε : ℝ} (hδε : δ < ε) {K L : Set (ℝ × ℝ)}
    (hKL : Disjoint (Metric.thickening ε K) (Metric.thickening ε L)) :
    Disjoint (cells δ K) (cells δ L) := by
  rw [Set.disjoint_left] at hKL ⊢
  intro z hz hz'
  have ⟨p, hp, _⟩ := hz
  exact hKL (cell_subset_thickening hδε hz hp) (cell_subset_thickening hδε hz' hp)

theorem finite_closed_cover_preconnected {ι α : Type*} [Finite ι] [TopologicalSpace α]
    (H : SimpleGraph ι) (K : Set α) (C : ι → Set α)
    (hK : IsPreconnected K) (hC : ∀ i, IsClosed (C i))
    (hcover : K ⊆ ⋃ i, C i) (hne : ∀ i, (K ∩ C i).Nonempty)
    (hjoin : ∀ p ∈ K, ∀ i j, p ∈ C i → p ∈ C j → H.Reachable i j) :
    H.Preconnected := by
  classical
  intro a b
  by_contra hab
  let U : Set α := ⋃ i : {i // H.Reachable a i}, C i.val
  let W : Set α := ⋃ i : {i // ¬H.Reachable a i}, C i.val
  have hU : IsClosed U := isClosed_iUnion_of_finite (fun i => hC i.val)
  have hW : IsClosed W := isClosed_iUnion_of_finite (fun i => hC i.val)
  have hUW : K ⊆ U ∪ W := by
    intro p hp
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover hp)
    by_cases hai : H.Reachable a i
    · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨i, hai⟩, hi⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨i, hai⟩, hi⟩)
  have haU : (K ∩ U).Nonempty := by
    obtain ⟨p, hpK, hpa⟩ := hne a
    exact ⟨p, hpK, Set.mem_iUnion.mpr ⟨⟨a, .rfl⟩, hpa⟩⟩
  have hbW : (K ∩ W).Nonempty := by
    obtain ⟨p, hpK, hpb⟩ := hne b
    exact ⟨p, hpK, Set.mem_iUnion.mpr ⟨⟨b, hab⟩, hpb⟩⟩
  obtain ⟨p, hpK, hpU, hpW⟩ := isPreconnected_closed_iff.mp hK U W hU hW hUW haU hbW
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hpU
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hpW
  exact j.property (i.property.trans (hjoin p hpK i.val j.val hi hj))

private theorem coordinates_close {δ : ℝ} (hδ : 0 < δ) {a b : ℤ} {p : ℝ}
    (ha : δ * a ≤ p ∧ p ≤ δ * ((a : ℝ) + 1))
    (hb : δ * b ≤ p ∧ p ≤ δ * ((b : ℝ) + 1)) :
    a ≤ b + 1 ∧ b ≤ a + 1 := by
  have hab : (a : ℝ) ≤ (b : ℝ) + 1 := (mul_le_mul_iff_right₀ hδ).mp (ha.1.trans hb.2)
  have hba : (b : ℝ) ≤ (a : ℝ) + 1 := (mul_le_mul_iff_right₀ hδ).mp (hb.1.trans ha.2)
  exact ⟨by exact_mod_cast hab, by exact_mod_cast hba⟩

theorem reachable_of_common_point {δ : ℝ} (hδ : 0 < δ) {K : Set (ℝ × ℝ)}
    {p : ℝ × ℝ} (hp : p ∈ K) (a b : cells δ K)
    (ha : p ∈ cell δ a.val) (hb : p ∈ cell δ b.val) :
    (graph.induce (cells δ K)).Reachable a b := by
  obtain ⟨hx, hx'⟩ := coordinates_close hδ ha.1 hb.1
  obtain ⟨hy, hy'⟩ := coordinates_close hδ ha.2 hb.2
  let c : cells δ K := ⟨(b.val.1, a.val.2), p, ⟨hb.1, ha.2⟩, hp⟩
  have hac : (graph.induce (cells δ K)).Reachable a c := by
    by_cases h : a.val.1 = b.val.1
    · have heq : a = c := Subtype.ext (Prod.ext h rfl); rw [← heq]
    · apply SimpleGraph.Adj.reachable; change graph.Adj a.val c.val
      exact Or.inl ⟨by dsimp [c]; omega, rfl⟩
  have hcb : (graph.induce (cells δ K)).Reachable c b := by
    by_cases h : a.val.2 = b.val.2
    · have heq : c = b := Subtype.ext (Prod.ext rfl h); rw [heq]
    · apply SimpleGraph.Adj.reachable; change graph.Adj c.val b.val
      exact Or.inr ⟨by dsimp [c]; omega, rfl⟩
  exact hac.trans hcb

theorem cells_connected {δ : ℝ} (hδ : 0 < δ) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hc : IsConnected K) :
    (graph.induce (cells δ K)).Connected := by
  classical
  let _ : Fintype (cells δ K) := (cells_finite hδ hK).fintype
  have hone : Nonempty (cells δ K) := by
    obtain ⟨p, hp⟩ := hc.nonempty
    obtain ⟨z, hz⟩ := cell_cover hδ p
    exact ⟨⟨z, p, hz, hp⟩⟩
  refine ⟨finite_closed_cover_preconnected _ K (fun z : cells δ K => cell δ z.val)
    hc.isPreconnected (fun _ => cell_closed _ _) (subset_union_cells hδ K) ?_ ?_⟩
  · intro z; obtain ⟨p, hp, hpK⟩ := z.property; exact ⟨p, hpK, hp⟩
  · intro p hp a b ha hb; exact reachable_of_common_point hδ hp a b ha hb

end
end SquareGrid

structure CorridorModel {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) where
  branch : V → Set W
  corridor : G.Dart → Set W
  branch_finite : ∀ v, (branch v).Finite
  corridor_finite : ∀ d, (corridor d).Finite
  branch_connected : ∀ v, (H.induce (branch v)).Connected
  corridor_connected : ∀ d, (H.induce (corridor d)).Connected
  branches_disjoint : ∀ v w, v ≠ w → Disjoint (branch v) (branch w)
  corridors_disjoint : ∀ d e, d.edge ≠ e.edge → Disjoint (corridor d) (corridor e)
  nonincident_disjoint : ∀ v d, v ≠ d.fst → v ≠ d.snd → Disjoint (branch v) (corridor d)
  incident_meets : ∀ d, (branch d.fst ∩ corridor d).Nonempty ∧ (branch d.snd ∩ corridor d).Nonempty

namespace PlaneEmbedding
noncomputable section

variable {V : Type*} [Fintype V] {G : SimpleGraph V} (E : PlaneEmbedding G)

private def allSets : V ⊕ G.Dart → Set (ℝ × ℝ)
  | .inl v => E.branch v
  | .inr d => E.core d

private def apart : V ⊕ G.Dart → V ⊕ G.Dart → Prop
  | .inl v, .inl w => v ≠ w
  | .inl v, .inr d => v ≠ d.fst ∧ v ≠ d.snd
  | .inr d, .inl v => v ≠ d.fst ∧ v ≠ d.snd
  | .inr d, .inr e => d.edge ≠ e.edge

private theorem allSets_compact (i : V ⊕ G.Dart) : IsCompact (E.allSets i) := by
  cases i with
  | inl v => exact E.branch_compact v
  | inr d => exact E.core_compact d

omit [Fintype V] in
private theorem allSets_disjoint (i j : V ⊕ G.Dart) (h : apart i j) :
    Disjoint (E.allSets i) (E.allSets j) := by
  cases i with
  | inl v =>
    cases j with
    | inl w => exact E.branch_disjoint h
    | inr d => exact E.branch_core_disjoint h.1 h.2
  | inr d =>
    cases j with
    | inl v => exact (E.branch_core_disjoint h.1 h.2).symm
    | inr e => exact E.core_disjoint h

include E in
theorem exists_lattice_corridor_model : Nonempty (CorridorModel G SquareGrid.graph) := by
  classical
  have : Finite G.Dart := Finite.of_injective SimpleGraph.Dart.toProd
    SimpleGraph.Dart.toProd_injective
  obtain ⟨ε, hε, hsep⟩ := uniform_thickening E.allSets E.allSets_compact apart E.allSets_disjoint
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hδε : δ < ε := half_lt_self hε
  have hdis (i j : V ⊕ G.Dart) (h : apart i j) :
      Disjoint (SquareGrid.cells δ (E.allSets i)) (SquareGrid.cells δ (E.allSets j)) :=
    SquareGrid.cells_disjoint hδε (hsep i j h)
  refine ⟨{
    branch := fun v => SquareGrid.cells δ (E.branch v)
    corridor := fun d => SquareGrid.cells δ (E.core d)
    branch_finite := fun v => SquareGrid.cells_finite hδ (E.branch_compact v)
    corridor_finite := fun d => SquareGrid.cells_finite hδ (E.core_compact d)
    branch_connected := fun v => SquareGrid.cells_connected hδ (E.branch_compact v) (E.branch_connected v)
    corridor_connected := fun d => SquareGrid.cells_connected hδ (E.core_compact d) (E.core_connected d)
    branches_disjoint := fun v w h => hdis (.inl v) (.inl w) h
    corridors_disjoint := fun d e h => hdis (.inr d) (.inr e) h
    nonincident_disjoint := fun v d h₁ h₂ => hdis (.inl v) (.inr d) ⟨h₁, h₂⟩
    incident_meets := ?_
  }⟩
  intro d
  have meets {K L : Set (ℝ × ℝ)} (h : (K ∩ L).Nonempty) :
      (SquareGrid.cells δ K ∩ SquareGrid.cells δ L).Nonempty := by
    obtain ⟨p, hpK, hpL⟩ := h
    obtain ⟨z, hz⟩ := SquareGrid.cell_cover hδ p
    exact ⟨z, ⟨p, hz, hpK⟩, ⟨p, hz, hpL⟩⟩
  exact ⟨meets (E.branch_core_meets d).1, meets (E.branch_core_meets d).2⟩

end
end PlaneEmbedding

structure MinorModel {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) where
  branch : V → Set W
  branch_finite : ∀ v, (branch v).Finite
  branch_connected : ∀ v, (H.induce (branch v)).Connected
  branches_disjoint : ∀ v w, v ≠ w → Disjoint (branch v) (branch w)
  adjacency : ∀ v w, G.Adj v w → ∃ a ∈ branch v, ∃ b ∈ branch w, H.Adj a b

namespace WalkSelection
noncomputable section

variable {W : Type*} {H : SimpleGraph W}

theorem shortest_join {A B : Set W}
    (hex : ∃ a ∈ A, ∃ b ∈ B, H.Reachable a b) :
    ∃ (a : W) (_ : a ∈ A) (b : W) (_ : b ∈ B) (p : H.Walk a b),
      p.IsPath ∧ (∀ x ∈ p.support, x ∈ A → x = a) ∧ (∀ x ∈ p.support, x ∈ B → x = b) := by
  classical
  let P : ℕ → Prop := fun n => ∃ a ∈ A, ∃ b ∈ B, ∃ p : H.Walk a b, p.length = n
  have hp : ∃ n, P n := by
    obtain ⟨a, ha, b, hb, ⟨p⟩⟩ := hex; exact ⟨p.length, a, ha, b, hb, p, rfl⟩
  obtain ⟨a, ha, b, hb, p, hlen⟩ := Nat.find_spec hp
  have minimal {x y : W} (hx : x ∈ A) (hy : y ∈ B) (q : H.Walk x y) : p.length ≤ q.length := by
    rw [hlen]; exact Nat.find_min' hp ⟨x, hx, y, hy, q, rfl⟩
  have hpath : p.IsPath := by
    obtain ⟨q, hq⟩ := p.reachable.exists_walk_length_eq_dist
    exact p.isPath_of_length_eq_dist (le_antisymm (hq ▸ minimal ha hb q) (SimpleGraph.dist_le p))
  refine ⟨a, ha, b, hb, p, hpath, ?_, ?_⟩
  · intro x hx hxA; by_contra hxa
    exact (not_lt_of_ge (minimal hxA hb (p.dropUntil x hx))) (p.length_dropUntil_lt_length hx hxa)
  · intro x hx hxB; by_contra hxb
    exact (not_lt_of_ge (minimal ha hxB (p.takeUntil x hx))) (p.length_takeUntil_lt_length hx hxb)

structure CleanConnection (A B C : Set W) where
  start : W
  finish : W
  start_mem : start ∈ A
  finish_mem : finish ∈ B
  walk : H.Walk start finish
  isPath : walk.IsPath
  support_subset : ∀ x ∈ walk.support, x ∈ C
  clean_start : ∀ x ∈ walk.support, x ∈ A → x = start
  clean_finish : ∀ x ∈ walk.support, x ∈ B → x = finish

theorem exists_clean_connection {A B C : Set W}
    (hC : (H.induce C).Connected) (hA : (A ∩ C).Nonempty) (hB : (B ∩ C).Nonempty) :
    Nonempty (CleanConnection (H := H) A B C) := by
  classical
  obtain ⟨a, ha, haC⟩ := hA
  obtain ⟨b, hb, hbC⟩ := hB
  obtain ⟨u, hu, v, hv, p, hpath, hcleanA, hcleanB⟩ :=
    shortest_join (H := H.induce C) (A := {x | x.val ∈ A}) (B := {x | x.val ∈ B})
      ⟨⟨a, haC⟩, ha, ⟨b, hbC⟩, hb, hC _ _⟩
  let f : H.induce C →g H := ⟨Subtype.val, fun h => h⟩
  let q : H.Walk u.val v.val := p.map f
  have hs : q.support = p.support.map Subtype.val := p.support_map _
  refine ⟨{
    start := u.val
    finish := v.val
    start_mem := hu
    finish_mem := hv
    walk := q
    isPath := hpath.map Subtype.val_injective
    support_subset := ?_
    clean_start := ?_
    clean_finish := ?_
  }⟩
  · intro x hx; rw [hs] at hx; obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx; exact z.property
  · intro x hx hxA; rw [hs] at hx; obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    exact congrArg Subtype.val (hcleanA z hz hxA)
  · intro x hx hxB; rw [hs] at hx; obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    exact congrArg Subtype.val (hcleanB z hz hxB)

namespace CleanConnection
variable {A B C : Set W} (p : CleanConnection (H := H) A B C)

def leftSet : Set W := {x | x ∈ p.walk.dropLast.support}

theorem leftSet_finite : p.leftSet.Finite := p.walk.dropLast.support.finite_toSet

theorem leftSet_connected : (H.induce p.leftSet).Connected :=
  p.walk.dropLast.connected_induce_support

theorem start_mem_leftSet : p.start ∈ p.leftSet := p.walk.dropLast.start_mem_support

theorem leftSet_subset : p.leftSet ⊆ C := fun x hx =>
  p.support_subset x ((p.walk.isSubwalk_take _).support_subset hx)

theorem leftSet_disjoint_finish (hAB : Disjoint A B) : Disjoint p.leftSet B := by
  have hne : p.start ≠ p.finish := fun heq =>
    Set.disjoint_left.mp hAB p.start_mem (heq ▸ p.finish_mem)
  have hn : ¬p.walk.Nil := SimpleGraph.Walk.not_nil_of_ne hne
  have hd := p.isPath.support_nodup
  rw [← p.walk.support_dropLast_concat hn] at hd
  have hfinish : p.finish ∉ p.leftSet := fun h => hd.disjoint h (by simp)
  rw [Set.disjoint_left]
  intro x hx hxB
  have hs : x ∈ p.walk.support := (p.walk.isSubwalk_take _).support_subset hx
  exact hfinish (p.clean_finish x hs hxB ▸ hx)

theorem leftSet_adj_finish (hAB : Disjoint A B) : ∃ a ∈ p.leftSet, H.Adj a p.finish := by
  have hne : p.start ≠ p.finish := fun heq =>
    Set.disjoint_left.mp hAB p.start_mem (heq ▸ p.finish_mem)
  exact ⟨p.walk.penultimate, p.walk.dropLast.end_mem_support,
    p.walk.adj_penultimate (SimpleGraph.Walk.not_nil_of_ne hne)⟩

end CleanConnection
end
end WalkSelection

namespace CorridorModel
noncomputable section

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private theorem exists_edgeDart (e : G.edgeSet) : ∃ d : G.Dart, d.edge = e.val := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ a b => exact ⟨⟨(a, b), he⟩, rfl⟩

def edgeDart (e : G.edgeSet) : G.Dart := Classical.choose (exists_edgeDart e)

@[local simp] theorem edgeDart_edge (e : G.edgeSet) : (edgeDart e).edge = e.val :=
  Classical.choose_spec (exists_edgeDart e)

variable (M : CorridorModel G H)

def connection (e : G.edgeSet) : WalkSelection.CleanConnection (H := H)
    (M.branch (edgeDart e).fst) (M.branch (edgeDart e).snd) (M.corridor (edgeDart e)) :=
  Classical.choice (WalkSelection.exists_clean_connection
    (M.corridor_connected _) (M.incident_meets _).1 (M.incident_meets _).2)

def extension (e : G.edgeSet) : Set W := (M.connection e).leftSet

theorem extension_finite (e : G.edgeSet) : (M.extension e).Finite :=
  (M.connection e).leftSet_finite

theorem extension_connected (e : G.edgeSet) : (H.induce (M.extension e)).Connected :=
  (M.connection e).leftSet_connected

theorem extension_subset (e : G.edgeSet) : M.extension e ⊆ M.corridor (edgeDart e) :=
  (M.connection e).leftSet_subset

theorem extension_disjoint_branch (e : G.edgeSet) (v : V) (hv : v ≠ (edgeDart e).fst) :
    Disjoint (M.extension e) (M.branch v) := by
  by_cases hs : v = (edgeDart e).snd
  · subst v
    exact (M.connection e).leftSet_disjoint_finish (M.branches_disjoint _ _ (edgeDart e).fst_ne_snd)
  · exact ((M.nonincident_disjoint _ _ hv hs).mono_right (M.extension_subset e)).symm

theorem extensions_disjoint (e f : G.edgeSet) (hef : e ≠ f) :
    Disjoint (M.extension e) (M.extension f) := by
  have hne : (edgeDart e).edge ≠ (edgeDart f).edge := by
    simpa only [edgeDart_edge] using (fun h => hef (Subtype.ext h) : e.val ≠ f.val)
  exact (M.corridors_disjoint _ _ hne).mono (M.extension_subset e) (M.extension_subset f)

def grownBranch (v : V) : Set W := M.branch v ∪
  ⋃ e : {e : G.edgeSet // (edgeDart e).fst = v}, M.extension e.val

theorem branch_subset_grown (v : V) : M.branch v ⊆ M.grownBranch v := Set.subset_union_left

theorem extension_subset_grown (e : G.edgeSet) :
    M.extension e ⊆ M.grownBranch (edgeDart e).fst :=
  fun _ hx => Or.inr (Set.mem_iUnion.mpr ⟨⟨e, rfl⟩, hx⟩)

theorem grownBranch_connected (v : V) : (H.induce (M.grownBranch v)).Connected := by
  obtain ⟨⟨a, ha⟩⟩ := (M.branch_connected v).nonempty
  apply H.induce_connected_of_patches a (M.branch_subset_grown v ha)
  intro x hx
  rcases hx with hx | hx
  · exact ⟨M.branch v, M.branch_subset_grown v, ha, hx, M.branch_connected v _ _⟩
  · obtain ⟨⟨e, he⟩, hx⟩ := Set.mem_iUnion.mp hx
    have hext : M.extension e ⊆ M.grownBranch v := by
      simpa only [he] using M.extension_subset_grown e
    have hi : (M.branch v ∩ M.extension e).Nonempty := by
      refine ⟨(M.connection e).start, ?_, (M.connection e).start_mem_leftSet⟩
      simpa only [he] using (M.connection e).start_mem
    exact ⟨M.branch v ∪ M.extension e,
      Set.union_subset (M.branch_subset_grown v) hext, Or.inl ha, Or.inr hx,
      SimpleGraph.induce_union_connected (M.branch_connected v).preconnected
        (M.extension_connected e).preconnected hi _ _⟩

theorem grownBranches_disjoint (v w : V) (hvw : v ≠ w) :
    Disjoint (M.grownBranch v) (M.grownBranch w) := by
  rw [Set.disjoint_left]
  intro x hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact Set.disjoint_left.mp (M.branches_disjoint v w hvw) hx hy
  · obtain ⟨⟨e, he⟩, hy⟩ := Set.mem_iUnion.mp hy
    exact Set.disjoint_left.mp (M.extension_disjoint_branch e v (he ▸ hvw)) hy hx
  · obtain ⟨⟨e, he⟩, hx⟩ := Set.mem_iUnion.mp hx
    exact Set.disjoint_left.mp (M.extension_disjoint_branch e w (he ▸ hvw.symm)) hx hy
  · obtain ⟨⟨e, he⟩, hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨⟨f, hf⟩, hy⟩ := Set.mem_iUnion.mp hy
    have hef : e ≠ f := fun h => by subst f; exact hvw (he.symm.trans hf)
    exact Set.disjoint_left.mp (M.extensions_disjoint e f hef) hx hy

theorem grownBranch_adjacency (v w : V) (hvw : G.Adj v w) :
    ∃ a ∈ M.grownBranch v, ∃ b ∈ M.grownBranch w, H.Adj a b := by
  let e : G.edgeSet := ⟨s(v, w), hvw⟩
  have hAB := M.branches_disjoint _ _ (edgeDart e).fst_ne_snd
  obtain ⟨a, ha, hadj⟩ := (M.connection e).leftSet_adj_finish hAB
  have ha' : a ∈ M.grownBranch (edgeDart e).fst := M.extension_subset_grown e ha
  have hb' : (M.connection e).finish ∈ M.grownBranch (edgeDart e).snd :=
    M.branch_subset_grown _ (M.connection e).finish_mem
  have hd : (edgeDart e).edge = s(v, w) := edgeDart_edge e
  rcases SimpleGraph.dart_edge_eq_mk'_iff'.mp hd with ⟨h₁, h₂⟩ | ⟨h₂, h₁⟩
  · exact ⟨a, h₁ ▸ ha', (M.connection e).finish, h₂ ▸ hb', hadj⟩
  · exact ⟨(M.connection e).finish, h₁ ▸ hb', a, h₂ ▸ ha', hadj.symm⟩

theorem grownBranch_finite [Fintype V] (v : V) : (M.grownBranch v).Finite := by
  classical
  exact (M.branch_finite v).union (Set.finite_iUnion (fun e => M.extension_finite e.val))

def toMinorModel [Fintype V] : MinorModel G H where
  branch := M.grownBranch
  branch_finite := M.grownBranch_finite
  branch_connected := M.grownBranch_connected
  branches_disjoint := M.grownBranches_disjoint
  adjacency := M.grownBranch_adjacency

end
end CorridorModel

def GridGraph (n m : ℕ) : SimpleGraph (Fin (n + 1) × Fin (m + 1)) where
  Adj p q :=
    ((p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val) ∧ p.2 = q.2) ∨
    ((p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val) ∧ p.1 = q.1)
  symm := ⟨by
    intro p q h
    rcases h with ⟨h, h2⟩ | ⟨h, h1⟩
    · exact Or.inl ⟨h.symm, h2.symm⟩
    · exact Or.inr ⟨h.symm, h1.symm⟩⟩
  loopless := ⟨by intro p h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> omega⟩

lemma gridGraph_connected (n m : ℕ) : (GridGraph n m).Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨(0, 0), ?_⟩
  rintro ⟨i, j⟩
  have hv : (GridGraph n m).Reachable (0, 0) (0, j) := by
    induction j using Fin.induction with
    | zero => exact .rfl
    | succ j ih =>
      exact ih.trans (SimpleGraph.Adj.reachable (Or.inr ⟨Or.inl rfl, rfl⟩))
  have hh : (GridGraph n m).Reachable (0, j) (i, j) := by
    induction i using Fin.induction with
    | zero => exact .rfl
    | succ i ih =>
      exact ih.trans (SimpleGraph.Adj.reachable (Or.inl ⟨Or.inl rfl, rfl⟩))
  exact hv.trans hh

namespace MinorModel
noncomputable section
open scoped Classical

def pullHost {V W U : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {J : SimpleGraph U} [Fintype U] (M : MinorModel G H) (f : J ↪g H)
    (hf : ∀ v, M.branch v ⊆ Set.range f) : MinorModel G J where
  branch v := f ⁻¹' M.branch v
  branch_finite _ := Set.toFinite _
  branch_connected v := by
    let g : {x // f x ∈ M.branch v} → M.branch v := fun x => ⟨f x.val, x.property⟩
    have hg : Function.Bijective g := by
      refine ⟨fun x y hxy => Subtype.ext (f.injective (congrArg Subtype.val hxy)), ?_⟩
      intro y
      obtain ⟨x, hx⟩ := hf v y.property
      exact ⟨⟨x, hx ▸ y.property⟩, Subtype.ext hx⟩
    let e : J.induce (f ⁻¹' M.branch v) ≃g H.induce (M.branch v) :=
      { toEquiv := Equiv.ofBijective g hg
        map_rel_iff' := by intro x y; exact f.map_rel_iff }
    exact e.connected_iff.mpr (M.branch_connected v)
  branches_disjoint v w hvw := (M.branches_disjoint v w hvw).preimage f
  adjacency v w h := by
    obtain ⟨a, ha, b, hb, hab⟩ := M.adjacency v w h
    obtain ⟨a', rfl⟩ := hf v ha
    obtain ⟨b', rfl⟩ := hf w hb
    exact ⟨a', ha, b', hb, f.map_rel_iff.mp hab⟩

end
end MinorModel

private def latticePoint (r : ℕ) (p : Fin (2 * r + 2) × Fin (2 * r + 2)) : ℤ × ℤ :=
  ((p.1.val : ℤ) - r, (p.2.val : ℤ) - r)

private lemma latticePoint_injective (r : ℕ) : Function.Injective (latticePoint r) := by
  intro p q h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  dsimp [latticePoint] at h₁ h₂
  apply Prod.ext <;> apply Fin.ext <;> omega

private def latticeEmbedding (r : ℕ) :
    GridGraph (2 * r + 1) (2 * r + 1) ↪g SquareGrid.graph where
  toFun := latticePoint r
  inj' := latticePoint_injective r
  map_rel_iff' := by
    intro p q
    change SquareGrid.graph.Adj (latticePoint r p) (latticePoint r q) ↔
      (GridGraph (2 * r + 1) (2 * r + 1)).Adj p q
    simp only [SquareGrid.graph, GridGraph, latticePoint, Fin.ext_iff]
    omega

private lemma bounded_mem_range (r : ℕ) (z : ℤ × ℤ)
    (h₁ : z.1.natAbs ≤ r) (h₂ : z.2.natAbs ≤ r) :
    z ∈ Set.range (latticeEmbedding r) := by
  have ha : z.1 ≤ (z.1.natAbs : ℤ) := Int.le_natAbs
  have hb : -z.1 ≤ (z.1.natAbs : ℤ) := by simpa using (Int.le_natAbs (a := -z.1))
  have hc : z.2 ≤ (z.2.natAbs : ℤ) := Int.le_natAbs
  have hd : -z.2 ≤ (z.2.natAbs : ℤ) := by simpa using (Int.le_natAbs (a := -z.2))
  refine ⟨(⟨(z.1 + r).toNat, by omega⟩, ⟨(z.2 + r).toNat, by omega⟩), ?_⟩
  apply Prod.ext <;> dsimp [latticeEmbedding, latticePoint] <;> omega

private lemma finite_subset_box (s : Set (ℤ × ℤ)) (hs : s.Finite) :
    ∃ r : ℕ, s ⊆ Set.range (latticeEmbedding r) := by
  let r := ∑ z ∈ hs.toFinset, (z.1.natAbs + z.2.natAbs)
  refine ⟨r, ?_⟩
  intro z hz
  have hle : z.1.natAbs + z.2.natAbs ≤ r :=
    Finset.single_le_sum (f := fun z : ℤ × ℤ => z.1.natAbs + z.2.natAbs)
      (fun _ _ => Nat.zero_le _) (hs.mem_toFinset.mpr hz)
  exact bounded_mem_range r z (by omega) (by omega)

theorem exists_grid_minor {V : Type} [Fintype V] {G : SimpleGraph V}
    (hp : IsPlanar G) :
    ∃ r : ℕ, Nonempty (MinorModel G (GridGraph (2 * r + 1) (2 * r + 1))) := by
  obtain ⟨E⟩ := planeEmbeddingOfIsPlanar hp
  obtain ⟨CM⟩ := E.exists_lattice_corridor_model
  let M := CM.toMinorModel
  let s := ⋃ v, M.branch v
  have hs : s.Finite := Set.finite_iUnion M.branch_finite
  obtain ⟨r, hr⟩ := finite_subset_box s hs
  exact ⟨r, ⟨M.pullHost (latticeEmbedding r) (fun v _ hz => hr (Set.mem_iUnion.mpr ⟨v, hz⟩))⟩⟩

namespace BranchPartition
noncomputable section
open scoped Classical

variable {V W : Type*} [Fintype V] [Fintype W] [Nonempty V] (H : SimpleGraph W)

omit [Fintype V] [Fintype W] [Nonempty V] in
lemma walk_crosses_boundary {S : Set W} {v w : W} (p : H.Walk v w)
    (hv : v ∈ S) (hw : w ∉ S) : ∃ a ∈ S, ∃ b ∉ S, H.Adj a b := by
  induction p with
  | nil => exact (hw hv).elim
  | @cons u z _ h _ ih =>
    by_cases hz : z ∈ S
    · exact ih hz hw
    · exact ⟨u, hv, z, hz, h⟩

theorem extend (hH : H.Connected) (B₀ : V → Set W)
    (hB₀ : ∀ v, (H.induce (B₀ v)).Connected)
    (hd₀ : ∀ v w, v ≠ w → Disjoint (B₀ v) (B₀ w)) :
    ∃ B : V → Set W,
      (∀ v, B₀ v ⊆ B v) ∧
      (∀ v, (H.induce (B v)).Connected) ∧
      (∀ v w, v ≠ w → Disjoint (B v) (B w)) ∧
      (∀ w, ∃ v, w ∈ B v) := by
  let S : Set (V → Set W) := {B | (∀ v, B₀ v ⊆ B v) ∧
    (∀ v, (H.induce (B v)).Connected) ∧
    (∀ v w, v ≠ w → Disjoint (B v) (B w))}
  let size (B : V → Set W) := (⋃ v, B v).ncard
  have hS : S.Nonempty := ⟨B₀, fun _ => Set.Subset.rfl, hB₀, hd₀⟩
  obtain ⟨B, hB, hmax⟩ := S.exists_max_image size (Set.toFinite _) hS
  refine ⟨B, hB.1, hB.2.1, hB.2.2, ?_⟩
  intro w
  by_contra hw
  have hwU : w ∉ ⋃ v, B v := by simpa only [Set.mem_iUnion] using hw
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨a₀⟩ := (hB.2.1 v₀).nonempty
  obtain ⟨p⟩ := hH a₀.val w
  obtain ⟨a, ha, b, hb, hab⟩ := walk_crosses_boundary H p
    (Set.mem_iUnion.mpr ⟨v₀, a₀.property⟩) hwU
  obtain ⟨v, hv⟩ := Set.mem_iUnion.mp ha
  let B' : V → Set W := fun z => if z = v then insert b (B v) else B z
  have hle : ∀ z, B z ⊆ B' z := by
    intro z x hx
    by_cases hz : z = v
    · subst z; simp only [B', ite_true]; exact Set.mem_insert_of_mem _ hx
    · simpa only [B', hz, ite_false] using hx
  have hB' : B' ∈ S := by
    refine ⟨fun z => (hB.1 z).trans (hle z), ?_, ?_⟩
    · intro z
      by_cases hz : z = v
      · subst z
        have hsingle : (H.induce ({b} : Set W)).Preconnected := fun x y => by
          rw [Subsingleton.elim x y]
        have hh := SimpleGraph.connected_induce_union (hB.2.1 v).preconnected hsingle
          hv (show b ∈ ({b} : Set W) by simp) hab
        rw [show B' v = insert b (B v) by simp [B']]
        rw [Set.union_singleton] at hh
        exact hh
      · rw [show B' z = B z by simp [B', hz]]; exact hB.2.1 z
    · intro z t hzt
      rw [Set.disjoint_left]
      intro x hxz hxt
      by_cases hz : z = v
      · subst z
        have ht : t ≠ v := Ne.symm hzt
        simp only [B', ite_true, Set.mem_insert_iff] at hxz
        rw [show B' t = B t by simp only [B', ht, ite_false]] at hxt
        rcases hxz with rfl | hxz
        · exact hb (Set.mem_iUnion.mpr ⟨t, hxt⟩)
        · exact Set.disjoint_left.mp (hB.2.2 v t hzt) hxz hxt
      · rw [show B' z = B z by simp only [B', hz, ite_false]] at hxz
        by_cases ht : t = v
        · subst t
          simp only [B', ite_true, Set.mem_insert_iff] at hxt
          rcases hxt with rfl | hxt
          · exact hb (Set.mem_iUnion.mpr ⟨z, hxz⟩)
          · exact Set.disjoint_left.mp (hB.2.2 z v hzt) hxz hxt
        · rw [show B' t = B t by simp only [B', ht, ite_false]] at hxt
          exact Set.disjoint_left.mp (hB.2.2 z t hzt) hxz hxt
  have hstrict : (⋃ z, B z) ⊂ ⋃ z, B' z := by
    refine ⟨Set.iUnion_mono hle, fun hh => hb (hh (Set.mem_iUnion.mpr ⟨v, by simp [B']⟩))⟩
  exact (not_lt_of_ge (hmax B' hB')) (Set.ncard_lt_ncard hstrict)

omit [Fintype V] [Fintype W] [Nonempty V] in
theorem quotient (B : V → Set W)
    (hB : ∀ v, (H.induce (B v)).Connected)
    (hd : ∀ v w, v ≠ w → Disjoint (B v) (B w))
    (hcover : ∀ w, ∃ v, w ∈ B v) :
    ∃ q : W → V, Function.Surjective q ∧ (∀ w v, q w = v ↔ w ∈ B v) := by
  choose q hq using hcover
  have he (w : W) (v : V) : q w = v ↔ w ∈ B v := by
    constructor
    · intro hv; exact hv ▸ hq w
    · intro hw; by_contra hne
      exact Set.disjoint_left.mp (hd (q w) v hne) (hq w) hw
  refine ⟨q, ?_, he⟩
  intro v
  obtain ⟨w⟩ := (hB v).nonempty
  exact ⟨w.val, (he w.val v).mpr w.property⟩

end
end BranchPartition

end TopoBridge

-- ============================================================================
-- Section 2: Trivial Small Cases (|V| <= 2) and Drawing Transfer Helpers
-- ============================================================================

lemma drawing_of_le_two {V : Type} [Fintype V] (G : SimpleGraph V)
    (hcard : Fintype.card V ≤ 2) :
    ∃ pos : V → Plane, IsPlaneStraightLineDrawing G pos := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let pos : V → Plane := fun v => WithLp.toLp 2 ![((e v).val : ℝ), 0]
  have hinj : Function.Injective pos := by
    intro u v h
    have h0 : ((e u).val : ℝ) = ((e v).val : ℝ) := congrArg (fun p : Plane => p 0) h
    exact e.injective (Fin.ext (by exact_mod_cast h0))
  refine ⟨pos, hinj, ?_, ?_⟩
  · intro u v huv w hw
    have hwu : w ≠ u := by
      rintro rfl
      rcases hw with ⟨a, b, _, hb, hab, h⟩
      have h0 : a * ((e w).val : ℝ) + b * ((e v).val : ℝ) = ((e w).val : ℝ) := by
        simpa [pos] using congrArg (fun p : Plane => p 0) h
      have hne : ((e w).val : ℝ) ≠ ((e v).val : ℝ) := by
        intro heq; exact huv.ne (e.injective (Fin.ext (by exact_mod_cast heq)))
      rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
    have hwv : w ≠ v := by
      rintro rfl
      rcases hw with ⟨a, b, ha, _, hab, h⟩
      have h0 : a * ((e u).val : ℝ) + b * ((e w).val : ℝ) = ((e w).val : ℝ) := by
        simpa [pos] using congrArg (fun p : Plane => p 0) h
      have hne : ((e u).val : ℝ) ≠ ((e w).val : ℝ) := by
        intro heq; exact huv.ne (e.injective (Fin.ext (by exact_mod_cast heq)))
      rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
    have h3 : 3 ≤ Fintype.card V := by
      have hsub : ({u, v, w} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
      have hc : ({u, v, w} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hwv.symm]
        · simp [huv.ne, hwu.symm]
      omega
    omega
  · intro u v x y huv hxy hne
    exfalso
    have heq : s(u, v) = s(x, y) := by
      have h2 : ∀ z : V, z = u ∨ z = v := by
        intro z
        by_contra hz
        push Not at hz
        have hsub : ({u, v, z} : Finset V).card ≤ Fintype.card V := Finset.card_le_univ _
        have hc : ({u, v, z} : Finset V).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hz.2.symm]
          · simp [huv.ne, hz.1.symm]
        omega
      rcases h2 x with rfl | rfl <;> rcases h2 y with rfl | rfl
      · exact (hxy.ne rfl).elim
      · rfl
      · exact Sym2.eq_swap
      · exact (hxy.ne rfl).elim
    exact hne heq

lemma drawing_of_hom_inj {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (ι : V → W) (hι : Function.Injective ι) (hmap : ∀ u v, G.Adj u v → H.Adj (ι u) (ι v))
    {pos : W → Plane} (hpos : IsPlaneStraightLineDrawing H pos) :
    IsPlaneStraightLineDrawing G (pos ∘ ι) := by
  obtain ⟨hinj, hv, he⟩ := hpos
  refine ⟨hinj.comp hι, ?_, ?_⟩
  · intro u v huv w
    exact hv (ι u) (ι v) (hmap u v huv) (ι w)
  · intro u v x y huv hxy hne
    refine he (ι u) (ι v) (ι x) (ι y) (hmap u v huv) (hmap x y hxy) ?_
    intro hs
    rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hne (by rw [hι h1, hι h2])
    · exact hne (by rw [hι h1, hι h2, Sym2.eq_swap])

-- ============================================================================
-- Section 3: Permutation Orbits, Combinatorial Genus-0 Dart Maps, and Grid Map
-- ============================================================================

namespace PermCycles
noncomputable section
open scoped Classical

def cycleSetoid {D : Type} (π : Equiv.Perm D) : Setoid D where
  r := π.SameCycle
  iseqv := ⟨Equiv.Perm.SameCycle.refl π, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

abbrev CycleOrbit {D : Type} (π : Equiv.Perm D) : Type := Quotient (cycleSetoid π)

def toOrbit {D : Type} (π : Equiv.Perm D) (d : D) : CycleOrbit π :=
  Quotient.mk (cycleSetoid π) d

lemma toOrbit_eq_iff {D : Type} (π : Equiv.Perm D) (a b : D) :
    toOrbit π a = toOrbit π b ↔ π.SameCycle a b :=
  Quotient.eq

lemma toOrbit_apply {D : Type} (π : Equiv.Perm D) (d : D) :
    toOrbit π (π d) = toOrbit π d :=
  (toOrbit_eq_iff π (π d) d).mpr ⟨-1, by simp⟩

lemma toOrbit_zpow {D : Type} (π : Equiv.Perm D) (k : ℤ) (d : D) :
    toOrbit π ((π ^ k) d) = toOrbit π d :=
  (toOrbit_eq_iff π _ d).mpr ⟨-k, by rw [← Equiv.Perm.mul_apply, ← zpow_add]; simp⟩

lemma toOrbit_pow {D : Type} (π : Equiv.Perm D) (k : ℕ) (d : D) :
    toOrbit π ((π ^ k) d) = toOrbit π d := by
  simpa using toOrbit_zpow π (k : ℤ) d

def numCycles {D : Type} (π : Equiv.Perm D) : ℕ :=
  Nat.card (CycleOrbit π)

lemma numCycles_eq_card {D : Type} [Fintype D] (π : Equiv.Perm D) :
    numCycles π = Fintype.card (CycleOrbit π) :=
  Nat.card_eq_fintype_card

lemma exists_pos_pow_eq {D : Type} [Fintype D] (π : Equiv.Perm D) {a b : D}
    (h : π.SameCycle a b) : ∃ k : ℕ, 0 < k ∧ (π ^ k) a = b := by
  obtain ⟨m, hm⟩ := h
  have hord : 0 < orderOf π := orderOf_pos π
  let r : ℕ := Int.natMod m (orderOf π)
  have hrm : (π ^ r) a = b := by
    have h1 : (π ^ (r : ℤ)) = π ^ m := by
      have hmod : (r : ℤ) ≡ m [ZMOD (orderOf π : ℤ)] := by
        dsimp [r]; rw [Int.natMod, Int.toNat_of_nonneg (Int.emod_nonneg m (by omega))]
        exact Int.mod_modEq m _
      obtain ⟨q, hq⟩ := hmod.dvd
      have hmq : m = (r : ℤ) + (orderOf π : ℤ) * q := by linarith
      rw [hmq, zpow_add, zpow_mul, zpow_natCast, zpow_natCast, pow_orderOf_eq_one, one_zpow, mul_one]
    simpa [zpow_natCast] using congrArg (fun f : Equiv.Perm D => f a) h1 |>.trans hm
  by_cases hr : 0 < r
  · exact ⟨r, hr, hrm⟩
  · have hr0 : r = 0 := by omega
    refine ⟨orderOf π, hord, ?_⟩
    rw [pow_orderOf_eq_one]; simpa [hr0] using hrm

lemma sameCycle_iff_exists_pow {D : Type} [Fintype D] (π : Equiv.Perm D) (a b : D) :
    π.SameCycle a b ↔ ∃ k : ℕ, (π ^ k) a = b := by
  constructor
  · intro h; obtain ⟨k, _, hk⟩ := exists_pos_pow_eq π h; exact ⟨k, hk⟩
  · rintro ⟨k, rfl⟩; exact ⟨k, by simp⟩

lemma exists_minimal_pos_pow {D : Type} [Fintype D] (π : Equiv.Perm D) {a b : D}
    (h : π.SameCycle a b) :
    ∃ k : ℕ, 0 < k ∧ (π ^ k) a = b ∧
      ∀ j, 0 < j → j < k → (π ^ j) a ≠ a ∧ (π ^ j) a ≠ b := by
  have hex : ∃ k : ℕ, 0 < k ∧ (π ^ k) a = b := exists_pos_pow_eq π h
  let k := Nat.find hex
  have hk : 0 < k ∧ (π ^ k) a = b := Nat.find_spec hex
  refine ⟨k, hk.1, hk.2, ?_⟩
  intro j hj0 hjk
  constructor
  · intro hja
    have hlt : k - j < k := by omega
    have hpos : 0 < k - j := by omega
    have hkj : (π ^ (k - j)) a = b := by
      have := hk.2
      rw [show k = (k - j) + j by omega, pow_add, Equiv.Perm.mul_apply, hja] at this
      exact this
    exact Nat.find_min hex hlt ⟨hpos, hkj⟩
  · intro hjb
    exact Nat.find_min hex hjk ⟨hj0, hjb⟩

private lemma mul_swap_pow_avoid {D : Type} (π : Equiv.Perm D) (a b x : D) (k : ℕ)
    (havoid : ∀ j, j < k → (π ^ j) x ≠ a ∧ (π ^ j) x ≠ b) :
    ((π * Equiv.swap a b) ^ k) x = (π ^ k) x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : ((π * Equiv.swap a b) ^ k) x = (π ^ k) x :=
      ih (fun j hj => havoid j (Nat.lt_succ_of_lt hj))
    rw [pow_succ', Equiv.Perm.mul_apply, hk, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (havoid k (Nat.lt_succ_self k)).1
        (havoid k (Nat.lt_succ_self k)).2,
      ← Equiv.Perm.mul_apply, ← pow_succ']

lemma numCycles_mul_swap_of_not_sameCycle {D : Type} [Fintype D] (π : Equiv.Perm D)
    {a b : D} (hnot : ¬ π.SameCycle a b) :
    numCycles (π * Equiv.swap a b) + 1 = numCycles π := by
  let π' := π * Equiv.swap a b
  have hab : a ≠ b := fun h => hnot (h ▸ Equiv.Perm.SameCycle.refl π a)
  -- Step 1: every element in the π-orbit of a or b is in the π'-orbit of a.
  have hpow_b : ∀ k : ℕ, (π ^ k) b ≠ a := fun k hk => hnot ⟨-(k : ℤ), by
    rw [← hk, ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add]; simp⟩
  have hpow_a : ∀ k : ℕ, (π ^ k) a ≠ b := fun k hk => hnot ⟨k, by simpa using hk⟩
  obtain ⟨kb, hkb0, hkb, hkb_min⟩ := exists_minimal_pos_pow π (Equiv.Perm.SameCycle.refl π b)
  obtain ⟨ka, hka0, hka, hka_min⟩ := exists_minimal_pos_pow π (Equiv.Perm.SameCycle.refl π a)
  have h_a_to_b_step : ∀ j, j < kb → (π' ^ (j + 1)) a = (π ^ (j + 1)) b := by
    intro j hj
    rw [pow_succ, Equiv.Perm.mul_apply]
    have h1 : π' a = π b := by simp [π']
    rw [h1, pow_succ, Equiv.Perm.mul_apply]
    apply mul_swap_pow_avoid
    intro r hr
    refine ⟨?_, ?_⟩
    · rw [← Equiv.Perm.mul_apply, ← pow_succ]; exact hpow_b (r + 1)
    · rw [← Equiv.Perm.mul_apply, ← pow_succ]; exact (hkb_min (r + 1) (by omega) (by omega)).1
  have h_a_to_b : (π' ^ kb) a = b := by
    have := h_a_to_b_step (kb - 1) (by omega)
    rw [show kb - 1 + 1 = kb by omega] at this
    exact this.trans hkb
  have h_b_to_a_step : ∀ j, j < ka → (π' ^ (j + 1)) b = (π ^ (j + 1)) a := by
    intro j hj
    rw [pow_succ, Equiv.Perm.mul_apply]
    have h1 : π' b = π a := by simp [π']
    rw [h1, pow_succ, Equiv.Perm.mul_apply]
    apply mul_swap_pow_avoid
    intro r hr
    refine ⟨?_, ?_⟩
    · rw [← Equiv.Perm.mul_apply, ← pow_succ]; exact (hka_min (r + 1) (by omega) (by omega)).1
    · rw [← Equiv.Perm.mul_apply, ← pow_succ]; exact hpow_a (r + 1)
  have h_same_ab : π'.SameCycle a b := (sameCycle_iff_exists_pow π' a b).mpr ⟨kb, h_a_to_b⟩
  have h_orb_a : ∀ x, π.SameCycle a x → π'.SameCycle a x := by
    intro x hx
    obtain ⟨k, _, hk⟩ := exists_pos_pow_eq π hx
    have hmod : (π ^ (k % ka)) a = x := by
      rw [← hk]
      have hmul : ∀ q : ℕ, (π ^ (ka * q)) a = a := by
        intro q; induction q with
        | zero => simp
        | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hka, ih]
      conv_rhs => rw [← Nat.div_add_mod k ka, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
    by_cases hm : k % ka = 0
    · have hx_eq : x = a := by simpa [hm] using hmod.symm
      rw [hx_eq]
    · have hlt : k % ka < ka := Nat.mod_lt k hka0
      have hstep := h_b_to_a_step (k % ka - 1) (by omega)
      rw [show k % ka - 1 + 1 = k % ka by omega, hmod] at hstep
      exact h_same_ab.trans ((sameCycle_iff_exists_pow π' b x).mpr ⟨k % ka, hstep⟩)
  have h_orb_b : ∀ x, π.SameCycle b x → π'.SameCycle a x := by
    intro x hx
    obtain ⟨k, _, hk⟩ := exists_pos_pow_eq π hx
    have hmod : (π ^ (k % kb)) b = x := by
      rw [← hk]
      have hmul : ∀ q : ℕ, (π ^ (kb * q)) b = b := by
        intro q; induction q with
        | zero => simp
        | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hkb, ih]
      conv_rhs => rw [← Nat.div_add_mod k kb, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
    by_cases hm : k % kb = 0
    · have : x = b := by simpa [hm] using hmod.symm
      subst this; exact h_same_ab
    · have hlt : k % kb < kb := Nat.mod_lt k hkb0
      have hstep := h_a_to_b_step (k % kb - 1) (by omega)
      rw [show k % kb - 1 + 1 = k % kb by omega, hmod] at hstep
      exact (sameCycle_iff_exists_pow π' a x).mpr ⟨k % kb, hstep⟩
  -- Step 2: outside S_a ∪ S_b, π' agrees with π on all powers.
  have h_out_pow : ∀ x, ¬ π.SameCycle a x → ¬ π.SameCycle b x →
      ∀ k : ℕ, (π' ^ k) x = (π ^ k) x := by
    intro x hxa hxb k
    apply mul_swap_pow_avoid
    intro j _
    constructor
    · intro heq; exact hxa ⟨-(j : ℤ), by
        rw [← heq, ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add]; simp⟩
    · intro heq; exact hxb ⟨-(j : ℤ), by
        rw [← heq, ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add]; simp⟩
  have h_iff : ∀ x y, π'.SameCycle x y ↔
      π.SameCycle x y ∨
      ((π.SameCycle a x ∨ π.SameCycle b x) ∧ (π.SameCycle a y ∨ π.SameCycle b y)) := by
    intro x y
    constructor
    · intro hxy
      by_cases hx : π.SameCycle a x ∨ π.SameCycle b x
      · by_cases hy : π.SameCycle a y ∨ π.SameCycle b y
        · exact Or.inr ⟨hx, hy⟩
        · push Not at hy
          obtain ⟨k, hk⟩ := (sameCycle_iff_exists_pow π' y x).mp hxy.symm
          rw [h_out_pow y hy.1 hy.2 k] at hk
          have hpy : π.SameCycle y x := (sameCycle_iff_exists_pow π y x).mpr ⟨k, hk⟩
          rcases hx with hxa | hxb
          · exact (hy.1 (hxa.trans hpy.symm)).elim
          · exact (hy.2 (hxb.trans hpy.symm)).elim
      · push Not at hx
        obtain ⟨k, hk⟩ := (sameCycle_iff_exists_pow π' x y).mp hxy
        rw [h_out_pow x hx.1 hx.2 k] at hk
        exact Or.inl ((sameCycle_iff_exists_pow π x y).mpr ⟨k, hk⟩)
    · rintro (hxy | ⟨hx, hy⟩)
      · by_cases hxa : π.SameCycle a x
        · exact (h_orb_a x hxa).symm.trans (h_orb_a y (hxa.trans hxy))
        · by_cases hxb : π.SameCycle b x
          · exact (h_orb_b x hxb).symm.trans (h_orb_b y (hxb.trans hxy))
          · obtain ⟨k, hk⟩ := (sameCycle_iff_exists_pow π x y).mp hxy
            exact (sameCycle_iff_exists_pow π' x y).mpr ⟨k, (h_out_pow x hxa hxb k).trans hk⟩
      · have hx' : π'.SameCycle a x := hx.elim (h_orb_a x) (h_orb_b x)
        have hy' : π'.SameCycle a y := hy.elim (h_orb_a y) (h_orb_b y)
        exact hx'.symm.trans hy'
  -- Step 3: construct bijection between {o : CycleOrbit π // o ≠ toOrbit π b} and CycleOrbit π'.
  let f : {o : CycleOrbit π // o ≠ toOrbit π b} → CycleOrbit π' := fun o =>
    Quotient.liftOn o.1 (fun d => toOrbit π' d) (fun x y hxy =>
      (toOrbit_eq_iff π' x y).mpr ((h_iff x y).mpr (Or.inl hxy)))
  have hf_bij : Function.Bijective f := by
    constructor
    · rintro ⟨o1, ho1⟩ ⟨o2, ho2⟩ heq
      induction o1 using Quotient.ind with
      | _ x =>
        induction o2 using Quotient.ind with
        | _ y =>
          apply Subtype.ext
          have hxy := (toOrbit_eq_iff π' x y).mp heq
          rcases (h_iff x y).mp hxy with h | ⟨hx, hy⟩
          · exact (toOrbit_eq_iff π x y).mpr h
          · have hxb : ¬ π.SameCycle b x := fun h => ho1 ((toOrbit_eq_iff π x b).mpr h.symm)
            have hyb : ¬ π.SameCycle b y := fun h => ho2 ((toOrbit_eq_iff π y b).mpr h.symm)
            have hxa := hx.resolve_right hxb
            have hya := hy.resolve_right hyb
            exact (toOrbit_eq_iff π x y).mpr (hxa.symm.trans hya)
    · intro o
      induction o using Quotient.ind with
      | _ x =>
        by_cases hxb : π.SameCycle b x
        · refine ⟨⟨toOrbit π a, fun h => hnot ((toOrbit_eq_iff π a b).mp h)⟩, ?_⟩
          exact (toOrbit_eq_iff π' a x).mpr (h_orb_b x hxb)
        · refine ⟨⟨toOrbit π x, fun h => hxb ((toOrbit_eq_iff π x b).mp h).symm⟩, rfl⟩
  have hcard := Fintype.card_of_bijective hf_bij
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq] at hcard
  have hpos : 1 ≤ Fintype.card (CycleOrbit π) :=
    Fintype.card_pos_iff.mpr ⟨toOrbit π a⟩
  rw [numCycles_eq_card, numCycles_eq_card]
  dsimp only [π'] at hcard
  omega

lemma numCycles_mul_swap_of_sameCycle {D : Type} [Fintype D] (π : Equiv.Perm D)
    {a b : D} (hab : a ≠ b) (hsame : π.SameCycle a b) :
    numCycles π + 1 = numCycles (π * Equiv.swap a b) := by
  let π' := π * Equiv.swap a b
  have hnot : ¬ π'.SameCycle a b := by
    obtain ⟨m, hm0, hm, hm_min⟩ := exists_minimal_pos_pow π hsame.symm
    have hcycle : ∀ j, j < m → (π' ^ (j + 1)) a = (π ^ (j + 1)) b := by
      intro j hj
      rw [pow_succ, Equiv.Perm.mul_apply]
      have h1 : π' a = π b := by simp [π']
      rw [h1, pow_succ, Equiv.Perm.mul_apply]
      apply mul_swap_pow_avoid
      intro r hr
      refine ⟨?_, ?_⟩
      · rw [← Equiv.Perm.mul_apply, ← pow_succ]; exact (hm_min (r + 1) (by omega) (by omega)).2
      · rw [← Equiv.Perm.mul_apply, ← pow_succ]; exact (hm_min (r + 1) (by omega) (by omega)).1
    have hloop : (π' ^ m) a = a := by
      have := hcycle (m - 1) (by omega)
      rw [show m - 1 + 1 = m by omega] at this
      exact this.trans hm
    intro h
    obtain ⟨k, hk⟩ := (sameCycle_iff_exists_pow π' a b).mp h
    have hmod : (π' ^ (k % m)) a = b := by
      rw [← hk]
      have hmul : ∀ q : ℕ, (π' ^ (m * q)) a = a := by
        intro q; induction q with
        | zero => simp
        | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hloop, ih]
      conv_rhs => rw [← Nat.div_add_mod k m, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
    by_cases h0 : k % m = 0
    · simp only [h0, pow_zero, Equiv.Perm.coe_one, id_eq] at hmod; exact hab hmod
    · have hlt : k % m < m := Nat.mod_lt k hm0
      have hs := hcycle (k % m - 1) (by omega)
      rw [show k % m - 1 + 1 = k % m by omega, hmod] at hs
      exact (hm_min (k % m) (by omega) hlt).1 hs.symm
  have h := numCycles_mul_swap_of_not_sameCycle π' hnot
  have hback : π' * Equiv.swap a b = π := by simp [π', mul_assoc]
  rwa [hback] at h

lemma numCycles_mul_swap_le {D : Type} [Fintype D] (π : Equiv.Perm D) (a b : D) :
    numCycles (π * Equiv.swap a b) ≤ numCycles π + 1 := by
  by_cases hab : a = b
  · subst hab
    have h1 : Equiv.swap a a = (1 : Equiv.Perm D) := Equiv.swap_self a
    rw [h1, mul_one]; omega
  · by_cases hs : π.SameCycle a b
    · have := numCycles_mul_swap_of_sameCycle π hab hs; omega
    · have := numCycles_mul_swap_of_not_sameCycle π hs; omega

lemma numCycles_mul_involution_le {D : Type} [Fintype D] (π α : Equiv.Perm D)
    (hα : ∀ d, α (α d) = d) :
    2 * numCycles (π * α) ≤ 2 * numCycles π + (Finset.univ.filter fun d => α d ≠ d).card := by
  generalize hk : (Finset.univ.filter fun d => α d ≠ d).card = k
  induction k using Nat.strong_induction_on generalizing α with
  | h k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      have hα1 : α = 1 := by
        ext d
        have hmem : d ∉ Finset.univ.filter (fun d => α d ≠ d) := by
          rw [Finset.card_eq_zero.mp hk]; simp
        simpa using hmem
      simp [hα1]
    · have hne : (Finset.univ.filter fun d => α d ≠ d).Nonempty :=
        Finset.card_pos.mp (by omega)
      obtain ⟨d, hd⟩ := hne
      have hda : α d ≠ d := (Finset.mem_filter.mp hd).2
      let t := Equiv.swap d (α d)
      let α' := α * t
      have hα'_sq : ∀ x, α' (α' x) = x := by
        intro x
        by_cases hx1 : x = d
        · subst hx1; simp [α', t, hα]
        · by_cases hx2 : x = α d
          · subst hx2; simp [α', t]
          · have hαx1 : α x ≠ d := fun h => hx2 (by rw [← h, hα])
            have hαx2 : α x ≠ α d := fun h => hx1 (α.injective h)
            simp [α', t, Equiv.swap_apply_of_ne_of_ne hx1 hx2,
              Equiv.swap_apply_of_ne_of_ne hαx1 hαx2, hα]
      have hset : (Finset.univ.filter fun x => α' x ≠ x) =
          (Finset.univ.filter fun x => α x ≠ x) \ {d, α d} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          Finset.mem_insert, Finset.mem_singleton, not_or]
        by_cases hx1 : x = d
        · subst hx1; simp [α', t, hα]
        · by_cases hx2 : x = α d
          · subst hx2; simp [α', t, hα]
          · simp [α', t, Equiv.swap_apply_of_ne_of_ne hx1 hx2, hx1, hx2]
      have hsub : ({d, α d} : Finset D) ⊆ Finset.univ.filter fun x => α x ≠ x := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hx with rfl | rfl
        · exact hda
        · rw [hα]; exact hda.symm
      have hcard2 : ({d, α d} : Finset D).card = 2 := by
        rw [Finset.card_insert_of_notMem (by simp [hda.symm]), Finset.card_singleton]
      have hcard' : (Finset.univ.filter fun x => α' x ≠ x).card = k - 2 := by
        rw [hset, Finset.card_sdiff_of_subset hsub, hk, hcard2]
      have h2le : 2 ≤ k := by rw [← hk, ← hcard2]; exact Finset.card_le_card hsub
      have hih := ih (k - 2) (by omega) α' hα'_sq hcard'
      have hmul : π * α = (π * α') * Equiv.swap d (α d) := by simp [α', t, mul_assoc]
      have hstep := numCycles_mul_swap_le (π * α') d (α d)
      rw [hmul]
      omega

lemma card_even_of_fpf_involution {D : Type} [Fintype D] (α : Equiv.Perm D)
    (hsq : ∀ d, α (α d) = d) (hne : ∀ d, α d ≠ d) :
    2 * (Fintype.card D / 2) = Fintype.card D := by
  have heven : Even (Fintype.card D) := by
    suffices ∀ s : Finset D, (∀ x ∈ s, α x ∈ s) → Even s.card from
      this Finset.univ (fun _ _ => Finset.mem_univ _)
    intro s
    induction s using Finset.strongInduction with
    | H s ih =>
      intro hclosed
      by_cases hs : s = ∅
      · subst hs; simp
      · obtain ⟨d, hd⟩ := Finset.nonempty_iff_ne_empty.mpr hs
        let s' := s \ {d, α d}
        have hsub : ({d, α d} : Finset D) ⊆ s := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hd
          · rw [Finset.mem_singleton.mp hx]; exact hclosed d hd
        have hlt : s' ⊂ s := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩
          intro heq
          have : d ∈ s' := heq.symm ▸ hd
          simp [s'] at this
        have hcl' : ∀ x ∈ s', α x ∈ s' := by
          intro x hx
          simp only [s', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hx ⊢
          refine ⟨hclosed x hx.1, fun h => hx.2.2 (by rw [← h, hsq]),
            fun h => hx.2.1 (α.injective h)⟩
        have hev' := ih s' hlt hcl'
        have hcard2 : ({d, α d} : Finset D).card = 2 := by
          rw [Finset.card_insert_of_notMem (by simp [(hne d).symm]), Finset.card_singleton]
        have hcs : s'.card + 2 = s.card := by
          rw [← hcard2, Finset.card_sdiff_of_subset hsub]
          have := Finset.card_le_card hsub; omega
        rw [← hcs]
        exact hev'.add ⟨1, rfl⟩
  obtain ⟨m, hm⟩ := heven
  omega

-- Skipping a single element x from a permutation π.
def skipElem {D : Type} (π : Equiv.Perm D) (x : D) : Equiv.Perm {d : D // d ≠ x} where
  toFun d := ⟨if π d.1 = x then π x else π d.1, by
    split_ifs with h
    · intro hxx; exact d.2 (π.injective (h.trans hxx.symm))
    · exact h⟩
  invFun d := ⟨if π⁻¹ d.1 = x then π⁻¹ x else π⁻¹ d.1, by
    split_ifs with h
    · intro hxx; exact d.2 (π⁻¹.injective (h.trans hxx.symm))
    · exact h⟩
  left_inv d := by
    apply Subtype.ext
    dsimp only
    by_cases h1 : π d.1 = x
    · simp only [h1, ite_true]
      have h2 : π⁻¹ (π x) = x := by simp
      simp only [h2, ite_true]
      exact π.injective (by simp [h1])
    · simp only [h1, ite_false]
      have h2 : π⁻¹ (π d.1) = d.1 := by simp
      simp only [h2, d.2, ite_false]
  right_inv d := by
    apply Subtype.ext
    dsimp only
    by_cases h1 : π⁻¹ d.1 = x
    · simp only [h1, ite_true]
      have h2 : π (π⁻¹ x) = x := by simp
      simp only [h2, ite_true]
      exact π⁻¹.injective (by simp [h1])
    · simp only [h1, ite_false]
      have h2 : π (π⁻¹ d.1) = d.1 := by simp
      simp only [h2, d.2, ite_false]

@[local simp] lemma skipElem_val {D : Type} (π : Equiv.Perm D) (x : D) (d : {d : D // d ≠ x}) :
    (skipElem π x d).1 = if π d.1 = x then π x else π d.1 := rfl

lemma skipElem_sameCycle_iff {D : Type} [Fintype D] (π : Equiv.Perm D) (x : D)
    (a b : {d : D // d ≠ x}) :
    (skipElem π x).SameCycle a b ↔ π.SameCycle a.1 b.1 := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := (sameCycle_iff_exists_pow (skipElem π x) a b).mp h
    suffices ∀ (n : ℕ) (u : {d : D // d ≠ x}), π.SameCycle u.1 ((skipElem π x ^ n) u).1 by
      simpa [hk] using this k a
    intro n
    induction n with
    | zero => intro u; simp [Equiv.Perm.SameCycle.refl]
    | succ n ih =>
      intro u
      rw [pow_succ, Equiv.Perm.mul_apply]
      have hstep : π.SameCycle u.1 (skipElem π x u).1 := by
        dsimp [skipElem]
        split_ifs with h1
        · exact ⟨2, by simp [pow_two, h1]⟩
        · exact ⟨1, by simp⟩
      exact hstep.trans (ih _)
  · intro h
    obtain ⟨k, hk⟩ := (sameCycle_iff_exists_pow π a.1 b.1).mp h
    clear h
    induction k using Nat.strong_induction_on generalizing a with
    | h k ih =>
      cases k with
      | zero =>
        have : a = b := Subtype.ext (by simpa using hk)
        subst this; exact Equiv.Perm.SameCycle.refl _ _
      | succ k =>
        rw [pow_succ, Equiv.Perm.mul_apply] at hk
        by_cases hax : π a.1 = x
        · cases k with
          | zero =>
            simp only [pow_zero, Equiv.Perm.coe_one, id_eq] at hk
            exact (b.2 (hk.symm.trans hax)).elim
          | succ k' =>
            rw [pow_succ, Equiv.Perm.mul_apply, hax] at hk
            let next : {d : D // d ≠ x} := ⟨π x, fun hxx => a.2 (π.injective (hax.trans hxx.symm))⟩
            have hstep : (skipElem π x).SameCycle a next :=
              ⟨1, by apply Subtype.ext; simp [skipElem, hax, next]⟩
            exact hstep.trans (ih k' (by omega) next hk)
        · let next : {d : D // d ≠ x} := ⟨π a.1, hax⟩
          have hstep : (skipElem π x).SameCycle a next :=
            ⟨1, by apply Subtype.ext; simp [skipElem, hax, next]⟩
          exact hstep.trans (ih k (by omega) next hk)

lemma numCycles_skipElem_of_ne {D : Type} [Fintype D] (π : Equiv.Perm D) (x : D)
    (hx : π x ≠ x) : numCycles (skipElem π x) = numCycles π := by
  let f : CycleOrbit (skipElem π x) → CycleOrbit π := fun o =>
    Quotient.liftOn o (fun d => toOrbit π d.1) (fun a b hab =>
      (toOrbit_eq_iff π a.1 b.1).mpr ((skipElem_sameCycle_iff π x a b).mp hab))
  have hf : Function.Bijective f := by
    constructor
    · intro o1 o2 heq
      induction o1 using Quotient.ind with
      | _ a =>
        induction o2 using Quotient.ind with
        | _ b =>
          exact (toOrbit_eq_iff (skipElem π x) a b).mpr
            ((skipElem_sameCycle_iff π x a b).mpr ((toOrbit_eq_iff π a.1 b.1).mp heq))
    · intro o
      induction o using Quotient.ind with
      | _ d =>
        by_cases hdx : d = x
        · subst hdx
          refine ⟨toOrbit (skipElem π d) ⟨π d, hx⟩, ?_⟩
          exact toOrbit_apply π d
        · exact ⟨toOrbit (skipElem π x) ⟨d, hdx⟩, rfl⟩
  rw [numCycles_eq_card, numCycles_eq_card]
  exact Fintype.card_of_bijective hf

lemma numCycles_skipElem_of_eq {D : Type} [Fintype D] (π : Equiv.Perm D) (x : D)
    (hx : π x = x) : numCycles (skipElem π x) + 1 = numCycles π := by
  let f : CycleOrbit (skipElem π x) → {o : CycleOrbit π // o ≠ toOrbit π x} := fun o =>
    Quotient.liftOn o (fun d => ⟨toOrbit π d.1, by
      intro heq
      obtain ⟨k, hk⟩ := (sameCycle_iff_exists_pow π x d.1).mp ((toOrbit_eq_iff π d.1 x).mp heq).symm
      have hfix : ∀ n : ℕ, (π ^ n) x = x := by
        intro n; induction n with
        | zero => rfl
        | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hx]
      exact d.2 (hk.symm.trans (hfix k))⟩) (fun a b hab =>
      Subtype.ext ((toOrbit_eq_iff π a.1 b.1).mpr ((skipElem_sameCycle_iff π x a b).mp hab)))
  have hf : Function.Bijective f := by
    constructor
    · intro o1 o2 heq
      induction o1 using Quotient.ind with
      | _ a =>
        induction o2 using Quotient.ind with
        | _ b =>
          exact (toOrbit_eq_iff (skipElem π x) a b).mpr
            ((skipElem_sameCycle_iff π x a b).mpr
              ((toOrbit_eq_iff π a.1 b.1).mp (congrArg Subtype.val heq)))
    · rintro ⟨o, ho⟩
      induction o using Quotient.ind with
      | _ d =>
        have hdx : d ≠ x := fun h => ho (by subst h; rfl)
        exact ⟨toOrbit (skipElem π x) ⟨d, hdx⟩, Subtype.ext rfl⟩
  have hc := Fintype.card_of_bijective hf
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq] at hc
  have hpos : 1 ≤ Fintype.card (CycleOrbit π) := Fintype.card_pos_iff.mpr ⟨toOrbit π x⟩
  rw [numCycles_eq_card, numCycles_eq_card]
  omega

lemma numCycles_congr {D₁ D₂ : Type} [Fintype D₁] [Fintype D₂]
    (e : D₁ ≃ D₂) (π₁ : Equiv.Perm D₁) (π₂ : Equiv.Perm D₂)
    (he : ∀ d, e (π₁ d) = π₂ (e d)) :
    numCycles π₁ = numCycles π₂ := by
  have hepow : ∀ (n : ℕ) (d : D₁), e ((π₁ ^ n) d) = (π₂ ^ n) (e d) := by
    intro n; induction n with
    | zero => intro d; rfl
    | succ n ih => intro d; rw [pow_succ', Equiv.Perm.mul_apply, he, ih, ← Equiv.Perm.mul_apply, ← pow_succ']
  have hsame : ∀ a b, π₁.SameCycle a b ↔ π₂.SameCycle (e a) (e b) := by
    intro a b
    rw [sameCycle_iff_exists_pow, sameCycle_iff_exists_pow]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨k, (hepow k a).symm⟩
    · rintro ⟨k, hk⟩; exact ⟨k, e.injective ((hepow k a).trans hk)⟩
  let f : CycleOrbit π₁ → CycleOrbit π₂ := fun o =>
    Quotient.liftOn o (fun d => toOrbit π₂ (e d))
      (fun a b hab => (toOrbit_eq_iff π₂ _ _).mpr ((hsame a b).mp hab))
  have hf : Function.Bijective f := by
    constructor
    · intro o1 o2 h
      induction o1 using Quotient.ind with
      | _ a =>
        induction o2 using Quotient.ind with
        | _ b =>
          exact (toOrbit_eq_iff π₁ a b).mpr ((hsame a b).mpr ((toOrbit_eq_iff π₂ _ _).mp h))
    · intro o
      induction o using Quotient.ind with
      | _ y =>
        refine ⟨toOrbit π₁ (e.symm y), ?_⟩
        change toOrbit π₂ (e (e.symm y)) = toOrbit π₂ y
        simp
  rw [numCycles_eq_card, numCycles_eq_card]
  exact Fintype.card_of_bijective hf

-- Skipping two distinct elements a, b from a permutation π.
def skipTwo {D : Type} (π : Equiv.Perm D) (a b : D) (hab : b ≠ a) :
    Equiv.Perm {x : D // x ≠ a ∧ x ≠ b} :=
  let e : {x : D // x ≠ a ∧ x ≠ b} ≃ {y : {x : D // x ≠ a} // y ≠ ⟨b, hab⟩} :=
    { toFun := fun x => ⟨⟨x.1, x.2.1⟩, fun h => x.2.2 (congrArg Subtype.val h)⟩
      invFun := fun y => ⟨y.1.1, y.1.2, fun h => y.2 (Subtype.ext h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  e.trans ((skipElem (skipElem π a) ⟨b, hab⟩).trans e.symm)

@[local simp] lemma skipTwo_val {D : Type} (π : Equiv.Perm D) (a b : D) (hab : b ≠ a)
    (d : {x : D // x ≠ a ∧ x ≠ b}) :
    (skipTwo π a b hab d).1 =
      if (if π d.1 = a then π a else π d.1) = b
      then (if π b = a then π a else π b)
      else (if π d.1 = a then π a else π d.1) := by
  dsimp only [skipTwo, Equiv.trans_apply, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  rw [skipElem_val]
  by_cases h : (if π d.1 = a then π a else π d.1) = b
  · have h' : skipElem π a ⟨d.1, d.2.1⟩ = ⟨b, hab⟩ := Subtype.ext (by rw [skipElem_val]; exact h)
    rw [if_pos h', if_pos h, skipElem_val]
  · have h' : skipElem π a ⟨d.1, d.2.1⟩ ≠ ⟨b, hab⟩ := fun heq =>
      h (by have := congrArg Subtype.val heq; rwa [skipElem_val] at this)
    rw [if_neg h', if_neg h, skipElem_val]

lemma skipTwo_sameCycle_iff {D : Type} [Fintype D] (π : Equiv.Perm D) (a b : D) (hab : b ≠ a)
    (u v : {x : D // x ≠ a ∧ x ≠ b}) :
    (skipTwo π a b hab).SameCycle u v ↔ π.SameCycle u.1 v.1 := by
  let e : {x : D // x ≠ a ∧ x ≠ b} ≃ {y : {x : D // x ≠ a} // y ≠ ⟨b, hab⟩} :=
    { toFun := fun x => ⟨⟨x.1, x.2.1⟩, fun h => x.2.2 (congrArg Subtype.val h)⟩
      invFun := fun y => ⟨y.1.1, y.1.2, fun h => y.2 (Subtype.ext h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hpow : ∀ (n : ℕ) (x : {x : D // x ≠ a ∧ x ≠ b}),
      e (((skipTwo π a b hab) ^ n) x) = ((skipElem (skipElem π a) ⟨b, hab⟩) ^ n) (e x) := by
    intro n; induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply, ← ih]
      change e ((e.trans ((skipElem (skipElem π a) ⟨b, hab⟩).trans e.symm)) _) = _
      simp
  have h1 : (skipTwo π a b hab).SameCycle u v ↔
      (skipElem (skipElem π a) ⟨b, hab⟩).SameCycle (e u) (e v) := by
    rw [sameCycle_iff_exists_pow, sameCycle_iff_exists_pow]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨k, (hpow k u).symm⟩
    · rintro ⟨k, hk⟩; exact ⟨k, e.injective ((hpow k u).trans hk)⟩
  rw [h1, skipElem_sameCycle_iff, skipElem_sameCycle_iff]
  rfl

lemma numCycles_skipTwo_of_ne {D : Type} [Fintype D] (π : Equiv.Perm D) (a b : D) (hab : b ≠ a)
    (ha : π a ≠ a) (hb : skipElem π a ⟨b, hab⟩ ≠ ⟨b, hab⟩) :
    numCycles (skipTwo π a b hab) = numCycles π := by
  let e : {x : D // x ≠ a ∧ x ≠ b} ≃ {y : {x : D // x ≠ a} // y ≠ ⟨b, hab⟩} :=
    { toFun := fun x => ⟨⟨x.1, x.2.1⟩, fun h => x.2.2 (congrArg Subtype.val h)⟩
      invFun := fun y => ⟨y.1.1, y.1.2, fun h => y.2 (Subtype.ext h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h1 : numCycles (skipTwo π a b hab) = numCycles (skipElem (skipElem π a) ⟨b, hab⟩) :=
    numCycles_congr e _ _ (fun x => by
      change e ((e.trans ((skipElem (skipElem π a) ⟨b, hab⟩).trans e.symm)) x) = _; simp)
  rw [h1, numCycles_skipElem_of_ne _ _ hb, numCycles_skipElem_of_ne _ _ ha]

-- Insert `none` immediately before `some target` in π.
def insertBefore {D : Type} (π : Equiv.Perm D) (t : D) : Equiv.Perm (Option D) where
  toFun
    | none => some t
    | some d => if π d = t then none else some (π d)
  invFun
    | none => some (π⁻¹ t)
    | some d => if d = t then none else some (π⁻¹ d)
  left_inv o := by
    cases o with
    | none => simp
    | some d =>
      dsimp only
      by_cases h : π d = t
      · rw [if_pos h]; exact congrArg some (π.injective (by simp [h]))
      · rw [if_neg h]; simp [h]
  right_inv o := by
    cases o with
    | none => simp
    | some d =>
      dsimp only
      by_cases h : d = t
      · subst h; simp
      · rw [if_neg h]; simp [h]

lemma numCycles_insertBefore {D : Type} [Fintype D] (π : Equiv.Perm D) (t : D) :
    numCycles (insertBefore π t) = numCycles π := by
  have hne : insertBefore π t none ≠ none := by simp [insertBefore]
  rw [← numCycles_skipElem_of_ne (insertBefore π t) none hne]
  let e : {o : Option D // o ≠ none} ≃ D :=
    { toFun := fun o => o.1.get (Option.isSome_iff_ne_none.mpr o.2)
      invFun := fun d => ⟨some d, Option.some_ne_none d⟩
      left_inv := fun o => by cases h : o.1 with
        | none => exact (o.2 h).elim
        | some d => apply Subtype.ext; simp [h]
      right_inv := fun d => rfl }
  apply numCycles_congr e (skipElem (insertBefore π t) none) π
  rintro ⟨o, ho⟩
  cases o with
  | none => exact (ho rfl).elim
  | some d =>
    by_cases h1 : π d = t <;> simp [e, skipElem, insertBefore, h1]

-- Extend π to `Option D` by fixing `none`.
def extendFix {D : Type} (π : Equiv.Perm D) : Equiv.Perm (Option D) where
  toFun
    | none => none
    | some d => some (π d)
  invFun
    | none => none
    | some d => some (π⁻¹ d)
  left_inv o := by cases o <;> simp
  right_inv o := by cases o <;> simp

lemma numCycles_extendFix {D : Type} [Fintype D] (π : Equiv.Perm D) :
    numCycles (extendFix π) = numCycles π + 1 := by
  have heq : extendFix π none = none := rfl
  have h1 := numCycles_skipElem_of_eq (extendFix π) none heq
  let e : {o : Option D // o ≠ none} ≃ D :=
    { toFun := fun o => o.1.get (Option.isSome_iff_ne_none.mpr o.2)
      invFun := fun d => ⟨some d, Option.some_ne_none d⟩
      left_inv := fun o => by cases h : o.1 with
        | none => exact (o.2 h).elim
        | some d => apply Subtype.ext; simp [h]
      right_inv := fun d => rfl }
  have h2 : numCycles (skipElem (extendFix π) none) = numCycles π := by
    apply numCycles_congr e (skipElem (extendFix π) none) π
    rintro ⟨o, ho⟩
    cases o with
    | none => exact (ho rfl).elim
    | some d => simp [e, skipElem, extendFix]
  rw [h2] at h1
  exact h1.symm

end
end PermCycles

open PermCycles

-- Combinatorial DartMap structure.
structure DartMap (D : Type) where
  α : Equiv.Perm D
  σ : Equiv.Perm D
  α_sq : ∀ d, α (α d) = d
  α_ne : ∀ d, α d ≠ d

namespace DartMap
noncomputable section
open scoped Classical

variable {D : Type} (M : DartMap D)

def φ : Equiv.Perm D := M.σ * M.α

abbrev Vert : Type := CycleOrbit M.σ
abbrev Face : Type := CycleOrbit M.φ

def src (d : D) : M.Vert := toOrbit M.σ d
def dst (d : D) : M.Vert := M.src (M.α d)
def face (d : D) : M.Face := toOrbit M.φ d

def V : ℕ := numCycles M.σ
def F : ℕ := numCycles M.φ
def E : ℕ := let _ := M; Nat.card D / 2

lemma α_inv : M.α⁻¹ = M.α := by
  ext d; exact M.α.injective (by simp [M.α_sq])

lemma src_σ (d : D) : M.src (M.σ d) = M.src d := toOrbit_apply M.σ d

lemma face_φ (d : D) : M.face (M.φ d) = M.face d := toOrbit_apply M.φ d

lemma face_α (d : D) : M.face (M.α d) = M.face (M.σ d) := by
  have h : M.φ (M.α d) = M.σ d := by simp [φ, M.α_sq]
  rw [← h, M.face_φ]

def graph : SimpleGraph M.Vert where
  Adj u v := u ≠ v ∧ ∃ d : D, M.src d = u ∧ M.dst d = v
  symm := ⟨by
    rintro u v ⟨hne, d, h1, h2⟩
    exact ⟨hne.symm, M.α d, h2, by simpa [dst, M.α_sq] using h1⟩⟩
  loopless := ⟨by rintro u ⟨hne, _⟩; exact hne rfl⟩

def IsConnected : Prop := Nonempty D ∧ M.graph.Connected

def IsGenusZero : Prop := M.IsConnected ∧ M.V + M.F = M.E + 2

def IsSimple : Prop :=
  (∀ d : D, M.src d ≠ M.dst d) ∧
  (∀ d e : D, M.src d = M.src e → M.dst d = M.dst e → d = e)

def IsTriangulation : Prop :=
  M.IsGenusZero ∧ M.IsSimple ∧ (∀ d : D, (M.φ ^ 3) d = d)

variable [Fintype D]

lemma two_mul_E : 2 * M.E = Fintype.card D := by
  rw [E, Nat.card_eq_fintype_card]
  exact card_even_of_fpf_involution M.α M.α_sq M.α_ne

omit [Fintype D] in
lemma adj_src_dst_of_ne {d : D} (h : M.src d ≠ M.dst d) : M.graph.Adj (M.src d) (M.dst d) :=
  ⟨h, d, rfl, rfl⟩

omit [Fintype D] in
lemma reachable_src_dst (d : D) : M.graph.Reachable (M.src d) (M.dst d) := by
  by_cases h : M.src d = M.dst d
  · rw [h]
  · exact (M.adj_src_dst_of_ne h).reachable

-- Contracting a non-loop edge {d, α d} when card D >= 4.
def contractEdge (d : D) : DartMap {x : D // x ≠ d ∧ x ≠ M.α d} where
  α :=
    { toFun := fun x => ⟨M.α x.1,
        ⟨fun h => x.2.2 (M.α.injective (h.trans (M.α_sq d).symm)),
         fun h => x.2.1 (M.α.injective h)⟩⟩
      invFun := fun x => ⟨M.α x.1,
        ⟨fun h => x.2.2 (M.α.injective (h.trans (M.α_sq d).symm)),
         fun h => x.2.1 (M.α.injective h)⟩⟩
      left_inv := fun x => Subtype.ext (M.α_sq x.1)
      right_inv := fun x => Subtype.ext (M.α_sq x.1) }
  σ := skipTwo (M.σ * Equiv.swap d (M.α d)) d (M.α d) (M.α_ne d)
  α_sq := fun x => Subtype.ext (M.α_sq x.1)
  α_ne := fun x h => M.α_ne x.1 (congrArg Subtype.val h)

lemma contractEdge_card (d : D) :
    Fintype.card {x : D // x ≠ d ∧ x ≠ M.α d} + 2 = Fintype.card D := by
  have hsub : ({d, M.α d} : Finset D) ⊆ Finset.univ := Finset.subset_univ _
  have hcard2 : ({d, M.α d} : Finset D).card = 2 := by
    rw [Finset.card_insert_of_notMem (by simp [(M.α_ne d).symm]), Finset.card_singleton]
  have heq : Fintype.card {x : D // x ≠ d ∧ x ≠ M.α d} =
      (Finset.univ \ ({d, M.α d} : Finset D)).card := by
    rw [Fintype.card_subtype]
    congr 1; ext x; simp [not_or]
  rw [heq, Finset.card_sdiff_of_subset hsub, Finset.card_univ, hcard2]
  have hle : 2 ≤ Fintype.card D := by
    rw [← hcard2, ← Finset.card_univ]; exact Finset.card_le_card hsub
  omega

lemma contractEdge_E (d : D) : (M.contractEdge d).E + 1 = M.E := by
  have h1 := M.two_mul_E
  have h2 := (M.contractEdge d).two_mul_E
  have h3 := M.contractEdge_card d
  omega

-- Explicit formula for φ of contractEdge: it is just skipping d and α d in M.φ!
omit [Fintype D] in
lemma contractEdge_φ_eq (d : D) :
    (M.contractEdge d).φ = skipTwo M.φ d (M.α d) (M.α_ne d) := by
  ext ⟨x, hxd, hxαd⟩
  have hαx_ne_d : M.α x ≠ d := fun h => hxαd (M.α.injective (h.trans (M.α_sq d).symm))
  have hαx_ne_αd : M.α x ≠ M.α d := fun h => hxd (M.α.injective h)
  have hσ1_αx : (M.σ * Equiv.swap d (M.α d)) (M.α x) = M.φ x := by
    simp [φ, Equiv.swap_apply_of_ne_of_ne hαx_ne_d hαx_ne_αd]
  have hσ1_d : (M.σ * Equiv.swap d (M.α d)) d = M.φ d := by simp [φ]
  have hσ1_αd : (M.σ * Equiv.swap d (M.α d)) (M.α d) = M.φ (M.α d) := by simp [φ, M.α_sq]
  change ((skipTwo (M.σ * Equiv.swap d (M.α d)) d (M.α d) (M.α_ne d))
    ((M.contractEdge d).α ⟨x, hxd, hxαd⟩)).1 = (skipTwo M.φ d (M.α d) (M.α_ne d) ⟨x, hxd, hxαd⟩).1
  rw [skipTwo_val, skipTwo_val]
  change (if (if (M.σ * Equiv.swap d (M.α d)) (M.α x) = d then (M.σ * Equiv.swap d (M.α d)) d
      else (M.σ * Equiv.swap d (M.α d)) (M.α x)) = M.α d
    then if (M.σ * Equiv.swap d (M.α d)) (M.α d) = d then (M.σ * Equiv.swap d (M.α d)) d
      else (M.σ * Equiv.swap d (M.α d)) (M.α d)
    else if (M.σ * Equiv.swap d (M.α d)) (M.α x) = d then (M.σ * Equiv.swap d (M.α d)) d
      else (M.σ * Equiv.swap d (M.α d)) (M.α x)) = _
  simp only [hσ1_αx, hσ1_d, hσ1_αd]

lemma fix_orbit_unique {D : Type} [Fintype D] (π : Equiv.Perm D) {d x : D}
    (hfix : π d = d) (hs : π.SameCycle d x) : x = d := by
  obtain ⟨k, hk⟩ := (sameCycle_iff_exists_pow π d x).mp hs
  have hpow : ∀ n : ℕ, (π ^ n) d = d := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
  exact hk.symm.trans (hpow k)

lemma contractEdge_not_isolated (d : D) (hconn : M.IsConnected) (hne : M.src d ≠ M.dst d)
    (hcard : 4 ≤ Fintype.card D) :
    ¬ (M.σ (M.α d) = M.α d ∧ M.σ d = d) := by
  rintro ⟨h1, h2⟩
  have hcard' := M.contractEdge_card d
  have hne' : Nonempty {x : D // x ≠ d ∧ x ≠ M.α d} := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨⟨x, hxd, hxαd⟩⟩ := hne'
  have hclosed' : ∀ {a b : M.Vert}, M.graph.Walk a b →
      (a = M.src d ∨ a = M.dst d) → (b = M.src d ∨ b = M.dst d) := by
    intro a b w
    induction w with
    | nil => exact id
    | @cons u z _ hadj _ ih =>
      intro hu
      apply ih
      rcases hadj with ⟨_, e, heu, hez⟩
      rcases hu with rfl | rfl
      · have hed : e = d := fix_orbit_unique M.σ h2 ((toOrbit_eq_iff M.σ d e).mp heu.symm)
        subst hed; exact Or.inr hez.symm
      · have hed : e = M.α d := fix_orbit_unique M.σ h1 ((toOrbit_eq_iff M.σ (M.α d) e).mp heu.symm)
        subst hed; exact Or.inl (by simpa [dst, M.α_sq] using hez.symm)
  obtain ⟨w⟩ := hconn.2 (M.src d) (M.src x)
  rcases hclosed' w (Or.inl rfl) with hx1 | hx2
  · exact hxd (fix_orbit_unique M.σ h2 ((toOrbit_eq_iff M.σ d x).mp hx1.symm))
  · exact hxαd (fix_orbit_unique M.σ h1 ((toOrbit_eq_iff M.σ (M.α d) x).mp hx2.symm))

-- The canonical surjection M.Vert → (M.contractEdge d).Vert when contracting non-loop d with card D >= 4.
lemma contractEdge_sameCycle_iff (d : D) (hne : M.src d ≠ M.dst d)
    (a b : {x : D // x ≠ d ∧ x ≠ M.α d}) :
    (M.contractEdge d).σ.SameCycle a b ↔
      M.σ.SameCycle a.1 b.1 ∨
      ((M.σ.SameCycle d a.1 ∨ M.σ.SameCycle (M.α d) a.1) ∧
       (M.σ.SameCycle d b.1 ∨ M.σ.SameCycle (M.α d) b.1)) := by
  let σ₁ := M.σ * Equiv.swap d (M.α d)
  change (skipTwo σ₁ d (M.α d) (M.α_ne d)).SameCycle a b ↔ _
  rw [skipTwo_sameCycle_iff]
  have hnot_same : ¬ M.σ.SameCycle d (M.α d) := fun h => hne ((toOrbit_eq_iff M.σ _ _).mpr h)
  have hswap_iff : ∀ x y : D, σ₁.SameCycle x y ↔
      M.σ.SameCycle x y ∨
      ((M.σ.SameCycle d x ∨ M.σ.SameCycle (M.α d) x) ∧
       (M.σ.SameCycle d y ∨ M.σ.SameCycle (M.α d) y)) := by
    have hpow_b : ∀ k : ℕ, (M.σ ^ k) (M.α d) ≠ d := fun k hk =>
      hnot_same (Equiv.Perm.SameCycle.symm ⟨k, by simpa using hk⟩)
    have hpow_a : ∀ k : ℕ, (M.σ ^ k) d ≠ M.α d := fun k hk => hnot_same ⟨k, by simpa using hk⟩
    obtain ⟨kb, hkb0, hkb, hkb_min⟩ := exists_minimal_pos_pow M.σ (Equiv.Perm.SameCycle.refl M.σ (M.α d))
    obtain ⟨ka, hka0, hka, hka_min⟩ := exists_minimal_pos_pow M.σ (Equiv.Perm.SameCycle.refl M.σ d)
    have h_a_to_b_step : ∀ j, j < kb → (σ₁ ^ (j + 1)) d = (M.σ ^ (j + 1)) (M.α d) := by
      intro j hj
      rw [pow_succ, Equiv.Perm.mul_apply]
      have h1' : σ₁ d = M.σ (M.α d) := by simp [σ₁]
      rw [h1', pow_succ, Equiv.Perm.mul_apply]
      apply mul_swap_pow_avoid
      intro r hr
      refine ⟨?_, ?_⟩
      · rw [← Equiv.Perm.mul_apply, ← pow_succ]; exact hpow_b (r + 1)
      · rw [← Equiv.Perm.mul_apply, ← pow_succ]; exact (hkb_min (r + 1) (by omega) (by omega)).1
    have h_a_to_b : (σ₁ ^ kb) d = M.α d := by
      have := h_a_to_b_step (kb - 1) (by omega)
      rw [show kb - 1 + 1 = kb by omega] at this
      exact this.trans hkb
    have h_b_to_a_step : ∀ j, j < ka → (σ₁ ^ (j + 1)) (M.α d) = (M.σ ^ (j + 1)) d := by
      intro j hj
      rw [pow_succ, Equiv.Perm.mul_apply]
      have h1' : σ₁ (M.α d) = M.σ d := by simp [σ₁]
      rw [h1', pow_succ, Equiv.Perm.mul_apply]
      apply mul_swap_pow_avoid
      intro r hr
      refine ⟨?_, ?_⟩
      · rw [← Equiv.Perm.mul_apply, ← pow_succ]; exact (hka_min (r + 1) (by omega) (by omega)).1
      · rw [← Equiv.Perm.mul_apply, ← pow_succ]; exact hpow_a (r + 1)
    have h_same_ab : σ₁.SameCycle d (M.α d) := (sameCycle_iff_exists_pow σ₁ d (M.α d)).mpr ⟨kb, h_a_to_b⟩
    have h_orb_a : ∀ x, M.σ.SameCycle d x → σ₁.SameCycle d x := by
      intro x hx
      obtain ⟨k, _, hk⟩ := exists_pos_pow_eq M.σ hx
      have hmod : (M.σ ^ (k % ka)) d = x := by
        rw [← hk]
        have hmul : ∀ q : ℕ, (M.σ ^ (ka * q)) d = d := by
          intro q; induction q with
          | zero => simp
          | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hka, ih]
        conv_rhs => rw [← Nat.div_add_mod k ka, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
      by_cases hm : k % ka = 0
      · have hx_eq : x = d := by simpa [hm] using hmod.symm
        rw [hx_eq]
      · have hlt : k % ka < ka := Nat.mod_lt k hka0
        have hstep := h_b_to_a_step (k % ka - 1) (by omega)
        rw [show k % ka - 1 + 1 = k % ka by omega, hmod] at hstep
        exact h_same_ab.trans ((sameCycle_iff_exists_pow σ₁ (M.α d) x).mpr ⟨k % ka, hstep⟩)
    have h_orb_b : ∀ x, M.σ.SameCycle (M.α d) x → σ₁.SameCycle d x := by
      intro x hx
      obtain ⟨k, _, hk⟩ := exists_pos_pow_eq M.σ hx
      have hmod : (M.σ ^ (k % kb)) (M.α d) = x := by
        rw [← hk]
        have hmul : ∀ q : ℕ, (M.σ ^ (kb * q)) (M.α d) = M.α d := by
          intro q; induction q with
          | zero => simp
          | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hkb, ih]
        conv_rhs => rw [← Nat.div_add_mod k kb, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
      by_cases hm : k % kb = 0
      · have : x = M.α d := by simpa [hm] using hmod.symm
        subst this; exact h_same_ab
      · have hlt : k % kb < kb := Nat.mod_lt k hkb0
        have hstep := h_a_to_b_step (k % kb - 1) (by omega)
        rw [show k % kb - 1 + 1 = k % kb by omega, hmod] at hstep
        exact (sameCycle_iff_exists_pow σ₁ d x).mpr ⟨k % kb, hstep⟩
    have h_out_pow : ∀ x, ¬ M.σ.SameCycle d x → ¬ M.σ.SameCycle (M.α d) x →
        ∀ k : ℕ, (σ₁ ^ k) x = (M.σ ^ k) x := by
      intro x hxa hxb k
      apply mul_swap_pow_avoid
      intro j _
      constructor
      · intro heq; exact hxa ⟨-(j : ℤ), by
          rw [← heq, ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add]; simp⟩
      · intro heq; exact hxb ⟨-(j : ℤ), by
          rw [← heq, ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add]; simp⟩
    intro x y
    constructor
    · intro hxy
      by_cases hx : M.σ.SameCycle d x ∨ M.σ.SameCycle (M.α d) x
      · by_cases hy : M.σ.SameCycle d y ∨ M.σ.SameCycle (M.α d) y
        · exact Or.inr ⟨hx, hy⟩
        · push Not at hy
          obtain ⟨k, hk⟩ := (sameCycle_iff_exists_pow σ₁ y x).mp hxy.symm
          rw [h_out_pow y hy.1 hy.2 k] at hk
          have hpy : M.σ.SameCycle y x := (sameCycle_iff_exists_pow M.σ y x).mpr ⟨k, hk⟩
          rcases hx with hxa | hxb
          · exact (hy.1 (hxa.trans hpy.symm)).elim
          · exact (hy.2 (hxb.trans hpy.symm)).elim
      · push Not at hx
        obtain ⟨k, hk⟩ := (sameCycle_iff_exists_pow σ₁ x y).mp hxy
        rw [h_out_pow x hx.1 hx.2 k] at hk
        exact Or.inl ((sameCycle_iff_exists_pow M.σ x y).mpr ⟨k, hk⟩)
    · rintro (hxy | ⟨hx, hy⟩)
      · by_cases hxa : M.σ.SameCycle d x
        · exact (h_orb_a x hxa).symm.trans (h_orb_a y (hxa.trans hxy))
        · by_cases hxb : M.σ.SameCycle (M.α d) x
          · exact (h_orb_b x hxb).symm.trans (h_orb_b y (hxb.trans hxy))
          · obtain ⟨k, hk⟩ := (sameCycle_iff_exists_pow M.σ x y).mp hxy
            exact (sameCycle_iff_exists_pow σ₁ x y).mpr ⟨k, (h_out_pow x hxa hxb k).trans hk⟩
      · exact (hx.elim (h_orb_a x) (h_orb_b x)).symm.trans (hy.elim (h_orb_a y) (h_orb_b y))
  exact hswap_iff a.1 b.1

lemma contractEdge_properties (d : D) (hconn : M.IsConnected) (hne : M.src d ≠ M.dst d)
    (hcard : 4 ≤ Fintype.card D) :
    (M.contractEdge d).IsConnected ∧
    (M.contractEdge d).V + 1 = M.V ∧
    (M.contractEdge d).F = M.F ∧
    (M.contractEdge d).E + 1 = M.E ∧
    ∃ (q : M.Vert → (M.contractEdge d).Vert),
      Function.Surjective q ∧
      (∀ x : {x : D // x ≠ d ∧ x ≠ M.α d}, q (M.src x.1) = (M.contractEdge d).src x) ∧
      (∀ u v : M.Vert, q u = q v ↔ u = v ∨ (u = M.src d ∧ v = M.dst d) ∨ (u = M.dst d ∧ v = M.src d)) := by
  have hE := M.contractEdge_E d
  have hnot_iso := M.contractEdge_not_isolated d hconn hne hcard
  let σ₁ := M.σ * Equiv.swap d (M.α d)
  let σ₂ := skipElem σ₁ d
  have hnot_same : ¬ M.σ.SameCycle d (M.α d) := fun h => hne ((toOrbit_eq_iff M.σ _ _).mpr h)
  have hV1 : numCycles σ₁ + 1 = M.V := numCycles_mul_swap_of_not_sameCycle M.σ hnot_same
  have hσ1_d : σ₁ d ≠ d := by
    intro h; have : M.σ (M.α d) = d := by simpa [σ₁] using h
    exact hnot_same (Equiv.Perm.SameCycle.symm ⟨1, by simpa using this⟩)
  have hσ2_αd : skipElem σ₁ d ⟨M.α d, M.α_ne d⟩ ≠ ⟨M.α d, M.α_ne d⟩ := by
    intro h
    have hval := congrArg Subtype.val h
    rw [skipElem_val] at hval
    split_ifs at hval with hif
    · exact hnot_iso ⟨by simpa [σ₁] using hval, by simpa [σ₁] using hif⟩
    · exact hnot_same ⟨1, by simpa [σ₁] using hval⟩
  have hV_eq : (M.contractEdge d).V = numCycles σ₁ :=
    numCycles_skipTwo_of_ne σ₁ d (M.α d) (M.α_ne d) hσ1_d hσ2_αd
  have hV : (M.contractEdge d).V + 1 = M.V := by omega
  -- Faces count: M.φ skips d and α d, neither is a fixed point or 2-cycle of M.φ!
  have hφd_ne_d : M.φ d ≠ d := by
    intro h; apply hne
    have : M.src (M.σ (M.α d)) = M.src d := congrArg M.src h
    rw [M.src_σ] at this
    exact this.symm
  have hφ2_αd : skipElem M.φ d ⟨M.α d, M.α_ne d⟩ ≠ ⟨M.α d, M.α_ne d⟩ := by
    intro h
    have hval := congrArg Subtype.val h
    rw [skipElem_val] at hval
    split_ifs at hval with hif
    · exact hnot_iso ⟨by simpa [φ] using hval, by simpa [φ, M.α_sq] using hif⟩
    · exact hnot_same ⟨1, by simpa [φ, M.α_sq] using hval⟩
  have hF : (M.contractEdge d).F = M.F := by
    change numCycles (M.contractEdge d).φ = numCycles M.φ
    rw [M.contractEdge_φ_eq d]
    exact numCycles_skipTwo_of_ne M.φ d (M.α d) (M.α_ne d) hφd_ne_d hφ2_αd
  -- Construct witness dart w0 ∈ {x // x ≠ d ∧ x ≠ α d} in the merged orbit of d and α d.
  have hw0_ex : ∃ w : {x : D // x ≠ d ∧ x ≠ M.α d}, M.src w.1 = M.src d ∨ M.src w.1 = M.dst d := by
    by_cases h1 : M.σ d ≠ d
    · refine ⟨⟨M.σ d, h1, fun h => hnot_same ⟨1, by simpa using h⟩⟩, Or.inl (M.src_σ d)⟩
    · push Not at h1
      have h2 : M.σ (M.α d) ≠ M.α d := fun h => hnot_iso ⟨h, h1⟩
      refine ⟨⟨M.σ (M.α d), fun h => hnot_same (Equiv.Perm.SameCycle.symm ⟨1, by simpa using h⟩), h2⟩,
        Or.inr (M.src_σ (M.α d))⟩
  obtain ⟨w₀, hw₀⟩ := hw0_ex
  let q : M.Vert → (M.contractEdge d).Vert := fun u =>
    if u = M.src d ∨ u = M.dst d then (M.contractEdge d).src w₀
    else
      Quotient.liftOn u (fun x =>
        if h : x ≠ d ∧ x ≠ M.α d then (M.contractEdge d).src ⟨x, h⟩ else (M.contractEdge d).src w₀)
        (fun x y hxy => by
          split_ifs with hx hy hy
          · exact (toOrbit_eq_iff _ _ _).mpr ((M.contractEdge_sameCycle_iff d hne _ _).mpr (Or.inl hxy))
          · push Not at hy
            have h1 : M.σ.SameCycle d x ∨ M.σ.SameCycle (M.α d) x := by
              rcases (by tauto : y = d ∨ y = M.α d) with rfl | rfl
              · exact Or.inl hxy.symm
              · exact Or.inr hxy.symm
            have h2 : M.σ.SameCycle d w₀.1 ∨ M.σ.SameCycle (M.α d) w₀.1 := by
              rcases hw₀ with h | h
              · exact Or.inl ((toOrbit_eq_iff M.σ _ _).mp h.symm)
              · exact Or.inr ((toOrbit_eq_iff M.σ _ _).mp h.symm)
            exact (toOrbit_eq_iff _ _ _).mpr ((M.contractEdge_sameCycle_iff d hne _ _).mpr (Or.inr ⟨h1, h2⟩))
          · push Not at hx
            have h1 : M.σ.SameCycle d y ∨ M.σ.SameCycle (M.α d) y := by
              rcases (by tauto : x = d ∨ x = M.α d) with rfl | rfl
              · exact Or.inl hxy
              · exact Or.inr hxy
            have h2 : M.σ.SameCycle d w₀.1 ∨ M.σ.SameCycle (M.α d) w₀.1 := by
              rcases hw₀ with h | h
              · exact Or.inl ((toOrbit_eq_iff M.σ _ _).mp h.symm)
              · exact Or.inr ((toOrbit_eq_iff M.σ _ _).mp h.symm)
            exact (toOrbit_eq_iff _ _ _).mpr ((M.contractEdge_sameCycle_iff d hne _ _).mpr (Or.inr ⟨h2, h1⟩))
          · rfl)
  have hq_src : ∀ x : {x : D // x ≠ d ∧ x ≠ M.α d}, q (M.src x.1) = (M.contractEdge d).src x := by
    intro x
    dsimp [q]
    split_ifs with h
    · apply (toOrbit_eq_iff _ _ _).mpr
      rw [M.contractEdge_sameCycle_iff d hne]
      right
      constructor
      · rcases hw₀ with h' | h'
        · exact Or.inl ((toOrbit_eq_iff M.σ _ _).mp h'.symm)
        · exact Or.inr ((toOrbit_eq_iff M.σ _ _).mp h'.symm)
      · rcases h with h' | h'
        · exact Or.inl ((toOrbit_eq_iff M.σ _ _).mp h'.symm)
        · exact Or.inr ((toOrbit_eq_iff M.σ _ _).mp h'.symm)
    · change (if h : x.1 ≠ d ∧ x.1 ≠ M.α d then (M.contractEdge d).src ⟨x.1, h⟩
        else (M.contractEdge d).src w₀) = (M.contractEdge d).src x
      simp [x.2]
  have hq_surj : Function.Surjective q := by
    intro v
    induction v using Quotient.ind with
    | _ x => exact ⟨M.src x.1, hq_src x⟩
  have hq_eq : ∀ u v : M.Vert,
      q u = q v ↔ u = v ∨ (u = M.src d ∧ v = M.dst d) ∨ (u = M.dst d ∧ v = M.src d) := by
    intro u v
    induction u using Quotient.ind with
    | _ x =>
      induction v using Quotient.ind with
      | _ y =>
        change q (M.src x) = q (M.src y) ↔
          M.src x = M.src y ∨ (M.src x = M.src d ∧ M.src y = M.dst d) ∨ (M.src x = M.dst d ∧ M.src y = M.src d)
        have hq_merged : ∀ z : D, M.src z = M.src d ∨ M.src z = M.dst d →
            q (M.src z) = (M.contractEdge d).src w₀ := fun z hz => by simp [q, hz]
        by_cases hx : M.src x = M.src d ∨ M.src x = M.dst d
        · by_cases hy : M.src y = M.src d ∨ M.src y = M.dst d
          · rw [hq_merged x hx, hq_merged y hy]
            constructor
            · intro _; rcases hx with h1 | h1 <;> rcases hy with h2 | h2
              · exact Or.inl (h1.trans h2.symm)
              · exact Or.inr (Or.inl ⟨h1, h2⟩)
              · exact Or.inr (Or.inr ⟨h1, h2⟩)
              · exact Or.inl (h1.trans h2.symm)
            · intro _; rfl
          · push Not at hy
            have hy_ne : y ≠ d ∧ y ≠ M.α d :=
              ⟨fun h => hy.1 (by subst h; rfl), fun h => hy.2 (by subst h; rfl)⟩
            rw [hq_merged x hx, hq_src ⟨y, hy_ne⟩]
            constructor
            · intro heq
              have hsc := (M.contractEdge_sameCycle_iff d hne w₀ ⟨y, hy_ne⟩).mp
                ((toOrbit_eq_iff _ _ _).mp heq)
              rcases hsc with h1 | ⟨_, h2 | h2⟩
              · rcases hw₀ with h' | h'
                · exact (hy.1 ((toOrbit_eq_iff M.σ _ _).mpr h1.symm |>.trans h')).elim
                · exact (hy.2 ((toOrbit_eq_iff M.σ _ _).mpr h1.symm |>.trans h')).elim
              · exact (hy.1 ((toOrbit_eq_iff M.σ _ _).mpr h2.symm)).elim
              · exact (hy.2 ((toOrbit_eq_iff M.σ _ _).mpr h2.symm)).elim
            · rintro (h | ⟨_, h2⟩ | ⟨_, h2⟩)
              · rcases hx with h1 | h1
                · exact (hy.1 (h.symm.trans h1)).elim
                · exact (hy.2 (h.symm.trans h1)).elim
              · exact (hy.2 h2).elim
              · exact (hy.1 h2).elim
        · push Not at hx
          have hx_ne : x ≠ d ∧ x ≠ M.α d :=
            ⟨fun h => hx.1 (by subst h; rfl), fun h => hx.2 (by subst h; rfl)⟩
          by_cases hy : M.src y = M.src d ∨ M.src y = M.dst d
          · rw [hq_src ⟨x, hx_ne⟩, hq_merged y hy]
            constructor
            · intro heq
              have hsc := (M.contractEdge_sameCycle_iff d hne ⟨x, hx_ne⟩ w₀).mp
                ((toOrbit_eq_iff _ _ _).mp heq)
              rcases hsc with h1 | ⟨h2 | h2, _⟩
              · rcases hw₀ with h' | h'
                · exact (hx.1 ((toOrbit_eq_iff M.σ _ _).mpr h1 |>.trans h')).elim
                · exact (hx.2 ((toOrbit_eq_iff M.σ _ _).mpr h1 |>.trans h')).elim
              · exact (hx.1 ((toOrbit_eq_iff M.σ _ _).mpr h2.symm)).elim
              · exact (hx.2 ((toOrbit_eq_iff M.σ _ _).mpr h2.symm)).elim
            · rintro (h | ⟨h1, _⟩ | ⟨h1, _⟩)
              · rcases hy with h2 | h2
                · exact (hx.1 (h.trans h2)).elim
                · exact (hx.2 (h.trans h2)).elim
              · exact (hx.1 h1).elim
              · exact (hx.2 h1).elim
          · push Not at hy
            have hy_ne : y ≠ d ∧ y ≠ M.α d :=
              ⟨fun h => hy.1 (by subst h; rfl), fun h => hy.2 (by subst h; rfl)⟩
            rw [hq_src ⟨x, hx_ne⟩, hq_src ⟨y, hy_ne⟩]
            constructor
            · intro heq
              have hsc := (M.contractEdge_sameCycle_iff d hne ⟨x, hx_ne⟩ ⟨y, hy_ne⟩).mp
                ((toOrbit_eq_iff _ _ _).mp heq)
              rcases hsc with h1 | ⟨h2 | h2, _⟩
              · exact Or.inl ((toOrbit_eq_iff M.σ _ _).mpr h1)
              · exact (hx.1 ((toOrbit_eq_iff M.σ _ _).mpr h2.symm)).elim
              · exact (hx.2 ((toOrbit_eq_iff M.σ _ _).mpr h2.symm)).elim
            · rintro (h | ⟨h1, _⟩ | ⟨h1, _⟩)
              · exact (toOrbit_eq_iff _ _ _).mpr ((M.contractEdge_sameCycle_iff d hne _ _).mpr
                  (Or.inl ((toOrbit_eq_iff M.σ _ _).mp h)))
              · exact (hx.1 h1).elim
              · exact (hx.2 h1).elim
  -- Connectedness of M.contractEdge d
  have hconn' : (M.contractEdge d).IsConnected := by
    have : Nonempty (M.contractEdge d).Vert := ⟨(M.contractEdge d).src w₀⟩
    refine ⟨⟨w₀⟩, ⟨?_⟩⟩
    intro u' v'
    obtain ⟨u, rfl⟩ := hq_surj u'
    obtain ⟨v, rfl⟩ := hq_surj v'
    obtain ⟨w⟩ := hconn.2 u v
    induction w with
    | nil => exact .rfl
    | @cons a b _ hadj _ ih =>
      have hab : (M.contractEdge d).graph.Reachable (q a) (q b) := by
        by_cases hqa : q a = q b
        · rw [hqa]
        · rcases hadj with ⟨_, x, hxa, hxb⟩
          have hx_ne : x ≠ d ∧ x ≠ M.α d := by
            constructor
            · rintro rfl; exact hqa ((hq_eq a b).mpr (Or.inr (Or.inl ⟨hxa.symm, hxb.symm⟩)))
            · rintro rfl; exact hqa ((hq_eq a b).mpr (Or.inr (Or.inr ⟨by simpa [dst] using hxa.symm,
                by simpa [dst, M.α_sq] using hxb.symm⟩)))
          have ha' : (M.contractEdge d).src ⟨x, hx_ne⟩ = q a := (hq_src ⟨x, hx_ne⟩).symm.trans (congrArg q hxa)
          have hb' : (M.contractEdge d).dst ⟨x, hx_ne⟩ = q b := by
            have hα : (M.contractEdge d).α ⟨x, hx_ne⟩ = ⟨M.α x,
                ⟨fun h => hx_ne.2 (M.α.injective (h.trans (M.α_sq d).symm)),
                 fun h => hx_ne.1 (M.α.injective h)⟩⟩ := rfl
            change (M.contractEdge d).src ((M.contractEdge d).α ⟨x, hx_ne⟩) = q b
            rw [hα, ← hq_src]
            exact congrArg q hxb
          exact SimpleGraph.Adj.reachable ⟨hqa, ⟨x, hx_ne⟩, ha', hb'⟩
      exact hab.trans ih
  exact ⟨hconn', hV, hF, hE, q, hq_surj, hq_src, hq_eq⟩

-- Euler upper bound: EVERY connected dart map satisfies V + F <= E + 2!
theorem euler_le_two (hconn : M.IsConnected) : M.V + M.F ≤ M.E + 2 := by
  generalize hn : M.V = n
  induction n using Nat.strong_induction_on generalizing D with
  | h n ih =>
    by_cases hn1 : n ≤ 1
    · have h1 : 2 * M.F ≤ 2 * M.V + (Finset.univ.filter fun d => M.α d ≠ d).card :=
        numCycles_mul_involution_le M.σ M.α M.α_sq
      have hfilt : (Finset.univ.filter fun d => M.α d ≠ d).card = Fintype.card D := by
        rw [Finset.filter_true_of_mem (fun d _ => M.α_ne d), Finset.card_univ]
      have h2E := M.two_mul_E
      rw [hfilt] at h1
      omega
    · have h2V : 2 ≤ M.V := by omega
      -- Since M.V >= 2 and M is connected, there exists a non-loop dart d.
      obtain ⟨d₀⟩ := hconn.1
      have hex_other : ∃ v : M.Vert, v ≠ M.src d₀ := by
        by_contra hall
        push Not at hall
        have hle1 : M.V ≤ 1 := by
          dsimp [V, numCycles]
          have : Fintype.card M.Vert ≤ Fintype.card ({M.src d₀} : Set M.Vert) :=
            Fintype.card_le_of_injective (fun v => ⟨v, hall v⟩) (fun a b h => congrArg Subtype.val h)
          simpa using this
        omega
      obtain ⟨v, hv⟩ := hex_other
      obtain ⟨w⟩ := hconn.2 (M.src d₀) v
      have hex_adj : ∃ d : D, M.src d ≠ M.dst d := by
        cases w with
        | nil => exact (hv rfl).elim
        | @cons _ b _ hadj _ =>
          rcases hadj with ⟨hne, d, h1, h2⟩
          exact ⟨d, by rw [h1, h2]; exact hne⟩
      obtain ⟨d, hne⟩ := hex_adj
      have h2E := M.two_mul_E
      have hcard_ge2 : 2 ≤ Fintype.card D := by
        have : ({d, M.α d} : Finset D).card = 2 := by
          rw [Finset.card_insert_of_notMem (by simp [(M.α_ne d).symm]), Finset.card_singleton]
        rw [← this]; exact Finset.card_le_univ _
      by_cases hcard4 : 4 ≤ Fintype.card D
      · obtain ⟨hconn', hV', hF', hE', _⟩ := M.contractEdge_properties d hconn hne hcard4
        have hih := ih (M.contractEdge d).V (by omega) (M.contractEdge d) hconn' rfl
        omega
      · -- card D = 2, so E = 1, V = 2, F <= 2, in fact D = {d, α d}, φ d = α d, F = 1!
        have hcard2 : Fintype.card D = 2 := by omega
        have hE1 : M.E = 1 := by omega
        have hall2 : ∀ x : D, x = d ∨ x = M.α d := by
          intro x
          by_contra hx
          push Not at hx
          have h3 : ({d, M.α d, x} : Finset D).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hx.2.symm]
            · simp [(M.α_ne d).symm, hx.1.symm]
          have := Finset.card_le_univ ({d, M.α d, x} : Finset D)
          omega
        have hσ_fix : M.σ d = d := by
          rcases hall2 (M.σ d) with h | h
          · exact h
          · exact (hne ((M.src_σ d).symm.trans (congrArg M.src h))).elim
        have hσα_fix : M.σ (M.α d) = M.α d := by
          rcases hall2 (M.σ (M.α d)) with h | h
          · exact (hne ((congrArg M.src h).symm.trans (M.src_σ (M.α d)))).elim
          · exact h
        have hφ_swap : M.φ d = M.α d := by simp [φ, hσα_fix]
        have hF1 : M.F ≤ 1 := by
          have hallF : ∀ f : M.Face, f = M.face d := by
            intro f
            induction f using Quotient.ind with
            | _ x =>
              rcases hall2 x with rfl | rfl
              · rfl
              · rw [← hφ_swap]; exact M.face_φ d
          have : Fintype.card M.Face ≤ Fintype.card ({M.face d} : Set M.Face) :=
            Fintype.card_le_of_injective (fun f => ⟨f, hallF f⟩) (fun a b h => congrArg Subtype.val h)
          rw [F, numCycles_eq_card]; simpa using this
        have hV2 : M.V ≤ 2 := by
          rw [V, numCycles_eq_card]
          have : Fintype.card M.Vert ≤ Fintype.card D :=
            Fintype.card_le_of_surjective M.src (fun v => by induction v using Quotient.ind with | _ x => exact ⟨x, rfl⟩)
          dsimp only [Vert] at this
          omega
        omega

-- Deleting an edge {d, α d} (preserving connectivity when non-bridge).
def deleteEdge (d : D) : DartMap {x : D // x ≠ d ∧ x ≠ M.α d} where
  α :=
    { toFun := fun x => ⟨M.α x.1,
        ⟨fun h => x.2.2 (M.α.injective (h.trans (M.α_sq d).symm)),
         fun h => x.2.1 (M.α.injective h)⟩⟩
      invFun := fun x => ⟨M.α x.1,
        ⟨fun h => x.2.2 (M.α.injective (h.trans (M.α_sq d).symm)),
         fun h => x.2.1 (M.α.injective h)⟩⟩
      left_inv := fun x => Subtype.ext (M.α_sq x.1)
      right_inv := fun x => Subtype.ext (M.α_sq x.1) }
  σ := skipTwo M.σ d (M.α d) (M.α_ne d)
  α_sq := fun x => Subtype.ext (M.α_sq x.1)
  α_ne := fun x h => M.α_ne x.1 (congrArg Subtype.val h)

lemma deleteEdge_E (d : D) : (M.deleteEdge d).E + 1 = M.E := by
  have h1 := M.two_mul_E
  have h2 := (M.deleteEdge d).two_mul_E
  have h3 := M.contractEdge_card d
  omega

omit [Fintype D] in
lemma deleteEdge_φ_eq (d : D) :
    (M.deleteEdge d).φ = skipTwo (M.φ * Equiv.swap d (M.α d)) d (M.α d) (M.α_ne d) := by
  ext ⟨x, hxd, hxαd⟩
  have hφ1_x : (M.φ * Equiv.swap d (M.α d)) x = M.σ (M.α x) := by
    simp [φ, Equiv.swap_apply_of_ne_of_ne hxd hxαd]
  have hφ1_d : (M.φ * Equiv.swap d (M.α d)) d = M.σ d := by simp [φ, M.α_sq]
  have hφ1_αd : (M.φ * Equiv.swap d (M.α d)) (M.α d) = M.σ (M.α d) := by simp [φ]
  change ((skipTwo M.σ d (M.α d) (M.α_ne d)) ((M.deleteEdge d).α ⟨x, hxd, hxαd⟩)).1 =
    (skipTwo (M.φ * Equiv.swap d (M.α d)) d (M.α d) (M.α_ne d) ⟨x, hxd, hxαd⟩).1
  rw [skipTwo_val, skipTwo_val]
  simp only [hφ1_x, hφ1_d, hφ1_αd]
  rfl

lemma deleteEdge_sameCycle_σ (d : D) (a b : {x : D // x ≠ d ∧ x ≠ M.α d}) :
    (M.deleteEdge d).σ.SameCycle a b ↔ M.σ.SameCycle a.1 b.1 :=
  skipTwo_sameCycle_iff M.σ d (M.α d) (M.α_ne d) a b

-- Deleting a redundant edge (self-loop or parallel edge) preserves genus 0, vertices, and underlying simple graph!
lemma deleteEdge_redundant (d : D) (hg0 : M.IsGenusZero)
    (hkeep : M.src d = M.dst d ∨ ∃ e : D, e ≠ d ∧ e ≠ M.α d ∧ M.src e = M.src d ∧ M.dst e = M.dst d)
    (hV2 : 2 ≤ M.V) :
    (M.deleteEdge d).IsGenusZero ∧
    ∃ (ι : (M.deleteEdge d).Vert ≃ M.Vert),
      (∀ x : {x : D // x ≠ d ∧ x ≠ M.α d}, ι ((M.deleteEdge d).src x) = M.src x.1) ∧
      (∀ u v : (M.deleteEdge d).Vert, (M.deleteEdge d).graph.Adj u v ↔ M.graph.Adj (ι u) (ι v)) := by
  have hE := M.deleteEdge_E d
  -- Every vertex still has a surviving dart in D \ {d, α d}!
  have hsurv : ∀ u : M.Vert, ∃ x : {x : D // x ≠ d ∧ x ≠ M.α d}, M.src x.1 = u := by
    intro u
    induction u using Quotient.ind with
    | _ y =>
      by_cases hy : y ≠ d ∧ y ≠ M.α d
      · exact ⟨⟨y, hy⟩, rfl⟩
      · rcases hkeep with hloop | ⟨e, hed, heαd, hes, het⟩
        · -- Self-loop: M.src d = M.dst d. Since M.V >= 2 and M is connected, M.src d has a neighbor!
          have hex : ∃ v : M.Vert, v ≠ M.src d := by
            by_contra hall; push Not at hall
            have : M.V ≤ 1 := by
              dsimp [V, numCycles]
              have hle := Fintype.card_le_of_injective
                (fun v : M.Vert => (⟨v, hall v⟩ : ({M.src d} : Set M.Vert)))
                (fun a b h => congrArg Subtype.val h)
              simpa using hle
            omega
          obtain ⟨v, hv⟩ := hex
          obtain ⟨w⟩ := hg0.1.2 (M.src d) v
          have hex_e : ∃ e : D, M.src e = M.src d ∧ M.dst e ≠ M.src d := by
            cases w with
            | nil => exact (hv rfl).elim
            | @cons _ b _ hadj _ =>
              rcases hadj with ⟨hne, e, he1, he2⟩
              exact ⟨e, he1, he2.symm ▸ hne.symm⟩
          obtain ⟨e, hes, het⟩ := hex_e
          have hed : e ≠ d := fun h => het (by subst h; exact hloop.symm)
          have heαd : e ≠ M.α d := fun h => het (by subst h; simp [dst, M.α_sq])
          refine ⟨⟨e, hed, heαd⟩, ?_⟩
          rcases (by tauto : y = d ∨ y = M.α d) with rfl | rfl
          · exact hes
          · exact hes.trans hloop
        · rcases (by tauto : y = d ∨ y = M.α d) with rfl | rfl
          · exact ⟨⟨e, hed, heαd⟩, hes⟩
          · refine ⟨⟨M.α e, fun h => heαd (M.α.injective (h.trans (M.α_sq d).symm)),
              fun h => hed (M.α.injective h)⟩, het⟩
  -- Build bijection ι : (M.deleteEdge d).Vert ≃ M.Vert
  let f : (M.deleteEdge d).Vert → M.Vert := fun u =>
    Quotient.liftOn u (fun x => M.src x.1) (fun a b hab =>
      (toOrbit_eq_iff M.σ a.1 b.1).mpr ((M.deleteEdge_sameCycle_σ d a b).mp hab))
  have hf_bij : Function.Bijective f := by
    constructor
    · intro u v h
      induction u using Quotient.ind with
      | _ a =>
        induction v using Quotient.ind with
        | _ b =>
          exact (toOrbit_eq_iff _ a b).mpr
            ((M.deleteEdge_sameCycle_σ d a b).mpr ((toOrbit_eq_iff M.σ a.1 b.1).mp h))
    · intro u
      obtain ⟨x, hx⟩ := hsurv u
      exact ⟨(M.deleteEdge d).src x, hx⟩
  let ι : (M.deleteEdge d).Vert ≃ M.Vert := Equiv.ofBijective f hf_bij
  have hι_src : ∀ x : {x : D // x ≠ d ∧ x ≠ M.α d}, ι ((M.deleteEdge d).src x) = M.src x.1 := fun _ => rfl
  have hι_adj : ∀ u v : (M.deleteEdge d).Vert, (M.deleteEdge d).graph.Adj u v ↔ M.graph.Adj (ι u) (ι v) := by
    intro u v
    constructor
    · rintro ⟨hne, x, rfl, rfl⟩
      exact ⟨fun h => hne (ι.injective h), x.1, rfl, rfl⟩
    · rintro ⟨hne, x, h1, h2⟩
      refine ⟨fun h => hne (congrArg ι h), ?_⟩
      by_cases hx : x ≠ d ∧ x ≠ M.α d
      · refine ⟨⟨x, hx⟩, ι.injective (by simpa [hι_src] using h1),
          ι.injective ?_⟩
        change M.src (M.α x) = ι v
        exact h2
      · rcases hkeep with hloop | ⟨e, hed, heαd, hes, het⟩
        · exfalso
          rcases (by tauto : x = d ∨ x = M.α d) with rfl | rfl
          · exact hne (h1.symm.trans (hloop.trans h2))
          · have h2' : M.src d = ι v := by simpa [dst, M.α_sq] using h2
            exact hne (h1.symm.trans (hloop.symm.trans h2'))
        · rcases (by tauto : x = d ∨ x = M.α d) with rfl | rfl
          · refine ⟨⟨e, hed, heαd⟩, ι.injective (by simpa [hι_src] using hes.trans h1),
              ι.injective ?_⟩
            change M.src (M.α e) = ι v
            exact het.trans h2
          · refine ⟨⟨M.α e, fun h => heαd (M.α.injective (h.trans (M.α_sq d).symm)),
              fun h => hed (M.α.injective h)⟩, ?_, ?_⟩
            · exact ι.injective (by change M.src (M.α e) = ι u; exact het.trans h1)
            · apply ι.injective
              change M.src (M.α (M.α e)) = ι v
              rw [M.α_sq]
              exact hes.trans (by simpa [dst, M.α_sq] using h2)
  have hV_eq : (M.deleteEdge d).V = M.V := by
    dsimp only [V]; rw [numCycles_eq_card, numCycles_eq_card]; exact Fintype.card_congr ι
  have hne_D : Nonempty {x : D // x ≠ d ∧ x ≠ M.α d} := by
    obtain ⟨d₀⟩ := hg0.1.1
    obtain ⟨x, _⟩ := hsurv (M.src d₀)
    exact ⟨x⟩
  have hconn' : (M.deleteEdge d).IsConnected := by
    refine ⟨hne_D, ?_⟩
    let iso : (M.deleteEdge d).graph ≃g M.graph := ⟨ι, fun {a b} => (hι_adj a b).symm⟩
    exact iso.connected_iff.mpr hg0.1.2
  -- Now prove F' = F - 1 using deleteEdge_φ_eq + euler_le_two!
  have hle2 := (M.deleteEdge d).euler_le_two hconn'
  let φ₁ := M.φ * Equiv.swap d (M.α d)
  have hσd_ne : M.σ d ≠ d := by
    intro h
    obtain ⟨⟨x, hxd, _⟩, hx⟩ := hsurv (M.src d)
    exact hxd (fix_orbit_unique M.σ h ((toOrbit_eq_iff M.σ d x).mp hx.symm))
  have hσαd_ne : M.σ (M.α d) ≠ M.α d := by
    intro h
    obtain ⟨⟨x, _, hxαd⟩, hx⟩ := hsurv (M.dst d)
    exact hxαd (fix_orbit_unique M.σ h ((toOrbit_eq_iff M.σ (M.α d) x).mp hx.symm))
  have hφ1_d : φ₁ d ≠ d := by simpa [φ₁, φ, M.α_sq] using hσd_ne
  have hφ2_αd : skipElem φ₁ d ⟨M.α d, M.α_ne d⟩ ≠ ⟨M.α d, M.α_ne d⟩ := by
    intro h
    have hval := congrArg Subtype.val h
    rw [skipElem_val] at hval
    split_ifs at hval with hif
    · have h1 : M.σ (M.α d) = d := by simpa [φ₁, φ] using hif
      have h2 : M.σ d = M.α d := by simpa [φ₁, φ, M.α_sq] using hval
      obtain ⟨⟨x, hxd, hxαd⟩, hx⟩ := hsurv (M.src d)
      obtain ⟨k, hk⟩ := (sameCycle_iff_exists_pow M.σ d x).mp ((toOrbit_eq_iff M.σ d x).mp hx.symm)
      have h2orb : ∀ n : ℕ, (M.σ ^ n) d = d ∨ (M.σ ^ n) d = M.α d := by
        intro n; induction n with
        | zero => exact Or.inl rfl
        | succ n ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          rcases ih with h' | h'
          · rw [h', h2]; exact Or.inr rfl
          · rw [h', h1]; exact Or.inl rfl
      rcases h2orb k with h' | h'
      · exact hxd (hk.symm.trans h')
      · exact hxαd (hk.symm.trans h')
    · exact hσαd_ne (by simpa [φ₁, φ] using hval)
  have hF_eq_φ1 : (M.deleteEdge d).F = numCycles φ₁ := by
    change numCycles (M.deleteEdge d).φ = numCycles φ₁
    rw [M.deleteEdge_φ_eq d]
    exact numCycles_skipTwo_of_ne φ₁ d (M.α d) (M.α_ne d) hφ1_d hφ2_αd
  have hF_eq : (M.deleteEdge d).F + 1 = M.F := by
    have hg0_eq := hg0.2
    dsimp only [φ₁] at hF_eq_φ1
    dsimp only [F] at hF_eq_φ1 hg0_eq hle2 ⊢
    by_cases hsame : M.φ.SameCycle d (M.α d)
    · have hinc := numCycles_mul_swap_of_sameCycle M.φ (M.α_ne d).symm hsame
      omega
    · have hdec := numCycles_mul_swap_of_not_sameCycle M.φ hsame
      omega
  have hg0' : (M.deleteEdge d).IsGenusZero := by
    refine ⟨hconn', ?_⟩
    have := hg0.2
    omega
  exact ⟨hg0', ι, hι_src, hι_adj⟩

-- Adding a new leaf vertex (attached at corner before d in M.σ).
-- D' = Option (Option D):
--   none       = dart from new leaf vertex w to M.src d
--   some none  = dart from M.src d to new leaf vertex w (inserted right before d in σ!)
--   some (some x) = old dart x
def addLeaf (d : D) : DartMap (Option (Option D)) where
  α :=
    { toFun
        | none => some none
        | some none => none
        | some (some x) => some (some (M.α x))
      invFun
        | none => some none
        | some none => none
        | some (some x) => some (some (M.α x))
      left_inv o := by rcases o with _ | (_ | x) <;> simp [M.α_sq]
      right_inv o := by rcases o with _ | (_ | x) <;> simp [M.α_sq] }
  σ := extendFix (insertBefore M.σ d)
  α_sq o := by rcases o with _ | (_ | x) <;> simp [M.α_sq]
  α_ne o := by
    rcases o with _ | (_ | x)
    · simp
    · simp
    · simp [M.α_ne x]

-- Adding a chord between corner before d1 and corner before d2 (same face, d1 ≠ d2).
-- D' = Option (Option D):
--   none       = dart inserted right before d2 (at src d2 -> src d1)
--   some none  = dart inserted right before d1 (at src d1 -> src d2)
--   some (some x) = old dart x
def addChord (d₁ d₂ : D) : DartMap (Option (Option D)) where
  α :=
    { toFun
        | none => some none
        | some none => none
        | some (some x) => some (some (M.α x))
      invFun
        | none => some none
        | some none => none
        | some (some x) => some (some (M.α x))
      left_inv o := by rcases o with _ | (_ | x) <;> simp [M.α_sq]
      right_inv o := by rcases o with _ | (_ | x) <;> simp [M.α_sq] }
  σ := insertBefore (insertBefore M.σ d₁) (some d₂)
  α_sq o := by rcases o with _ | (_ | x) <;> simp [M.α_sq]
  α_ne o := by
    rcases o with _ | (_ | x)
    · simp
    · simp
    · simp [M.α_ne x]

end
end DartMap

-- ============================================================================
-- Section 3B: Explicit Genus-0 Dart Map for the Rectangular Grid (n, m >= 1)
-- ============================================================================

namespace GridDartMap
noncomputable section
open scoped Classical

abbrev GridEdge (n m : ℕ) : Type := (Fin n × Fin (m + 1)) ⊕ (Fin (n + 1) × Fin m)
abbrev GridDart (n m : ℕ) : Type := Bool × GridEdge n m

-- Direction convention (CW): East = 0, South = 1, West = 2, North = 3.
-- (false, inl (i, j)) = East  from (i, j) to (i+1, j)
-- (true,  inl (i, j)) = West  from (i+1, j) to (i, j)
-- (false, inr (i, j)) = North from (i, j) to (i, j+1)
-- (true,  inr (i, j)) = South from (i, j+1) to (i, j)

def gridSrc {n m : ℕ} : GridDart n m → Fin (n + 1) × Fin (m + 1)
  | (false, .inl (i, j)) => (i.castSucc, j)
  | (true,  .inl (i, j)) => (i.succ, j)
  | (false, .inr (i, j)) => (i, j.castSucc)
  | (true,  .inr (i, j)) => (i, j.succ)

def gridDir {n m : ℕ} : GridDart n m → Fin 4
  | (false, .inl _) => 0 -- East
  | (true,  .inr _) => 1 -- South
  | (true,  .inl _) => 2 -- West
  | (false, .inr _) => 3 -- North

def gridValidDir {n m : ℕ} (p : Fin (n + 1) × Fin (m + 1)) (dir : Fin 4) : Prop :=
  match dir.val with
  | 0 => p.1.val < n
  | 1 => 0 < p.2.val
  | 2 => 0 < p.1.val
  | _ => p.2.val < m

def mkGridDart {n m : ℕ} (p : Fin (n + 1) × Fin (m + 1)) (dir : Fin 4)
    (h : gridValidDir p dir) : GridDart n m :=
  match dir with
  | ⟨0, _⟩ => (false, .inl (⟨p.1.val, h⟩, p.2))
  | ⟨1, _⟩ => (true,  .inr (p.1, ⟨p.2.val - 1, by
      have hp := p.2.isLt; change 0 < p.2.val at h; omega⟩))
  | ⟨2, _⟩ => (true,  .inl (⟨p.1.val - 1, by
      have hp := p.1.isLt; change 0 < p.1.val at h; omega⟩, p.2))
  | ⟨3, _⟩ => (false, .inr (p.1, ⟨p.2.val, h⟩))

lemma gridSrc_mkGridDart {n m : ℕ} (p : Fin (n + 1) × Fin (m + 1)) (dir : Fin 4)
    (h : gridValidDir p dir) : gridSrc (mkGridDart p dir h) = p := by
  fin_cases dir <;> apply Prod.ext <;> apply Fin.ext <;>
    simp [mkGridDart, gridSrc, gridValidDir] at h ⊢ <;> omega

lemma gridDir_mkGridDart {n m : ℕ} (p : Fin (n + 1) × Fin (m + 1)) (dir : Fin 4)
    (h : gridValidDir p dir) : gridDir (mkGridDart p dir h) = dir := by
  fin_cases dir <;> rfl

lemma gridValidDir_of_dart {n m : ℕ} (d : GridDart n m) :
    gridValidDir (gridSrc d) (gridDir d) := by
  rcases d with ⟨b, ⟨i, j⟩ | ⟨i, j⟩⟩ <;> cases b <;>
    simp [gridSrc, gridDir, gridValidDir, i.isLt, j.isLt]

lemma mkGridDart_eta {n m : ℕ} (d : GridDart n m) :
    mkGridDart (gridSrc d) (gridDir d) (gridValidDir_of_dart d) = d := by
  rcases d with ⟨b, ⟨i, j⟩ | ⟨i, j⟩⟩ <;> cases b <;>
    simp [gridSrc, gridDir, mkGridDart]

lemma gridDart_ext {n m : ℕ} {d₁ d₂ : GridDart n m}
    (h1 : gridSrc d₁ = gridSrc d₂) (h2 : gridDir d₁ = gridDir d₂) : d₁ = d₂ := by
  rw [← mkGridDart_eta d₁, ← mkGridDart_eta d₂]
  congr 1

-- Next valid CW direction at p.
def nextValidDir {n m : ℕ} (p : Fin (n + 1) × Fin (m + 1)) (dir : Fin 4) : Fin 4 :=
  if gridValidDir p (dir + 1) then dir + 1
  else if gridValidDir p (dir + 2) then dir + 2
  else if gridValidDir p (dir + 3) then dir + 3
  else dir

def prevValidDir {n m : ℕ} (p : Fin (n + 1) × Fin (m + 1)) (dir : Fin 4) : Fin 4 :=
  if gridValidDir p (dir + 3) then dir + 3
  else if gridValidDir p (dir + 2) then dir + 2
  else if gridValidDir p (dir + 1) then dir + 1
  else dir

lemma nextValidDir_valid {n m : ℕ} (p : Fin (n + 1) × Fin (m + 1)) (dir : Fin 4)
    (h : gridValidDir p dir) : gridValidDir p (nextValidDir p dir) := by
  dsimp only [nextValidDir]
  split_ifs with h1 h2 h3
  · exact h1
  · exact h2
  · exact h3
  · exact h

lemma prevValidDir_valid {n m : ℕ} (p : Fin (n + 1) × Fin (m + 1)) (dir : Fin 4)
    (h : gridValidDir p dir) : gridValidDir p (prevValidDir p dir) := by
  dsimp only [prevValidDir]
  split_ifs with h1 h2 h3
  · exact h1
  · exact h2
  · exact h3
  · exact h

lemma prev_nextValidDir {n m : ℕ} (p : Fin (n + 1) × Fin (m + 1)) (dir : Fin 4)
    (h : gridValidDir p dir) : prevValidDir p (nextValidDir p dir) = dir := by
  fin_cases dir <;> simp only [nextValidDir, prevValidDir] <;>
    split_ifs <;> simp_all

lemma next_prevValidDir {n m : ℕ} (p : Fin (n + 1) × Fin (m + 1)) (dir : Fin 4)
    (h : gridValidDir p dir) : nextValidDir p (prevValidDir p dir) = dir := by
  fin_cases dir <;> simp only [nextValidDir, prevValidDir] <;>
    split_ifs <;> simp_all

def gridσ (n m : ℕ) : Equiv.Perm (GridDart n m) where
  toFun d := mkGridDart (gridSrc d) (nextValidDir (gridSrc d) (gridDir d))
    (nextValidDir_valid _ _ (gridValidDir_of_dart d))
  invFun d := mkGridDart (gridSrc d) (prevValidDir (gridSrc d) (gridDir d))
    (prevValidDir_valid _ _ (gridValidDir_of_dart d))
  left_inv d := by
    apply gridDart_ext
    · rw [gridSrc_mkGridDart, gridSrc_mkGridDart]
    · rw [gridDir_mkGridDart, gridSrc_mkGridDart, gridDir_mkGridDart]
      exact prev_nextValidDir _ _ (gridValidDir_of_dart d)
  right_inv d := by
    apply gridDart_ext
    · rw [gridSrc_mkGridDart, gridSrc_mkGridDart]
    · rw [gridDir_mkGridDart, gridSrc_mkGridDart, gridDir_mkGridDart]
      exact next_prevValidDir _ _ (gridValidDir_of_dart d)

def gridα (n m : ℕ) : Equiv.Perm (GridDart n m) where
  toFun d := (!d.1, d.2)
  invFun d := (!d.1, d.2)
  left_inv d := by rcases d with ⟨b, e⟩; cases b <;> rfl
  right_inv d := by rcases d with ⟨b, e⟩; cases b <;> rfl

def gridMap (n m : ℕ) : DartMap (GridDart n m) where
  α := gridα n m
  σ := gridσ n m
  α_sq d := by rcases d with ⟨b, e⟩; cases b <;> rfl
  α_ne d h := by rcases d with ⟨b, e⟩; cases b <;> simp [gridα] at h

lemma gridSrc_σ (n m : ℕ) (d : GridDart n m) :
    gridSrc ((gridMap n m).σ d) = gridSrc d :=
  gridSrc_mkGridDart _ _ _

lemma gridMap_sameCycle_σ_iff (n m : ℕ) (d₁ d₂ : GridDart n m) :
    (gridMap n m).σ.SameCycle d₁ d₂ ↔ gridSrc d₁ = gridSrc d₂ := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := (sameCycle_iff_exists_pow _ d₁ d₂).mp h
    suffices ∀ (r : ℕ) (d : GridDart n m), gridSrc (((gridMap n m).σ ^ r) d) = gridSrc d by
      rw [← hk, this]
    intro r; induction r with
    | zero => intro d; rfl
    | succ r ih => intro d; rw [pow_succ', Equiv.Perm.mul_apply, gridSrc_σ, ih]
  · intro hsrc
    have hstep : ∀ d : GridDart n m, gridDir ((gridMap n m).σ d) =
        nextValidDir (gridSrc d) (gridDir d) := fun d => gridDir_mkGridDart _ _ _
    have hdir_reach : ∀ (p : Fin (n + 1) × Fin (m + 1)) (a b : Fin 4),
        gridValidDir p a → gridValidDir p b →
        ∃ k : ℕ, k ≤ 4 ∧ (nextValidDir p)^[k] a = b := by
      intro p a b ha hb
      by_cases h0 : b = a
      · exact ⟨0, by omega, h0.symm⟩
      by_cases h1 : b = a + 1
      · subst h1
        exact ⟨1, by omega, by simp [nextValidDir, hb]⟩
      by_cases h2 : b = a + 2
      · subst h2
        by_cases hv1 : gridValidDir p (a + 1)
        · exact ⟨2, by omega, by
            simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
            have s1 : nextValidDir p a = a + 1 := by simp [nextValidDir, hv1]
            have e1 : a + 1 + 1 = a + 2 := by fin_cases a <;> decide
            rw [s1]; simp [nextValidDir, e1, hb]⟩
        · exact ⟨1, by omega, by simp [nextValidDir, hv1, hb]⟩
      · have h3 : b = a + 3 := by fin_cases a <;> fin_cases b <;> simp_all
        subst h3
        have e1 : a + 1 + 1 = a + 2 := by fin_cases a <;> decide
        have e2 : a + 2 + 1 = a + 3 := by fin_cases a <;> decide
        have e3 : a + 1 + 2 = a + 3 := by fin_cases a <;> decide
        by_cases hv1 : gridValidDir p (a + 1)
        · have s1 : nextValidDir p a = a + 1 := by simp [nextValidDir, hv1]
          by_cases hv2 : gridValidDir p (a + 2)
          · exact ⟨3, by omega, by
              simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
              rw [s1]
              have s2 : nextValidDir p (a + 1) = a + 2 := by simp [nextValidDir, e1, hv2]
              rw [s2]; simp [nextValidDir, e2, hb]⟩
          · exact ⟨2, by omega, by
              simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
              rw [s1]; simp [nextValidDir, e1, hv2, e3, hb]⟩
        · by_cases hv2 : gridValidDir p (a + 2)
          · exact ⟨2, by omega, by
              simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
              have s1 : nextValidDir p a = a + 2 := by simp [nextValidDir, hv1, hv2]
              rw [s1]; simp [nextValidDir, e2, hb]⟩
          · exact ⟨1, by omega, by simp [nextValidDir, hv1, hv2, hb]⟩
    obtain ⟨k, _, hk⟩ := hdir_reach (gridSrc d₁) (gridDir d₁) (gridDir d₂)
      (gridValidDir_of_dart d₁) (hsrc ▸ gridValidDir_of_dart d₂)
    have hpow_src : ∀ (r : ℕ), gridSrc (((gridMap n m).σ ^ r) d₁) = gridSrc d₁ := by
      intro r; induction r with
      | zero => rfl
      | succ r ih => rw [pow_succ', Equiv.Perm.mul_apply, gridSrc_σ, ih]
    have hpow_dir : ∀ (r : ℕ), gridDir (((gridMap n m).σ ^ r) d₁) =
        (nextValidDir (gridSrc d₁))^[r] (gridDir d₁) := by
      intro r; induction r with
      | zero => rfl
      | succ r ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, hstep, Function.iterate_succ_apply', ← ih, hpow_src]
    refine (sameCycle_iff_exists_pow _ d₁ d₂).mpr ⟨k, ?_⟩
    apply gridDart_ext
    · rw [hpow_src, hsrc]
    · rw [hpow_dir, hk]

-- Vertex bijection between (gridMap n m).Vert and Fin (n + 1) × Fin (m + 1).
def gridVertEquiv {n m : ℕ} (hn : 1 ≤ n) :
    (gridMap n m).Vert ≃ Fin (n + 1) × Fin (m + 1) :=
  Equiv.ofBijective
    (fun u => Quotient.liftOn u gridSrc (fun _ _ h => (gridMap_sameCycle_σ_iff n m _ _).mp h))
    ⟨by
      intro u v h
      induction u using Quotient.ind with
      | _ a =>
        induction v using Quotient.ind with
        | _ b =>
          exact (toOrbit_eq_iff _ a b).mpr ((gridMap_sameCycle_σ_iff n m a b).mpr h),
     by
      intro p
      by_cases hx : p.1.val < n
      · exact ⟨(gridMap n m).src (mkGridDart p 0 hx), gridSrc_mkGridDart p 0 hx⟩
      · have hx0 : 0 < p.1.val := by omega
        exact ⟨(gridMap n m).src (mkGridDart p 2 hx0), gridSrc_mkGridDart p 2 hx0⟩⟩

lemma gridVertEquiv_src {n m : ℕ} (hn : 1 ≤ n) (d : GridDart n m) :
    gridVertEquiv hn ((gridMap n m).src d) = gridSrc d := rfl

lemma gridMap_graph_iso {n m : ℕ} (hn : 1 ≤ n)
    (u v : (gridMap n m).Vert) :
    (gridMap n m).graph.Adj u v ↔
      (GridGraph n m).Adj (gridVertEquiv hn u) (gridVertEquiv hn v) := by
  constructor
  · rintro ⟨_, d, rfl, rfl⟩
    rw [gridVertEquiv_src, DartMap.dst, gridVertEquiv_src]
    rcases d with ⟨b, ⟨i, j⟩ | ⟨i, j⟩⟩ <;> cases b <;>
      simp [gridSrc, gridMap, gridα, GridGraph]
  · intro hadj
    obtain ⟨p, rfl⟩ := (gridVertEquiv hn).symm.surjective u
    obtain ⟨q, rfl⟩ := (gridVertEquiv hn).symm.surjective v
    simp only [Equiv.apply_symm_apply] at hadj
    have hne : (gridVertEquiv hn).symm p ≠ (gridVertEquiv hn).symm q :=
      fun h => hadj.ne ((gridVertEquiv hn).symm.injective h)
    refine ⟨hne, ?_⟩
    rcases hadj with ⟨h1 | h1, h2⟩ | ⟨h2 | h2, h1⟩
    · have hi : p.1.val < n := by have := q.1.isLt; omega
      refine ⟨(false, .inl (⟨p.1.val, hi⟩, p.2)), ?_, ?_⟩
      · apply (gridVertEquiv hn).injective
        rw [Equiv.apply_symm_apply, gridVertEquiv_src]; rfl
      · apply (gridVertEquiv hn).injective
        rw [Equiv.apply_symm_apply, DartMap.dst, gridVertEquiv_src]
        change ((⟨p.1.val, hi⟩ : Fin n).succ, p.2) = q
        exact Prod.ext (Fin.ext h1) h2
    · have hi : q.1.val < n := by have := p.1.isLt; omega
      refine ⟨(true, .inl (⟨q.1.val, hi⟩, q.2)), ?_, ?_⟩
      · apply (gridVertEquiv hn).injective
        rw [Equiv.apply_symm_apply, gridVertEquiv_src]
        change ((⟨q.1.val, hi⟩ : Fin n).succ, q.2) = p
        exact Prod.ext (Fin.ext h1) h2.symm
      · apply (gridVertEquiv hn).injective
        rw [Equiv.apply_symm_apply, DartMap.dst, gridVertEquiv_src]; rfl
    · have hj : p.2.val < m := by have := q.2.isLt; omega
      refine ⟨(false, .inr (p.1, ⟨p.2.val, hj⟩)), ?_, ?_⟩
      · apply (gridVertEquiv hn).injective
        rw [Equiv.apply_symm_apply, gridVertEquiv_src]; rfl
      · apply (gridVertEquiv hn).injective
        rw [Equiv.apply_symm_apply, DartMap.dst, gridVertEquiv_src]
        change (p.1, (⟨p.2.val, hj⟩ : Fin m).succ) = q
        exact Prod.ext h1 (Fin.ext h2)
    · have hj : q.2.val < m := by have := p.2.isLt; omega
      refine ⟨(true, .inr (q.1, ⟨q.2.val, hj⟩)), ?_, ?_⟩
      · apply (gridVertEquiv hn).injective
        rw [Equiv.apply_symm_apply, gridVertEquiv_src]
        change (q.1, (⟨q.2.val, hj⟩ : Fin m).succ) = p
        exact Prod.ext h1.symm (Fin.ext h2)
      · apply (gridVertEquiv hn).injective
        rw [Equiv.apply_symm_apply, DartMap.dst, gridVertEquiv_src]; rfl

-- Explicit face assignment for gridMap: interior unit squares + outer face `none`.
def gridFace {n m : ℕ} : GridDart n m → Option (Fin n × Fin m)
  | (false, .inl (i, j)) => if hj : j.val < m then some (i, ⟨j.val, hj⟩) else none
  | (false, .inr (i, j)) => if hi : 0 < i.val then some (⟨i.val - 1, by omega⟩, j) else none
  | (true,  .inl (i, j)) => if hj : 0 < j.val then some (i, ⟨j.val - 1, by omega⟩) else none
  | (true,  .inr (i, j)) => if hi : i.val < n then some (⟨i.val, hi⟩, j) else none

lemma gridDir_σ (n m : ℕ) (d : GridDart n m) :
    gridDir ((gridMap n m).σ d) = nextValidDir (gridSrc d) (gridDir d) :=
  gridDir_mkGridDart _ _ _

lemma gridMap_φ_east {n m : ℕ} (hm : 1 ≤ m) (i : Fin n) (j : Fin (m + 1)) :
    (gridMap n m).φ (false, .inl (i, j)) =
      if hj : j.val < m then (false, .inr (i.succ, ⟨j.val, hj⟩))
      else if hi : i.val + 1 < n then (false, .inl (⟨i.val + 1, hi⟩, j))
      else (true, .inr (i.succ, ⟨m - 1, by omega⟩)) := by
  change (gridMap n m).σ (true, .inl (i, j)) = _
  have hiLt := i.isLt; have hjLt := j.isLt
  apply gridDart_ext
  · rw [gridSrc_σ]
    by_cases hj : j.val < m
    · rw [dif_pos hj]; rfl
    · rw [dif_neg hj]; by_cases hi : i.val + 1 < n
      · rw [dif_pos hi]; exact Prod.ext (Fin.ext rfl) rfl
      · rw [dif_neg hi]; exact Prod.ext rfl (Fin.ext (by dsimp [gridSrc]; omega))
  · rw [gridDir_σ]
    change nextValidDir (i.succ, j) 2 = _
    dsimp only [nextValidDir]
    by_cases hj : j.val < m
    · rw [dif_pos hj, if_pos (show gridValidDir (i.succ, j) (2 + 1) from hj)]; rfl
    · rw [dif_neg hj, if_neg (show ¬ gridValidDir (i.succ, j) (2 + 1) from hj)]
      by_cases hi : i.val + 1 < n
      · rw [dif_pos hi, if_pos (show gridValidDir (i.succ, j) (2 + 2) from hi)]; rfl
      · rw [dif_neg hi, if_neg (show ¬ gridValidDir (i.succ, j) (2 + 2) from hi),
          if_pos (show gridValidDir (i.succ, j) (2 + 3) by change 0 < j.val; omega)]; rfl

lemma gridMap_φ_north {n m : ℕ} (hn : 1 ≤ n) (i : Fin (n + 1)) (j : Fin m) :
    (gridMap n m).φ (false, .inr (i, j)) =
      if hi : 0 < i.val then (true, .inl (⟨i.val - 1, by omega⟩, j.succ))
      else if hj : j.val + 1 < m then (false, .inr (i, ⟨j.val + 1, hj⟩))
      else (false, .inl (⟨0, hn⟩, j.succ)) := by
  change (gridMap n m).σ (true, .inr (i, j)) = _
  have hiLt := i.isLt; have hjLt := j.isLt
  apply gridDart_ext
  · rw [gridSrc_σ]
    by_cases hi : 0 < i.val
    · rw [dif_pos hi]; exact Prod.ext (Fin.ext (by dsimp [gridSrc]; omega)) rfl
    · rw [dif_neg hi]; by_cases hj : j.val + 1 < m
      · rw [dif_pos hj]; exact Prod.ext rfl (Fin.ext rfl)
      · rw [dif_neg hj]; exact Prod.ext (Fin.ext (by change i.val = 0; omega)) rfl
  · rw [gridDir_σ]
    change nextValidDir (i, j.succ) 1 = _
    dsimp only [nextValidDir]
    by_cases hi : 0 < i.val
    · rw [dif_pos hi, if_pos (show gridValidDir (i, j.succ) (1 + 1) from hi)]; rfl
    · rw [dif_neg hi, if_neg (show ¬ gridValidDir (i, j.succ) (1 + 1) from hi)]
      by_cases hj : j.val + 1 < m
      · rw [dif_pos hj, if_pos (show gridValidDir (i, j.succ) (1 + 2) from hj)]; rfl
      · rw [dif_neg hj, if_neg (show ¬ gridValidDir (i, j.succ) (1 + 2) from hj),
          if_pos (show gridValidDir (i, j.succ) (1 + 3) by change i.val < n; omega)]; rfl

lemma gridMap_φ_west {n m : ℕ} (hm : 1 ≤ m) (i : Fin n) (j : Fin (m + 1)) :
    (gridMap n m).φ (true, .inl (i, j)) =
      if hj : 0 < j.val then (true, .inr (i.castSucc, ⟨j.val - 1, by omega⟩))
      else if hi : 0 < i.val then (true, .inl (⟨i.val - 1, by omega⟩, j))
      else (false, .inr (i.castSucc, ⟨0, hm⟩)) := by
  change (gridMap n m).σ (false, .inl (i, j)) = _
  have hiLt := i.isLt; have hjLt := j.isLt
  apply gridDart_ext
  · rw [gridSrc_σ]
    by_cases hj : 0 < j.val
    · rw [dif_pos hj]; exact Prod.ext rfl (Fin.ext (by dsimp [gridSrc]; omega))
    · rw [dif_neg hj]; by_cases hi : 0 < i.val
      · rw [dif_pos hi]; exact Prod.ext (Fin.ext (by dsimp [gridSrc]; omega)) rfl
      · rw [dif_neg hi]; exact Prod.ext rfl (Fin.ext (by change j.val = 0; omega))
  · rw [gridDir_σ]
    change nextValidDir (i.castSucc, j) 0 = _
    dsimp only [nextValidDir]
    by_cases hj : 0 < j.val
    · rw [dif_pos hj, if_pos (show gridValidDir (i.castSucc, j) (0 + 1) from hj)]; rfl
    · rw [dif_neg hj, if_neg (show ¬ gridValidDir (i.castSucc, j) (0 + 1) from hj)]
      by_cases hi : 0 < i.val
      · rw [dif_pos hi, if_pos (show gridValidDir (i.castSucc, j) (0 + 2) from hi)]; rfl
      · rw [dif_neg hi, if_neg (show ¬ gridValidDir (i.castSucc, j) (0 + 2) from hi),
          if_pos (show gridValidDir (i.castSucc, j) (0 + 3) by change j.val < m; omega)]; rfl

lemma gridMap_φ_south {n m : ℕ} (hn : 1 ≤ n) (i : Fin (n + 1)) (j : Fin m) :
    (gridMap n m).φ (true, .inr (i, j)) =
      if hi : i.val < n then (false, .inl (⟨i.val, hi⟩, j.castSucc))
      else if hj : 0 < j.val then (true, .inr (i, ⟨j.val - 1, by omega⟩))
      else (true, .inl (⟨n - 1, by omega⟩, j.castSucc)) := by
  change (gridMap n m).σ (false, .inr (i, j)) = _
  have hiLt := i.isLt; have hjLt := j.isLt
  apply gridDart_ext
  · rw [gridSrc_σ]
    by_cases hi : i.val < n
    · rw [dif_pos hi]; rfl
    · rw [dif_neg hi]; by_cases hj : 0 < j.val
      · rw [dif_pos hj]; exact Prod.ext rfl (Fin.ext (by dsimp [gridSrc]; omega))
      · rw [dif_neg hj]; exact Prod.ext (Fin.ext (by dsimp [gridSrc]; omega)) rfl
  · rw [gridDir_σ]
    change nextValidDir (i, j.castSucc) 3 = _
    dsimp only [nextValidDir]
    by_cases hi : i.val < n
    · rw [dif_pos hi, if_pos (show gridValidDir (i, j.castSucc) (3 + 1) from hi)]; rfl
    · rw [dif_neg hi, if_neg (show ¬ gridValidDir (i, j.castSucc) (3 + 1) from hi)]
      by_cases hj : 0 < j.val
      · rw [dif_pos hj, if_pos (show gridValidDir (i, j.castSucc) (3 + 2) from hj)]; rfl
      · rw [dif_neg hj, if_neg (show ¬ gridValidDir (i, j.castSucc) (3 + 2) from hj),
          if_pos (show gridValidDir (i, j.castSucc) (3 + 3) by change 0 < i.val; omega)]; rfl

lemma gridFace_φ {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (d : GridDart n m) :
    gridFace ((gridMap n m).φ d) = gridFace d := by
  rcases d with ⟨b, ⟨i, j⟩ | ⟨i, j⟩⟩ <;> cases b
  · rw [gridMap_φ_east hm]
    by_cases hj : j.val < m
    · rw [dif_pos hj]; simp [gridFace, hj]
    · rw [dif_neg hj]
      by_cases hi : i.val + 1 < n
      · rw [dif_pos hi]; simp [gridFace, hj]
      · rw [dif_neg hi]; simp [gridFace, hj]; omega
  · rw [gridMap_φ_west hm]
    by_cases hj : 0 < j.val
    · rw [dif_pos hj]; simp [gridFace, hj]
    · rw [dif_neg hj]
      by_cases hi : 0 < i.val
      · rw [dif_pos hi]; simp [gridFace, hj]
      · rw [dif_neg hi]; simp [gridFace, hj]; omega
  · rw [gridMap_φ_north hn]
    by_cases hi : 0 < i.val
    · rw [dif_pos hi]; simp [gridFace, hi]
    · rw [dif_neg hi]
      by_cases hj : j.val + 1 < m
      · rw [dif_pos hj]; simp [gridFace, hi]
      · rw [dif_neg hj]; simp [gridFace, hi]; omega
  · rw [gridMap_φ_south hn]
    by_cases hi : i.val < n
    · rw [dif_pos hi]; simp [gridFace, hi]
    · rw [dif_neg hi]
      by_cases hj : 0 < j.val
      · rw [dif_pos hj]; simp [gridFace, hi]
      · rw [dif_neg hj]; simp [gridFace, hi]; omega

lemma gridMap_sameCycle_φ_iff {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (d₁ d₂ : GridDart n m) :
    (gridMap n m).φ.SameCycle d₁ d₂ ↔ gridFace d₁ = gridFace d₂ := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := (sameCycle_iff_exists_pow _ d₁ d₂).mp h
    suffices ∀ (r : ℕ) (d : GridDart n m), gridFace (((gridMap n m).φ ^ r) d) = gridFace d by
      rw [← hk, this]
    intro r; induction r with
    | zero => intro d; rfl
    | succ r ih => intro d; rw [pow_succ', Equiv.Perm.mul_apply, gridFace_φ hn hm, ih]
  · intro hface
    have hstep : ∀ d : GridDart n m, (gridMap n m).φ.SameCycle d ((gridMap n m).φ d) :=
      fun d => ⟨1, by simp⟩
    have hint : ∀ (a : Fin n) (b : Fin m) (d : GridDart n m),
        gridFace d = some (a, b) →
        (gridMap n m).φ.SameCycle d (false, .inl (a, b.castSucc)) := by
      intro a b d hd
      rcases d with ⟨bo, ⟨i, j⟩ | ⟨i, j⟩⟩ <;> cases bo <;> dsimp [gridFace] at hd
      · by_cases hj : j.val < m
        · rw [dif_pos hj] at hd
          simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff] at hd
          have heq : ((false, .inl (i, j)) : GridDart n m) = (false, .inl (a, b.castSucc)) := by
            congr 2; exact Prod.ext (Fin.ext hd.1) (Fin.ext hd.2)
          rw [heq]
        · rw [dif_neg hj] at hd; cases hd
      · by_cases hj : 0 < j.val
        · rw [dif_pos hj] at hd
          simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff] at hd
          have h1 := hstep (true, .inl (i, j))
          rw [gridMap_φ_west hm, dif_pos hj] at h1
          have h2 := hstep (true, .inr (i.castSucc, ⟨j.val - 1, by omega⟩))
          rw [gridMap_φ_south hn, dif_pos (show i.castSucc.val < n from i.isLt)] at h2
          have heq : ((false, .inl (⟨i.castSucc.val, i.isLt⟩, (⟨j.val - 1, by omega⟩ : Fin m).castSucc)) :
              GridDart n m) = (false, .inl (a, b.castSucc)) := by
            congr 2; exact Prod.ext (Fin.ext hd.1) (Fin.ext hd.2)
          rw [heq] at h2
          exact h1.trans h2
        · rw [dif_neg hj] at hd; cases hd
      · by_cases hi : 0 < i.val
        · rw [dif_pos hi] at hd
          simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff] at hd
          have h1 := hstep (false, .inr (i, j))
          rw [gridMap_φ_north hn, dif_pos hi] at h1
          have h2 := hstep (true, .inl (⟨i.val - 1, by omega⟩, j.succ))
          rw [gridMap_φ_west hm, dif_pos (show 0 < j.succ.val from Nat.succ_pos j.val)] at h2
          have h3 := hstep (true, .inr ((⟨i.val - 1, by omega⟩ : Fin n).castSucc, ⟨j.succ.val - 1, by omega⟩))
          rw [gridMap_φ_south hn, dif_pos (by simp; omega)] at h3
          have heq : ((false, .inl (⟨(⟨i.val - 1, by omega⟩ : Fin n).castSucc.val, by simp; omega⟩,
              (⟨j.succ.val - 1, by omega⟩ : Fin m).castSucc)) : GridDart n m) =
              (false, .inl (a, b.castSucc)) := by
            congr 2; exact Prod.ext (Fin.ext (by simpa using hd.1)) (Fin.ext (by simpa using hd.2))
          rw [heq] at h3
          exact h1.trans (h2.trans h3)
        · rw [dif_neg hi] at hd; cases hd
      · by_cases hi : i.val < n
        · rw [dif_pos hi] at hd
          simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff] at hd
          have h1 := hstep (true, .inr (i, j))
          rw [gridMap_φ_south hn, dif_pos hi] at h1
          have heq : ((false, .inl (⟨i.val, hi⟩, j.castSucc)) : GridDart n m) =
              (false, .inl (a, b.castSucc)) := by
            congr 2; exact Prod.ext (Fin.ext hd.1) (Fin.ext hd.2)
          rw [heq] at h1
          exact h1
        · rw [dif_neg hi] at hd; cases hd
    let root : GridDart n m := (true, .inl (⟨0, hn⟩, 0))
    have hbot : ∀ (k : ℕ) (hk : k < n),
        (gridMap n m).φ.SameCycle (true, .inl (⟨k, hk⟩, 0)) root := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have h1 := hstep (true, .inl (⟨k + 1, hk⟩, (0 : Fin (m + 1))))
        rw [gridMap_φ_west hm, dif_neg (by simp), dif_pos (Nat.succ_pos k)] at h1
        exact h1.trans (ih (by omega))
    have hright : ∀ (k : ℕ) (hk : k < m),
        (gridMap n m).φ.SameCycle (true, .inr (Fin.last n, ⟨k, hk⟩)) root := by
      intro k
      induction k with
      | zero =>
        intro hk
        have h1 := hstep (true, .inr (Fin.last n, ⟨0, hk⟩))
        rw [gridMap_φ_south hn, dif_neg (by simp), dif_neg (by simp)] at h1
        exact h1.trans (hbot (n - 1) (by omega))
      | succ k ih =>
        intro hk
        have h1 := hstep (true, .inr (Fin.last n, ⟨k + 1, hk⟩))
        rw [gridMap_φ_south hn, dif_neg (by simp), dif_pos (Nat.succ_pos k)] at h1
        exact h1.trans (ih (by omega))
    have htop : ∀ (k : ℕ) (hk : k < n),
        (gridMap n m).φ.SameCycle (false, .inl (⟨n - 1 - k, by omega⟩, Fin.last m)) root := by
      intro k
      induction k with
      | zero =>
        intro hk
        have h1 := hstep (false, .inl (⟨n - 1 - 0, by omega⟩, Fin.last m))
        rw [gridMap_φ_east hm, dif_neg (by simp), dif_neg (by simp; omega)] at h1
        have heq : ((⟨n - 1 - 0, by omega⟩ : Fin n).succ) = Fin.last n := by
          apply Fin.ext; simp; omega
        rw [heq] at h1
        exact h1.trans (hright (m - 1) (by omega))
      | succ k ih =>
        intro hk
        have h1 := hstep (false, .inl (⟨n - 1 - (k + 1), by omega⟩, Fin.last m))
        rw [gridMap_φ_east hm, dif_neg (by simp), dif_pos (by simp; omega)] at h1
        have heq : (⟨n - 1 - (k + 1) + 1, by omega⟩ : Fin n) = ⟨n - 1 - k, by omega⟩ := by
          apply Fin.ext; simp; omega
        rw [heq] at h1
        exact h1.trans (ih (by omega))
    have hleft : ∀ (k : ℕ) (hk : k < m),
        (gridMap n m).φ.SameCycle (false, .inr (0, ⟨m - 1 - k, by omega⟩)) root := by
      intro k
      induction k with
      | zero =>
        intro hk
        have h1 := hstep (false, .inr (0, ⟨m - 1 - 0, by omega⟩))
        rw [gridMap_φ_north hn, dif_neg (by simp), dif_neg (by simp; omega)] at h1
        have heq1 : (⟨0, hn⟩ : Fin n) = ⟨n - 1 - (n - 1), by omega⟩ := by apply Fin.ext; simp
        have heq2 : ((⟨m - 1 - 0, by omega⟩ : Fin m).succ) = Fin.last m := by
          apply Fin.ext; simp; omega
        rw [heq1, heq2] at h1
        exact h1.trans (htop (n - 1) (by omega))
      | succ k ih =>
        intro hk
        have h1 := hstep (false, .inr (0, ⟨m - 1 - (k + 1), by omega⟩))
        rw [gridMap_φ_north hn, dif_neg (by simp), dif_pos (by simp; omega)] at h1
        have heq : (⟨m - 1 - (k + 1) + 1, by omega⟩ : Fin m) = ⟨m - 1 - k, by omega⟩ := by
          apply Fin.ext; simp; omega
        rw [heq] at h1
        exact h1.trans (ih (by omega))
    have hout : ∀ d : GridDart n m, gridFace d = none → (gridMap n m).φ.SameCycle d root := by
      intro d hd
      rcases d with ⟨bo, ⟨i, j⟩ | ⟨i, j⟩⟩ <;> cases bo <;> dsimp [gridFace] at hd
      · by_cases hj : j.val < m
        · rw [dif_pos hj] at hd; cases hd
        · have hj' : j = Fin.last m := Fin.ext (by have := j.isLt; simp; omega)
          subst hj'
          have hi' : i = ⟨n - 1 - (n - 1 - i.val), by omega⟩ :=
            Fin.ext (by have := i.isLt; simp; omega)
          rw [hi']; exact htop (n - 1 - i.val) (by omega)
      · by_cases hj : 0 < j.val
        · rw [dif_pos hj] at hd; cases hd
        · have hj' : j = 0 := Fin.ext (Nat.eq_zero_of_not_pos hj)
          subst hj'
          exact hbot i.val i.isLt
      · by_cases hi : 0 < i.val
        · rw [dif_pos hi] at hd; cases hd
        · have hi' : i = 0 := Fin.ext (Nat.eq_zero_of_not_pos hi)
          subst hi'
          have hj' : j = ⟨m - 1 - (m - 1 - j.val), by omega⟩ :=
            Fin.ext (by have := j.isLt; simp; omega)
          rw [hj']; exact hleft (m - 1 - j.val) (by omega)
      · by_cases hi : i.val < n
        · rw [dif_pos hi] at hd; cases hd
        · have hi' : i = Fin.last n := Fin.ext (by have := i.isLt; simp; omega)
          subst hi'
          exact hright j.val j.isLt
    cases hf : gridFace d₁ with
    | none =>
      exact (hout d₁ hf).trans (hout d₂ (hface.symm.trans hf)).symm
    | some p =>
      exact (hint p.1 p.2 d₁ hf).trans (hint p.1 p.2 d₂ (hface.symm.trans hf)).symm

def gridFaceEquiv {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (gridMap n m).Face ≃ Option (Fin n × Fin m) :=
  Equiv.ofBijective
    (fun f => Quotient.liftOn f gridFace (fun _ _ h => (gridMap_sameCycle_φ_iff hn hm _ _).mp h))
    ⟨by
      intro f1 f2 h
      induction f1 using Quotient.ind with
      | _ a =>
        induction f2 using Quotient.ind with
        | _ b =>
          exact (toOrbit_eq_iff _ a b).mpr ((gridMap_sameCycle_φ_iff hn hm a b).mpr h),
     by
      intro o
      cases o with
      | none =>
        refine ⟨(gridMap n m).face (true, .inl (⟨0, hn⟩, 0)), ?_⟩
        change gridFace (true, .inl (⟨0, hn⟩, 0)) = none
        simp [gridFace]
      | some p =>
        refine ⟨(gridMap n m).face (false, .inl (p.1, p.2.castSucc)), ?_⟩
        change gridFace (false, .inl (p.1, p.2.castSucc)) = some p
        simp [gridFace, p.2.isLt]⟩

theorem gridMap_isGenusZero {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (gridMap n m).IsGenusZero := by
  have hconn : (gridMap n m).IsConnected := by
    refine ⟨⟨(false, .inl (⟨0, hn⟩, 0))⟩, ?_⟩
    let iso : (gridMap n m).graph ≃g GridGraph n m :=
      ⟨gridVertEquiv hn, fun {a b} => (gridMap_graph_iso hn a b).symm⟩
    exact iso.connected_iff.mpr (gridGraph_connected n m)
  refine ⟨hconn, ?_⟩
  have hV : (gridMap n m).V = (n + 1) * (m + 1) := by
    rw [DartMap.V, numCycles_eq_card, Fintype.card_congr (gridVertEquiv hn)]
    simp
  have hF : (gridMap n m).F = n * m + 1 := by
    rw [DartMap.F, numCycles_eq_card, Fintype.card_congr (gridFaceEquiv hn hm)]
    simp
  have hE : (gridMap n m).E = n * (m + 1) + (n + 1) * m := by
    have h2 := (gridMap n m).two_mul_E
    have hcard : Fintype.card (GridDart n m) = 2 * (n * (m + 1) + (n + 1) * m) := by
      simp [GridDart, GridEdge]
    omega
  rw [hV, hF, hE]
  ring

end
end GridDartMap

-- ============================================================================
-- Section 3C: Face Lengths and Exact Properties of addLeaf and addChord
-- ============================================================================

namespace DartMap
noncomputable section
open scoped Classical

variable {D : Type} [Fintype D] (M : DartMap D)

def faceLen (f : M.Face) : ℕ :=
  (Finset.univ.filter fun d : D => M.face d = f).card

lemma faceLen_pos (f : M.Face) : 0 < M.faceLen f := by
  induction f using Quotient.ind with
  | _ d =>
    exact Finset.card_pos.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, rfl⟩⟩

lemma faceLen_eq_min_period (d : D) :
    (M.φ ^ M.faceLen (M.face d)) d = d ∧
    ∀ k, 0 < k → k < M.faceLen (M.face d) → (M.φ ^ k) d ≠ d := by
  obtain ⟨m, hm0, hmd, hmin⟩ := exists_minimal_pos_pow M.φ (Equiv.Perm.SameCycle.refl M.φ d)
  let s : Finset D := Finset.univ.filter fun x : D => M.face x = M.face d
  let g : Fin m → s := fun j => ⟨(M.φ ^ j.val) d, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, toOrbit_pow M.φ j.val d⟩⟩
  have hg : Function.Bijective g := by
    constructor
    · intro a b hab
      have hval : (M.φ ^ a.val) d = (M.φ ^ b.val) d := congrArg Subtype.val hab
      by_contra hne
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · have hdiff : (M.φ ^ (b.val - a.val)) d = d := by
          apply (M.φ ^ a.val).injective
          rw [← Equiv.Perm.mul_apply, ← pow_add, show a.val + (b.val - a.val) = b.val by omega]
          exact hval.symm
        exact (hmin (b.val - a.val) (by omega) (by omega)).1 hdiff
      · have hdiff : (M.φ ^ (a.val - b.val)) d = d := by
          apply (M.φ ^ b.val).injective
          rw [← Equiv.Perm.mul_apply, ← pow_add, show b.val + (a.val - b.val) = a.val by omega]
          exact hval
        exact (hmin (a.val - b.val) (by omega) (by omega)).1 hdiff
    · rintro ⟨x, hx⟩
      have hsame : M.φ.SameCycle d x := ((toOrbit_eq_iff M.φ x d).mp (Finset.mem_filter.mp hx).2).symm
      obtain ⟨k, _, hk⟩ := exists_pos_pow_eq M.φ hsame
      have hmul : ∀ q : ℕ, (M.φ ^ (m * q)) d = d := by
        intro q; induction q with
        | zero => simp
        | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hmd, ih]
      have hmod : (M.φ ^ (k % m)) d = x := by
        rw [← hk]
        conv_rhs => rw [← Nat.div_add_mod k m, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
      exact ⟨⟨k % m, Nat.mod_lt k hm0⟩, Subtype.ext hmod⟩
  have hcard : m = M.faceLen (M.face d) := by
    have := Fintype.card_of_bijective hg
    rw [Fintype.card_coe] at this
    simpa [s, faceLen] using this
  rw [← hcard]
  exact ⟨hmd, fun k hk0 hkm => (hmin k hk0 hkm).1⟩

lemma faceLen_pow_eq_iff (d : D) {i j : ℕ}
    (hi : i < M.faceLen (M.face d)) (hj : j < M.faceLen (M.face d)) :
    (M.φ ^ i) d = (M.φ ^ j) d ↔ i = j := by
  constructor
  · intro heq
    have hmin := (M.faceLen_eq_min_period d).2
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdiff : (M.φ ^ (j - i)) d = d := by
        apply (M.φ ^ i).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, show i + (j - i) = j by omega]
        exact heq.symm
      exact hmin (j - i) (by omega) (by omega) hdiff
    · have hdiff : (M.φ ^ (i - j)) d = d := by
        apply (M.φ ^ j).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, show j + (i - j) = i by omega]
        exact heq
      exact hmin (i - j) (by omega) (by omega) hdiff
  · rintro rfl; rfl

omit [Fintype D] in
lemma src_φ (d : D) : M.src (M.φ d) = M.dst d := by
  change M.src (M.σ (M.α d)) = M.src (M.α d)
  exact M.src_σ (M.α d)

lemma faceLen_ge_three (hconn : M.IsConnected) (hsimp : M.IsSimple) (hV3 : 3 ≤ M.V)
    (f : M.Face) : 3 ≤ M.faceLen f := by
  induction f using Quotient.ind with
  | _ d =>
    change 3 ≤ M.faceLen (M.face d)
    have hpos := M.faceLen_pos (M.face d)
    obtain ⟨hper, hmin⟩ := M.faceLen_eq_min_period d
    by_contra hlt
    have h12 : M.faceLen (M.face d) = 1 ∨ M.faceLen (M.face d) = 2 := by omega
    rcases h12 with h1 | h2
    · rw [h1, pow_one] at hper
      have : M.src d = M.dst d := by rw [← M.src_φ d, hper]
      exact hsimp.1 d this
    · rw [h2, pow_two, Equiv.Perm.mul_apply] at hper
      let d' := M.φ d
      have hs1 : M.src d' = M.dst d := M.src_φ d
      have hs2 : M.dst d' = M.src d := by
        rw [← M.src_φ d']; exact congrArg M.src hper
      have hd'_eq : d' = M.α d :=
        hsimp.2 d' (M.α d) hs1 (by simpa [dst, M.α_sq] using hs2)
      have hσα : M.σ (M.α d) = M.α d := hd'_eq
      have hσd : M.σ d = d := by
        have : M.φ (M.α d) = d := hd'_eq ▸ hper
        simpa [φ, M.α_sq] using this
      -- Now {M.src d, M.dst d} is closed under M.graph.Adj, contradicting hconn + 3 <= M.V!
      have hclosed : ∀ {a b : M.Vert}, M.graph.Walk a b →
          (a = M.src d ∨ a = M.dst d) → (b = M.src d ∨ b = M.dst d) := by
        intro a b w
        induction w with
        | nil => exact id
        | @cons u z _ hadj _ ih =>
          intro hu; apply ih
          rcases hadj with ⟨_, e, heu, hez⟩
          rcases hu with rfl | rfl
          · have hed : e = d := fix_orbit_unique M.σ hσd ((toOrbit_eq_iff M.σ d e).mp heu.symm)
            subst hed; exact Or.inr hez.symm
          · have hed : e = M.α d := fix_orbit_unique M.σ hσα ((toOrbit_eq_iff M.σ (M.α d) e).mp heu.symm)
            subst hed; exact Or.inl (by simpa [dst, M.α_sq] using hez.symm)
      have hall : ∀ v : M.Vert, v = M.src d ∨ v = M.dst d := by
        intro v; obtain ⟨w⟩ := hconn.2 (M.src d) v; exact hclosed w (Or.inl rfl)
      have hV2 : M.V ≤ 2 := by
        rw [V, numCycles_eq_card]
        have hsub : (Finset.univ : Finset M.Vert) ⊆ ({M.src d, M.dst d} : Finset M.Vert) := by
          intro v _; simp [hall v]
        have hle := Finset.card_le_card hsub
        have hle2 : ({M.src d, M.dst d} : Finset M.Vert).card ≤ 2 := Finset.card_le_two
        simpa [Vert] using hle.trans hle2
      omega

lemma isTriangulation_of_faceLen_le_three (hg0 : M.IsGenusZero) (hsimp : M.IsSimple)
    (hV3 : 3 ≤ M.V) (hle : ∀ f : M.Face, M.faceLen f ≤ 3) : M.IsTriangulation := by
  refine ⟨hg0, hsimp, fun d => ?_⟩
  have hge := M.faceLen_ge_three hg0.1 hsimp hV3 (M.face d)
  have hle' := hle (M.face d)
  have heq : M.faceLen (M.face d) = 3 := by omega
  simpa [heq] using (M.faceLen_eq_min_period d).1

-- Helper: SameCycle characterization of insertBefore π t and extendFix π.
lemma insertBefore_sameCycle_some_iff {A : Type} [Fintype A] (π : Equiv.Perm A) (t a b : A) :
    (insertBefore π t).SameCycle (some a) (some b) ↔ π.SameCycle a b := by
  have h1 := skipElem_sameCycle_iff (insertBefore π t) none
    ⟨some a, Option.some_ne_none a⟩ ⟨some b, Option.some_ne_none b⟩
  rw [← h1]
  let e : {o : Option A // o ≠ none} ≃ A :=
    { toFun := fun o => o.1.get (Option.isSome_iff_ne_none.mpr o.2)
      invFun := fun d => ⟨some d, Option.some_ne_none d⟩
      left_inv := fun o => by cases h : o.1 with
        | none => exact (o.2 h).elim
        | some d => apply Subtype.ext; simp [h]
      right_inv := fun _ => rfl }
  have hconj : ∀ u : {o : Option A // o ≠ none},
      e (skipElem (insertBefore π t) none u) = π (e u) := by
    rintro ⟨o, ho⟩
    cases o with
    | none => exact (ho rfl).elim
    | some x => by_cases h : π x = t <;> simp [e, skipElem, insertBefore, h]
  have hpow : ∀ (n : ℕ) (u : {o : Option A // o ≠ none}),
      e (((skipElem (insertBefore π t) none) ^ n) u) = (π ^ n) (e u) := by
    intro n; induction n with
    | zero => intro u; rfl
    | succ n ih => intro u; rw [pow_succ', Equiv.Perm.mul_apply, hconj, ih, ← Equiv.Perm.mul_apply, ← pow_succ']
  rw [sameCycle_iff_exists_pow, sameCycle_iff_exists_pow]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k, by simpa [e] using (hpow k ⟨some a, Option.some_ne_none a⟩).symm.trans (congrArg e hk)⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, e.injective ?_⟩
    rw [hpow]; exact hk

lemma insertBefore_sameCycle_none {A : Type} (π : Equiv.Perm A) (t : A) :
    (insertBefore π t).SameCycle none (some t) :=
  ⟨1, by simp [insertBefore]⟩

lemma extendFix_sameCycle_some_iff {A : Type} [Fintype A] (π : Equiv.Perm A) (a b : A) :
    (extendFix π).SameCycle (some a) (some b) ↔ π.SameCycle a b := by
  have hpow : ∀ (n : ℕ) (x : A), ((extendFix π) ^ n) (some x) = some ((π ^ n) x) := by
    intro n; induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
      rfl
  rw [sameCycle_iff_exists_pow, sameCycle_iff_exists_pow]
  constructor
  · rintro ⟨k, hk⟩; rw [hpow] at hk; exact ⟨k, Option.some.inj hk⟩
  · rintro ⟨k, hk⟩; exact ⟨k, by rw [hpow, hk]⟩

lemma extendFix_not_sameCycle_none_some {A : Type} [Fintype A] (π : Equiv.Perm A) (a : A) :
    ¬ (extendFix π).SameCycle none (some a) := by
  intro h
  have := fix_orbit_unique (extendFix π) rfl h
  cases this

-- Exact φ formula for addLeaf.
omit [Fintype D] in
lemma addLeaf_φ (d : D) :
    (M.addLeaf d).φ = insertBefore (insertBefore M.φ d) (some d) := by
  apply Equiv.ext; intro o
  rcases o with _ | (_ | x)
  · simp [φ, addLeaf, insertBefore, extendFix]
  · simp [φ, addLeaf, insertBefore, extendFix]
  · change (extendFix (insertBefore M.σ d)) (some (some (M.α x))) = _
    dsimp only [extendFix, insertBefore]
    by_cases h : M.σ (M.α x) = d
    · have hφ : M.φ x = d := h
      simp [h, hφ]
    · have hφ : M.φ x ≠ d := h
      simp [h, hφ]; rfl

lemma addLeaf_E (d : D) : (M.addLeaf d).E = M.E + 1 := by
  have h1 := M.two_mul_E
  have h2 := (M.addLeaf d).two_mul_E
  have hcard : Fintype.card (Option (Option D)) = Fintype.card D + 2 := by simp
  omega

lemma addLeaf_V (d : D) : (M.addLeaf d).V = M.V + 1 := by
  change numCycles (extendFix (insertBefore M.σ d)) = numCycles M.σ + 1
  rw [numCycles_extendFix, numCycles_insertBefore]

lemma addLeaf_F (d : D) : (M.addLeaf d).F = M.F := by
  change numCycles (M.addLeaf d).φ = numCycles M.φ
  rw [M.addLeaf_φ d, numCycles_insertBefore, numCycles_insertBefore]

lemma addLeaf_properties (d : D) (hg0 : M.IsGenusZero) (hsimp : M.IsSimple) :
    (M.addLeaf d).IsGenusZero ∧
    (M.addLeaf d).IsSimple ∧
    ∃ (ιV : M.Vert ↪ (M.addLeaf d).Vert) (ιF : M.Face ≃ (M.addLeaf d).Face),
      (∀ x : D, ιV (M.src x) = (M.addLeaf d).src (some (some x))) ∧
      (∀ u : M.Vert, ιV u ≠ (M.addLeaf d).src none) ∧
      (∀ u v : M.Vert, M.graph.Adj u v → (M.addLeaf d).graph.Adj (ιV u) (ιV v)) ∧
      (∀ u : M.Vert, (M.addLeaf d).graph.Adj ((M.addLeaf d).src none) (ιV u) ↔ u = M.src d) ∧
      (∀ x : D, ιF (M.face x) = (M.addLeaf d).face (some (some x))) ∧
      ((M.addLeaf d).face none = ιF (M.face d)) ∧
      ((M.addLeaf d).φ none = some (some d)) ∧
      (∀ f : M.Face, f ≠ M.face d → (M.addLeaf d).faceLen (ιF f) = M.faceLen f) ∧
      ((M.addLeaf d).faceLen (ιF (M.face d)) = M.faceLen (M.face d) + 2) := by
  have hσ_some : ∀ a b : D, (M.addLeaf d).σ.SameCycle (some (some a)) (some (some b)) ↔ M.σ.SameCycle a b := by
    intro a b
    change (extendFix (insertBefore M.σ d)).SameCycle (some (some a)) (some (some b)) ↔ _
    rw [extendFix_sameCycle_some_iff, insertBefore_sameCycle_some_iff]
  have hσ_sn : (M.addLeaf d).src (some none) = (M.addLeaf d).src (some (some d)) := by
    apply (toOrbit_eq_iff _ _ _).mpr
    change (extendFix (insertBefore M.σ d)).SameCycle (some none) (some (some d))
    rw [extendFix_sameCycle_some_iff]
    exact insertBefore_sameCycle_none M.σ d
  have hσ_n_ne : ∀ o : Option D, (M.addLeaf d).src none ≠ (M.addLeaf d).src (some o) := by
    intro o h
    have hsc := (toOrbit_eq_iff _ _ _).mp h
    exact extendFix_not_sameCycle_none_some (insertBefore M.σ d) o hsc
  let ιV : M.Vert ↪ (M.addLeaf d).Vert :=
    { toFun := fun u => Quotient.liftOn u (fun x => (M.addLeaf d).src (some (some x)))
        (fun a b hab => (toOrbit_eq_iff _ _ _).mpr ((hσ_some a b).mpr hab))
      inj' := fun u v h => by
        induction u using Quotient.ind with
        | _ a =>
          induction v using Quotient.ind with
          | _ b => exact (toOrbit_eq_iff M.σ a b).mpr ((hσ_some a b).mp ((toOrbit_eq_iff _ _ _).mp h)) }
  have hιV_src : ∀ x : D, ιV (M.src x) = (M.addLeaf d).src (some (some x)) := fun _ => rfl
  have hιV_ne_w : ∀ u : M.Vert, ιV u ≠ (M.addLeaf d).src none := by
    intro u; induction u using Quotient.ind with | _ x => exact (hσ_n_ne (some x)).symm
  have hιV_adj : ∀ u v : M.Vert, M.graph.Adj u v → (M.addLeaf d).graph.Adj (ιV u) (ιV v) := by
    rintro u v ⟨hne, x, rfl, rfl⟩
    exact ⟨fun h => hne (ιV.injective h), some (some x), rfl, rfl⟩
  have hw_adj : ∀ u : M.Vert, (M.addLeaf d).graph.Adj ((M.addLeaf d).src none) (ιV u) ↔ u = M.src d := by
    intro u
    constructor
    · rintro ⟨_, x, hx1, hx2⟩
      have hxn : x = none := fix_orbit_unique (M.addLeaf d).σ rfl ((toOrbit_eq_iff _ none x).mp hx1.symm)
      subst hxn
      have hdst : (M.addLeaf d).dst none = ιV (M.src d) := by
        change (M.addLeaf d).src (some none) = (M.addLeaf d).src (some (some d))
        exact hσ_sn
      exact (ιV.injective (hdst.symm.trans hx2)).symm
    · rintro rfl
      exact ⟨(hιV_ne_w (M.src d)).symm, none, rfl, hσ_sn⟩
  have hconn' : (M.addLeaf d).IsConnected := by
    have : Nonempty (M.addLeaf d).Vert := ⟨(M.addLeaf d).src none⟩
    refine ⟨⟨none⟩, ⟨?_⟩⟩
    have hcover : ∀ v : (M.addLeaf d).Vert, v = (M.addLeaf d).src none ∨ ∃ u : M.Vert, v = ιV u := by
      intro v; induction v using Quotient.ind with
      | _ o =>
        rcases o with _ | (_ | x)
        · exact Or.inl rfl
        · exact Or.inr ⟨M.src d, hσ_sn⟩
        · exact Or.inr ⟨M.src x, rfl⟩
    have hreach_base : ∀ v : (M.addLeaf d).Vert,
        (M.addLeaf d).graph.Reachable ((M.addLeaf d).src none) v := by
      intro v
      rcases hcover v with rfl | ⟨u, rfl⟩
      · exact .rfl
      · have h1 : (M.addLeaf d).graph.Reachable ((M.addLeaf d).src none) (ιV (M.src d)) :=
          ((hw_adj (M.src d)).mpr rfl).reachable
        let f : M.graph →g (M.addLeaf d).graph := ⟨ιV, fun h => hιV_adj _ _ h⟩
        exact h1.trans ((hg0.1.2 (M.src d) u).map f)
    intro a b
    exact (hreach_base a).symm.trans (hreach_base b)
  have hg0' : (M.addLeaf d).IsGenusZero := by
    refine ⟨hconn', ?_⟩
    have hV := M.addLeaf_V d
    have hF := M.addLeaf_F d
    have hE := M.addLeaf_E d
    have := hg0.2
    omega
  have hsimp' : (M.addLeaf d).IsSimple := by
    constructor
    · intro o
      rcases o with _ | (_ | x)
      · exact hσ_n_ne none
      · exact (hσ_n_ne none).symm
      · intro h; exact hsimp.1 x (ιV.injective h)
    · intro a b hs ht
      rcases a with _ | (_ | x) <;> rcases b with _ | (_ | y)
      · rfl
      · exact (hσ_n_ne none hs).elim
      · exact (hσ_n_ne (some y) hs).elim
      · exact ((hσ_n_ne none).symm hs).elim
      · rfl
      · exact (hσ_n_ne (some (M.α y)) ht).elim
      · exact ((hσ_n_ne (some x)).symm hs).elim
      · exact ((hσ_n_ne (some (M.α x))).symm ht).elim
      · have hx : M.src x = M.src y := ιV.injective hs
        have hy : M.dst x = M.dst y := ιV.injective ht
        exact congrArg (some ∘ some) (hsimp.2 x y hx hy)
  -- Face bijection ιF
  have hφ_some : ∀ a b : D, (M.addLeaf d).φ.SameCycle (some (some a)) (some (some b)) ↔ M.φ.SameCycle a b := by
    intro a b
    rw [M.addLeaf_φ d, insertBefore_sameCycle_some_iff, insertBefore_sameCycle_some_iff]
  have hφ_n : (M.addLeaf d).face none = (M.addLeaf d).face (some (some d)) := by
    apply (toOrbit_eq_iff _ _ _).mpr
    rw [M.addLeaf_φ d]
    exact insertBefore_sameCycle_none _ (some d)
  have hφ_sn : (M.addLeaf d).face (some none) = (M.addLeaf d).face (some (some d)) := by
    have h1 : (M.addLeaf d).φ (some none) = none := by simp [M.addLeaf_φ d, insertBefore]
    rw [← hφ_n, ← h1]; exact ((M.addLeaf d).face_φ (some none)).symm
  let ιF : M.Face ≃ (M.addLeaf d).Face :=
    Equiv.ofBijective
      (fun f => Quotient.liftOn f (fun x => (M.addLeaf d).face (some (some x)))
        (fun a b hab => (toOrbit_eq_iff _ _ _).mpr ((hφ_some a b).mpr hab)))
      ⟨fun f1 f2 h => by
        induction f1 using Quotient.ind with
        | _ a =>
          induction f2 using Quotient.ind with
          | _ b => exact (toOrbit_eq_iff M.φ a b).mpr ((hφ_some a b).mp ((toOrbit_eq_iff _ _ _).mp h)),
       fun f => by
        induction f using Quotient.ind with
        | _ o =>
          rcases o with _ | (_ | x)
          · exact ⟨M.face d, hφ_n.symm⟩
          · exact ⟨M.face d, hφ_sn.symm⟩
          · exact ⟨M.face x, rfl⟩⟩
  have hιF_face : ∀ x : D, ιF (M.face x) = (M.addLeaf d).face (some (some x)) := fun _ => rfl
  have hlen_ne : ∀ f : M.Face, f ≠ M.face d → (M.addLeaf d).faceLen (ιF f) = M.faceLen f := by
    intro f hf
    let s1 := Finset.univ.filter fun x : D => M.face x = f
    let s2 := Finset.univ.filter fun o : Option (Option D) => (M.addLeaf d).face o = ιF f
    have hbij : s2 = s1.image (fun x => some (some x)) := by
      ext o
      simp only [s1, s2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      rcases o with _ | (_ | x)
      · constructor
        · intro h; exact (hf (ιF.injective (h.symm.trans hφ_n))).elim
        · rintro ⟨_, _, h⟩; cases h
      · constructor
        · intro h; exact (hf (ιF.injective (h.symm.trans hφ_sn))).elim
        · rintro ⟨_, _, h⟩; cases h
      · constructor
        · intro h; exact ⟨x, ιF.injective h, rfl⟩
        · rintro ⟨y, hy, h⟩; cases h; exact congrArg ιF hy
    dsimp only [faceLen]
    change s2.card = s1.card
    rw [hbij, Finset.card_image_of_injective _ (fun a b h => Option.some.inj (Option.some.inj h))]
  have hlen_eq : (M.addLeaf d).faceLen (ιF (M.face d)) = M.faceLen (M.face d) + 2 := by
    let s1 := Finset.univ.filter fun x : D => M.face x = M.face d
    let s2 := Finset.univ.filter fun o : Option (Option D) => (M.addLeaf d).face o = ιF (M.face d)
    have hbij : s2 = insert none (insert (some none) (s1.image (fun x => some (some x)))) := by
      ext o
      simp only [s1, s2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
      rcases o with _ | (_ | x)
      · simp [hφ_n, hιF_face]
      · simp [hφ_sn, hιF_face]
      · constructor
        · intro h; right; right; exact ⟨x, ιF.injective h, rfl⟩
        · rintro (h | h | ⟨y, hy, h⟩)
          · cases h
          · cases h
          · cases h; exact congrArg ιF hy
    dsimp only [faceLen]
    change s2.card = s1.card + 2
    rw [hbij, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_image_of_injective _ (fun a b h => Option.some.inj (Option.some.inj h))]
    · simp
    · simp
  refine ⟨hg0', hsimp', ιV, ιF, hιV_src, hιV_ne_w, hιV_adj, hw_adj, hιF_face, hφ_n,
    by simp [M.addLeaf_φ d, insertBefore], hlen_ne, hlen_eq⟩

lemma addLeaf_φ_pow (d : D) (j : ℕ) (hj : j < M.faceLen (M.face d)) :
    ((M.addLeaf d).φ ^ (j + 1)) none = some (some ((M.φ ^ j) d)) := by
  induction j with
  | zero => simp [M.addLeaf_φ d, insertBefore]
  | succ j ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), M.addLeaf_φ d]
    have hmin := (M.faceLen_eq_min_period d).2
    have hne : M.φ ((M.φ ^ j) d) ≠ d := by
      rw [← Equiv.Perm.mul_apply, ← pow_succ']
      exact hmin (j + 1) (by omega) hj
    simp [insertBefore, hne, pow_succ', Equiv.Perm.mul_apply]

-- Exact φ formula for addChord (when d₁ ≠ d₂).
omit [Fintype D] in
lemma addChord_φ (d₁ d₂ : D) (hne : d₁ ≠ d₂) :
    (M.addChord d₁ d₂).φ =
      insertBefore (insertBefore M.φ d₁) (some d₂) * Equiv.swap none (some none) := by
  apply Equiv.ext; intro o
  rcases o with _ | (_ | x)
  · simp [φ, addChord, insertBefore, hne]
  · simp [φ, addChord, insertBefore]
  · change (insertBefore (insertBefore M.σ d₁) (some d₂)) (some (some (M.α x))) =
      (insertBefore (insertBefore M.φ d₁) (some d₂)) (some (some x))
    dsimp only [insertBefore]
    by_cases h1 : M.σ (M.α x) = d₁
    · have hφ : M.φ x = d₁ := h1
      simp [h1, hφ]
    · have hφ : M.φ x ≠ d₁ := h1
      by_cases h2 : M.σ (M.α x) = d₂
      · have hφ2 : M.φ x = d₂ := h2
        simp [h2, hφ2]
      · have hφ2 : M.φ x ≠ d₂ := h2
        simp [h1, hφ, h2, hφ2]; rfl

lemma addChord_E (d₁ d₂ : D) : (M.addChord d₁ d₂).E = M.E + 1 := by
  have h1 := M.two_mul_E
  have h2 := (M.addChord d₁ d₂).two_mul_E
  have hcard : Fintype.card (Option (Option D)) = Fintype.card D + 2 := by simp
  omega

lemma addChord_V (d₁ d₂ : D) : (M.addChord d₁ d₂).V = M.V := by
  change numCycles (insertBefore (insertBefore M.σ d₁) (some d₂)) = numCycles M.σ
  rw [numCycles_insertBefore, numCycles_insertBefore]

lemma addChord_F (d₁ d₂ : D) (hne : d₁ ≠ d₂) (hface : M.face d₁ = M.face d₂) :
    (M.addChord d₁ d₂).F = M.F + 1 := by
  change numCycles (M.addChord d₁ d₂).φ = numCycles M.φ + 1
  rw [M.addChord_φ d₁ d₂ hne]
  let π := insertBefore (insertBefore M.φ d₁) (some d₂)
  have hsame : π.SameCycle none (some none) := by
    have h1 : π.SameCycle none (some (some d₂)) := insertBefore_sameCycle_none _ (some d₂)
    have h2 : π.SameCycle (some none) (some (some d₁)) := by
      rw [insertBefore_sameCycle_some_iff]
      exact insertBefore_sameCycle_none M.φ d₁
    have h12 : π.SameCycle (some (some d₂)) (some (some d₁)) := by
      rw [insertBefore_sameCycle_some_iff, insertBefore_sameCycle_some_iff]
      exact ((toOrbit_eq_iff M.φ d₁ d₂).mp hface).symm
    exact (h1.trans h12).trans h2.symm
  have hinc := numCycles_mul_swap_of_sameCycle π (by simp) hsame
  have hπ : numCycles π = numCycles M.φ := by
    dsimp [π]; rw [numCycles_insertBefore, numCycles_insertBefore]
  rw [← hπ]
  convert hinc.symm

-- Exact face-splitting properties of addChord!
lemma addChord_properties (d₁ d₂ : D) (hg0 : M.IsGenusZero) (hsimp : M.IsSimple)
    (hface : M.face d₁ = M.face d₂) (hne : d₁ ≠ d₂)
    (hsrc_ne : M.src d₁ ≠ M.src d₂) (hnadj : ¬ M.graph.Adj (M.src d₁) (M.src d₂))
    {k₁ : ℕ} (hk1_pos : 0 < k₁) (hk1_lt : k₁ < M.faceLen (M.face d₁))
    (hk1_eq : (M.φ ^ k₁) d₁ = d₂) :
    (M.addChord d₁ d₂).IsGenusZero ∧
    (M.addChord d₁ d₂).IsSimple ∧
    ∃ (ιV : M.Vert ≃ (M.addChord d₁ d₂).Vert),
      (∀ x : D, ιV (M.src x) = (M.addChord d₁ d₂).src (some (some x))) ∧
      (ιV (M.src d₁) = (M.addChord d₁ d₂).src (some none)) ∧
      (ιV (M.src d₂) = (M.addChord d₁ d₂).src none) ∧
      (∀ u v : M.Vert, (M.addChord d₁ d₂).graph.Adj (ιV u) (ιV v) ↔
        M.graph.Adj u v ∨ (u = M.src d₁ ∧ v = M.src d₂) ∨ (u = M.src d₂ ∧ v = M.src d₁)) ∧
      ((M.addChord d₁ d₂).face none ≠ (M.addChord d₁ d₂).face (some none)) ∧
      ((M.addChord d₁ d₂).faceLen ((M.addChord d₁ d₂).face none) = k₁ + 1) ∧
      ((M.addChord d₁ d₂).faceLen ((M.addChord d₁ d₂).face (some none)) =
        M.faceLen (M.face d₁) - k₁ + 1) ∧
      (∀ j, j < M.faceLen (M.face d₁) - k₁ →
        ((M.addChord d₁ d₂).φ ^ (j + 1)) (some none) = some (some ((M.φ ^ (k₁ + j)) d₁))) ∧
      (∀ (w : ℕ → ℕ),
        (∑ f : (M.addChord d₁ d₂).Face, w ((M.addChord d₁ d₂).faceLen f)) +
          w (M.faceLen (M.face d₁)) =
        (∑ f : M.Face, w (M.faceLen f)) +
          w (k₁ + 1) + w (M.faceLen (M.face d₁) - k₁ + 1)) := by
  have hσ_some : ∀ a b : D, (M.addChord d₁ d₂).σ.SameCycle (some (some a)) (some (some b)) ↔ M.σ.SameCycle a b := by
    intro a b
    change (insertBefore (insertBefore M.σ d₁) (some d₂)).SameCycle (some (some a)) (some (some b)) ↔ _
    rw [insertBefore_sameCycle_some_iff, insertBefore_sameCycle_some_iff]
  have hσ_n : (M.addChord d₁ d₂).src none = (M.addChord d₁ d₂).src (some (some d₂)) :=
    (toOrbit_eq_iff _ _ _).mpr (insertBefore_sameCycle_none _ (some d₂))
  have hσ_sn : (M.addChord d₁ d₂).src (some none) = (M.addChord d₁ d₂).src (some (some d₁)) := by
    apply (toOrbit_eq_iff _ _ _).mpr
    change (insertBefore (insertBefore M.σ d₁) (some d₂)).SameCycle (some none) (some (some d₁))
    rw [insertBefore_sameCycle_some_iff]
    exact insertBefore_sameCycle_none M.σ d₁
  let ιV : M.Vert ≃ (M.addChord d₁ d₂).Vert :=
    Equiv.ofBijective
      (fun u => Quotient.liftOn u (fun x => (M.addChord d₁ d₂).src (some (some x)))
        (fun a b hab => (toOrbit_eq_iff _ _ _).mpr ((hσ_some a b).mpr hab)))
      ⟨fun u v h => by
        induction u using Quotient.ind with
        | _ a =>
          induction v using Quotient.ind with
          | _ b => exact (toOrbit_eq_iff M.σ a b).mpr ((hσ_some a b).mp ((toOrbit_eq_iff _ _ _).mp h)),
       fun u => by
        induction u using Quotient.ind with
        | _ o =>
          rcases o with _ | (_ | x)
          · exact ⟨M.src d₂, hσ_n.symm⟩
          · exact ⟨M.src d₁, hσ_sn.symm⟩
          · exact ⟨M.src x, rfl⟩⟩
  have hιV_src : ∀ x : D, ιV (M.src x) = (M.addChord d₁ d₂).src (some (some x)) := fun _ => rfl
  have hιV_adj : ∀ u v : M.Vert, (M.addChord d₁ d₂).graph.Adj (ιV u) (ιV v) ↔
      M.graph.Adj u v ∨ (u = M.src d₁ ∧ v = M.src d₂) ∨ (u = M.src d₂ ∧ v = M.src d₁) := by
    intro u v
    constructor
    · rintro ⟨hne', o, ho1, ho2⟩
      rcases o with _ | (_ | x)
      · right; right
        have h1 : (M.addChord d₁ d₂).src none = ιV (M.src d₂) := hσ_n
        have h2 : (M.addChord d₁ d₂).dst none = ιV (M.src d₁) := hσ_sn
        exact ⟨ιV.injective (h1.symm.trans ho1) |>.symm, ιV.injective (h2.symm.trans ho2) |>.symm⟩
      · right; left
        have h1 : (M.addChord d₁ d₂).src (some none) = ιV (M.src d₁) := hσ_sn
        have h2 : (M.addChord d₁ d₂).dst (some none) = ιV (M.src d₂) := hσ_n
        exact ⟨ιV.injective (h1.symm.trans ho1) |>.symm, ιV.injective (h2.symm.trans ho2) |>.symm⟩
      · left
        exact ⟨fun h => hne' (congrArg ιV h), x, ιV.injective ho1, ιV.injective ho2⟩
    · rintro (⟨hne', x, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨fun h => hne' (ιV.injective h), some (some x), rfl, rfl⟩
      · exact ⟨fun h => hsrc_ne (ιV.injective h), some none, hσ_sn, hσ_n⟩
      · exact ⟨fun h => hsrc_ne.symm (ιV.injective h), none, hσ_n, hσ_sn⟩
  have hconn' : (M.addChord d₁ d₂).IsConnected := by
    have : Nonempty (M.addChord d₁ d₂).Vert := ⟨ιV (M.src d₁)⟩
    refine ⟨⟨none⟩, ⟨?_⟩⟩
    intro a b
    obtain ⟨u, rfl⟩ := ιV.surjective a
    obtain ⟨v, rfl⟩ := ιV.surjective b
    let f : M.graph →g (M.addChord d₁ d₂).graph :=
      ⟨ιV, fun h => (hιV_adj _ _).mpr (Or.inl h)⟩
    exact (hg0.1.2 u v).map f
  have hg0' : (M.addChord d₁ d₂).IsGenusZero := by
    refine ⟨hconn', ?_⟩
    have hV := M.addChord_V d₁ d₂
    have hF := M.addChord_F d₁ d₂ hne hface
    have hE := M.addChord_E d₁ d₂
    have := hg0.2
    omega
  have hsimp' : (M.addChord d₁ d₂).IsSimple := by
    constructor
    · intro o
      rcases o with _ | (_ | x)
      · intro h; exact hsrc_ne.symm (ιV.injective (hσ_n.symm.trans (h.trans hσ_sn)))
      · intro h; exact hsrc_ne (ιV.injective (hσ_sn.symm.trans (h.trans hσ_n)))
      · intro h; exact hsimp.1 x (ιV.injective h)
    · intro a b hs ht
      rcases a with _ | (_ | x) <;> rcases b with _ | (_ | y)
      · rfl
      · exact (hsrc_ne.symm (ιV.injective (hσ_n.symm.trans (hs.trans hσ_sn)))).elim
      · exfalso; apply hnadj; apply SimpleGraph.Adj.symm
        exact ⟨hsrc_ne.symm, y, (ιV.injective (hσ_n.symm.trans hs)).symm,
          (ιV.injective (hσ_sn.symm.trans ht)).symm⟩
      · exact (hsrc_ne (ιV.injective (hσ_sn.symm.trans (hs.trans hσ_n)))).elim
      · rfl
      · exfalso; apply hnadj
        exact ⟨hsrc_ne, y, (ιV.injective (hσ_sn.symm.trans hs)).symm,
          (ιV.injective (hσ_n.symm.trans ht)).symm⟩
      · exfalso; apply hnadj; apply SimpleGraph.Adj.symm
        exact ⟨hsrc_ne.symm, x, ιV.injective (hs.trans hσ_n),
          ιV.injective (show ιV (M.dst x) = ιV (M.src d₁) from ht.trans hσ_sn)⟩
      · exfalso; apply hnadj
        exact ⟨hsrc_ne, x, ιV.injective (hs.trans hσ_sn),
          ιV.injective (show ιV (M.dst x) = ιV (M.src d₂) from ht.trans hσ_n)⟩
      · exact congrArg (some ∘ some) (hsimp.2 x y (ιV.injective hs) (ιV.injective ht))
  -- Exact analysis of φ' = (M.addChord d₁ d₂).φ!
  let L := M.faceLen (M.face d₁)
  let φ' := (M.addChord d₁ d₂).φ
  have hφ'_step : ∀ x : D, φ' (some (some x)) =
      if M.φ x = d₁ then some none else if M.φ x = d₂ then none else some (some (M.φ x)) := by
    intro x
    rw [show φ' = insertBefore (insertBefore M.φ d₁) (some d₂) * Equiv.swap none (some none) from
      M.addChord_φ d₁ d₂ hne]
    have hsw : Equiv.swap (none : Option (Option D)) (some none) (some (some x)) = some (some x) :=
      Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
    rw [Equiv.Perm.mul_apply, hsw]
    dsimp only [insertBefore]
    by_cases h1 : M.φ x = d₁
    · simp [h1]
    · by_cases h2 : M.φ x = d₂ <;> simp [h1, h2, hne.symm]
  have hφ'_none : φ' none = some (some d₁) := by
    rw [show φ' = _ from M.addChord_φ d₁ d₂ hne]; simp [insertBefore, hne]
  have hφ'_snone : φ' (some none) = some (some d₂) := by
    rw [show φ' = _ from M.addChord_φ d₁ d₂ hne]; simp [insertBefore]
  have hper := (M.faceLen_eq_min_period d₁).1
  have hmin := (M.faceLen_eq_min_period d₁).2
  -- Orbit A: none, d₁, φ d₁, ..., φ^(k₁-1) d₁ (length k₁ + 1)
  have hA_pow : ∀ j, j < k₁ → (φ' ^ (j + 1)) none = some (some ((M.φ ^ j) d₁)) := by
    intro j
    induction j with
    | zero => intro _; simpa using hφ'_none
    | succ j ih =>
      intro hj
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), hφ'_step]
      have hne1 : M.φ ((M.φ ^ j) d₁) ≠ d₁ := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ']; exact hmin (j + 1) (by omega) (by omega)
      have hne2 : M.φ ((M.φ ^ j) d₁) ≠ d₂ := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ', ← hk1_eq]
        intro heq; have := (M.faceLen_pow_eq_iff d₁ (by omega) hk1_lt).mp heq; omega
      simp [hne1, hne2, pow_succ', Equiv.Perm.mul_apply]
  have hA_per : (φ' ^ (k₁ + 1)) none = none := by
    rw [pow_succ', Equiv.Perm.mul_apply]
    have hprev := hA_pow (k₁ - 1) (by omega)
    rw [show k₁ - 1 + 1 = k₁ by omega] at hprev
    rw [hprev, hφ'_step]
    have hhit : M.φ ((M.φ ^ (k₁ - 1)) d₁) = d₂ := by
      rw [← Equiv.Perm.mul_apply, ← pow_succ', show k₁ - 1 + 1 = k₁ by omega]; exact hk1_eq
    simp [hhit, hne.symm]
  have hA_min : ∀ j, 0 < j → j < k₁ + 1 → (φ' ^ j) none ≠ none := by
    intro j hj0 hjl
    have := hA_pow (j - 1) (by omega)
    rw [show j - 1 + 1 = j by omega] at this
    rw [this]; simp
  have hlenA : (M.addChord d₁ d₂).faceLen ((M.addChord d₁ d₂).face none) = k₁ + 1 := by
    obtain ⟨hp, hm⟩ := (M.addChord d₁ d₂).faceLen_eq_min_period none
    have hpos := (M.addChord d₁ d₂).faceLen_pos ((M.addChord d₁ d₂).face none)
    by_contra hne'
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · exact hA_min _ hpos hlt hp
    · exact hm (k₁ + 1) (by omega) hgt hA_per
  -- Orbit B: some none, d₂, φ d₂, ..., φ^(L - k₁ - 1) d₂ (length L - k₁ + 1)
  have hB_pow : ∀ j, j < L - k₁ → (φ' ^ (j + 1)) (some none) = some (some ((M.φ ^ (k₁ + j)) d₁)) := by
    intro j
    induction j with
    | zero => intro _; simpa [hk1_eq] using hφ'_snone
    | succ j ih =>
      intro hj
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), hφ'_step]
      have hne1 : M.φ ((M.φ ^ (k₁ + j)) d₁) ≠ d₁ := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ']; exact hmin (k₁ + j + 1) (by omega) (by omega)
      have hne2 : M.φ ((M.φ ^ (k₁ + j)) d₁) ≠ d₂ := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ', ← hk1_eq]
        intro heq; have := (M.faceLen_pow_eq_iff d₁ (by omega) hk1_lt).mp heq; omega
      rw [if_neg hne1, if_neg hne2]
      congr 2; rw [← Equiv.Perm.mul_apply, ← pow_succ', show k₁ + j + 1 = k₁ + (j + 1) by omega]
  have hB_per : (φ' ^ (L - k₁ + 1)) (some none) = some none := by
    rw [pow_succ', Equiv.Perm.mul_apply]
    have hprev := hB_pow (L - k₁ - 1) (by omega)
    rw [show L - k₁ - 1 + 1 = L - k₁ by omega] at hprev
    rw [hprev, hφ'_step]
    have hhit : M.φ ((M.φ ^ (k₁ + (L - k₁ - 1))) d₁) = d₁ := by
      rw [← Equiv.Perm.mul_apply, ← pow_succ', show k₁ + (L - k₁ - 1) + 1 = L by omega]; exact hper
    simp [hhit]
  have hB_min : ∀ j, 0 < j → j < L - k₁ + 1 → (φ' ^ j) (some none) ≠ some none := by
    intro j hj0 hjl
    have := hB_pow (j - 1) (by omega)
    rw [show j - 1 + 1 = j by omega] at this
    rw [this]; simp
  have hlenB : (M.addChord d₁ d₂).faceLen ((M.addChord d₁ d₂).face (some none)) = L - k₁ + 1 := by
    obtain ⟨hp, hm⟩ := (M.addChord d₁ d₂).faceLen_eq_min_period (some none)
    have hpos := (M.addChord d₁ d₂).faceLen_pos ((M.addChord d₁ d₂).face (some none))
    by_contra hne'
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · exact hB_min _ hpos hlt hp
    · exact hm (L - k₁ + 1) (by omega) hgt hB_per
  have hfA_ne_fB : (M.addChord d₁ d₂).face none ≠ (M.addChord d₁ d₂).face (some none) := by
    intro heq
    obtain ⟨m, _, hm⟩ := exists_pos_pow_eq φ' ((toOrbit_eq_iff φ' _ _).mp heq)
    have hmul : ∀ q : ℕ, (φ' ^ ((k₁ + 1) * q)) none = none := by
      intro q; induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hA_per, ih]
    have hmod : (φ' ^ (m % (k₁ + 1))) none = some none := by
      rw [← hm]
      conv_rhs => rw [← Nat.div_add_mod m (k₁ + 1), add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
    by_cases h0 : m % (k₁ + 1) = 0
    · simp [h0] at hmod
    · have hlt := Nat.mod_lt m (by omega : 0 < k₁ + 1)
      have hs := hA_pow (m % (k₁ + 1) - 1) (by omega)
      rw [show m % (k₁ + 1) - 1 + 1 = m % (k₁ + 1) by omega, hmod] at hs
      cases hs
  -- All other faces f ≠ M.face d₁ are untouched!
  have hother_pow : ∀ x : D, M.face x ≠ M.face d₁ →
      ∀ n : ℕ, (φ' ^ n) (some (some x)) = some (some ((M.φ ^ n) x)) := by
    intro x hx n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, hφ'_step]
      have hne1 : M.φ ((M.φ ^ n) x) ≠ d₁ := by
        intro h; apply hx
        have h1 := congrArg M.face h
        rw [M.face_φ] at h1
        exact (toOrbit_pow M.φ n x).symm.trans h1
      have hne2 : M.φ ((M.φ ^ n) x) ≠ d₂ := by
        intro h; apply hx
        have h1 := (congrArg M.face h).trans hface.symm
        rw [M.face_φ] at h1
        exact (toOrbit_pow M.φ n x).symm.trans h1
      simp [hne1, hne2, pow_succ', Equiv.Perm.mul_apply]
  have hother_same : ∀ x y : D, M.face x ≠ M.face d₁ →
      (φ'.SameCycle (some (some x)) (some (some y)) ↔ M.φ.SameCycle x y) := by
    intro x y hx
    rw [sameCycle_iff_exists_pow, sameCycle_iff_exists_pow]
    constructor
    · rintro ⟨n, hn⟩; rw [hother_pow x hx n] at hn; exact ⟨n, Option.some.inj (Option.some.inj hn)⟩
    · rintro ⟨n, hn⟩; exact ⟨n, by rw [hother_pow x hx n, hn]⟩
  have hother_ne_AB : ∀ x : D, M.face x ≠ M.face d₁ →
      (M.addChord d₁ d₂).face (some (some x)) ≠ (M.addChord d₁ d₂).face none ∧
      (M.addChord d₁ d₂).face (some (some x)) ≠ (M.addChord d₁ d₂).face (some none) := by
    intro x hx
    constructor
    · intro heq
      obtain ⟨n, _, hn⟩ := exists_pos_pow_eq φ' ((toOrbit_eq_iff φ' _ _).mp heq)
      rw [hother_pow x hx n] at hn; cases hn
    · intro heq
      obtain ⟨n, _, hn⟩ := exists_pos_pow_eq φ' ((toOrbit_eq_iff φ' _ _).mp heq)
      rw [hother_pow x hx n] at hn; cases hn
  -- Every dart in M.face d₁ ends up in face none or face (some none).
  have hd1_in_AB : ∀ x : D, M.face x = M.face d₁ →
      (M.addChord d₁ d₂).face (some (some x)) = (M.addChord d₁ d₂).face none ∨
      (M.addChord d₁ d₂).face (some (some x)) = (M.addChord d₁ d₂).face (some none) := by
    intro x hx
    have hsame : M.φ.SameCycle d₁ x := ((toOrbit_eq_iff M.φ x d₁).mp hx).symm
    obtain ⟨m, _, hm⟩ := exists_pos_pow_eq M.φ hsame
    have hmul : ∀ q : ℕ, (M.φ ^ (L * q)) d₁ = d₁ := by
      intro q; induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hper, ih]
    have hmod : (M.φ ^ (m % L)) d₁ = x := by
      rw [← hm]
      conv_rhs => rw [← Nat.div_add_mod m L, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
    have hlt : m % L < L := Nat.mod_lt m (M.faceLen_pos (M.face d₁))
    by_cases hk : m % L < k₁
    · left
      have h1 := hA_pow (m % L) hk
      rw [hmod] at h1
      rw [← h1]; exact toOrbit_pow φ' (m % L + 1) none
    · right
      have h1 := hB_pow (m % L - k₁) (by omega)
      rw [show k₁ + (m % L - k₁) = m % L by omega, hmod] at h1
      rw [← h1]; exact toOrbit_pow φ' (m % L - k₁ + 1) (some none)
  -- Bijection on untouched faces.
  let fA := (M.addChord d₁ d₂).face none
  let fB := (M.addChord d₁ d₂).face (some none)
  have hout_ne : ∀ f : {f : M.Face // f ≠ M.face d₁}, M.face f.1.out ≠ M.face d₁ := fun f => by
    simpa [face, toOrbit] using f.2
  let eF : {f : M.Face // f ≠ M.face d₁} ≃
      {f' : (M.addChord d₁ d₂).Face // f' ≠ fA ∧ f' ≠ fB} :=
    Equiv.ofBijective
      (fun f => ⟨(M.addChord d₁ d₂).face (some (some f.1.out)), hother_ne_AB f.1.out (hout_ne f)⟩)
      ⟨by
        intro f1 f2 h
        apply Subtype.ext
        have hsc := (hother_same f1.1.out f2.1.out (hout_ne f1)).mp
          ((toOrbit_eq_iff φ' _ _).mp (congrArg Subtype.val h))
        have h1 : M.face f1.1.out = f1.1 := Quotient.out_eq f1.1
        have h2 : M.face f2.1.out = f2.1 := Quotient.out_eq f2.1
        rw [← h1, ← h2]
        exact (toOrbit_eq_iff M.φ _ _).mpr hsc,
       by
        rintro ⟨f', hfA, hfB⟩
        induction f' using Quotient.ind with
        | _ o =>
          rcases o with _ | (_ | x)
          · exact (hfA rfl).elim
          · exact (hfB rfl).elim
          · have hx : M.face x ≠ M.face d₁ := fun h => by
              rcases hd1_in_AB x h with h1 | h2
              · exact hfA h1
              · exact hfB h2
            refine ⟨⟨M.face x, hx⟩, Subtype.ext ?_⟩
            have hsame : M.φ.SameCycle (M.face x).out x :=
              (toOrbit_eq_iff M.φ _ _).mp (Quotient.out_eq (M.face x))
            exact (toOrbit_eq_iff φ' _ _).mpr ((hother_same _ x (hout_ne ⟨M.face x, hx⟩)).mpr hsame)⟩
  have heF_len : ∀ f : {f : M.Face // f ≠ M.face d₁},
      (M.addChord d₁ d₂).faceLen (eF f).1 = M.faceLen f.1 := by
    intro f
    have hfx : M.face f.1.out = f.1 := Quotient.out_eq f.1
    let s1 := Finset.univ.filter fun y : D => M.face y = f.1
    let s2 := Finset.univ.filter fun o : Option (Option D) => (M.addChord d₁ d₂).face o = (eF f).1
    have hbij : s2 = s1.image (fun y => some (some y)) := by
      ext o
      simp only [s1, s2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      rcases o with _ | (_ | y)
      · constructor
        · intro h; exact ((eF f).2.1 h.symm).elim
        · rintro ⟨_, _, h⟩; cases h
      · constructor
        · intro h; exact ((eF f).2.2 h.symm).elim
        · rintro ⟨_, _, h⟩; cases h
      · constructor
        · intro h
          have hsc := (hother_same f.1.out y (hout_ne f)).mp ((toOrbit_eq_iff φ' _ _).mp h.symm)
          exact ⟨y, ((toOrbit_eq_iff M.φ _ _).mpr hsc.symm).trans hfx, rfl⟩
        · rintro ⟨z, hz, h⟩; cases h
          have hsc : M.φ.SameCycle f.1.out y :=
            (toOrbit_eq_iff M.φ _ _).mp (hfx.trans hz.symm)
          exact ((toOrbit_eq_iff φ' _ _).mpr ((hother_same f.1.out y (hout_ne f)).mpr hsc)).symm
    dsimp only [faceLen]
    change s2.card = s1.card
    rw [hbij, Finset.card_image_of_injective _ (fun a b h => Option.some.inj (Option.some.inj h))]
  have hsum : ∀ (w : ℕ → ℕ),
      (∑ f : (M.addChord d₁ d₂).Face, w ((M.addChord d₁ d₂).faceLen f)) +
        w (M.faceLen (M.face d₁)) =
      (∑ f : M.Face, w (M.faceLen f)) +
        w (k₁ + 1) + w (M.faceLen (M.face d₁) - k₁ + 1) := by
    intro w
    have hsum1 : ∑ f : M.Face, w (M.faceLen f) =
        w (M.faceLen (M.face d₁)) +
        ∑ f : {f : M.Face // f ≠ M.face d₁}, w (M.faceLen f.1) := by
      rw [← Finset.add_sum_erase Finset.univ (fun f => w (M.faceLen f)) (Finset.mem_univ (M.face d₁))]
      congr 1
      rw [Finset.sum_subtype (Finset.univ.erase (M.face d₁))
        (p := fun f => f ≠ M.face d₁) (fun x => by simp)]
    have hsum2 : ∑ f' : (M.addChord d₁ d₂).Face, w ((M.addChord d₁ d₂).faceLen f') =
        w ((M.addChord d₁ d₂).faceLen fA) + w ((M.addChord d₁ d₂).faceLen fB) +
        ∑ f' : {f' : (M.addChord d₁ d₂).Face // f' ≠ fA ∧ f' ≠ fB},
          w ((M.addChord d₁ d₂).faceLen f'.1) := by
      have hfB_mem : fB ∈ (Finset.univ : Finset (M.addChord d₁ d₂).Face).erase fA :=
        Finset.mem_erase.mpr ⟨hfA_ne_fB.symm, Finset.mem_univ fB⟩
      rw [← Finset.add_sum_erase Finset.univ (fun f' => w ((M.addChord d₁ d₂).faceLen f')) (Finset.mem_univ fA),
        ← Finset.add_sum_erase _ (fun f' => w ((M.addChord d₁ d₂).faceLen f')) hfB_mem, ← add_assoc]
      congr 1
      rw [Finset.sum_subtype ((Finset.univ.erase fA).erase fB)
        (p := fun f' => f' ≠ fA ∧ f' ≠ fB) (fun x => by simp [and_comm])]
    have hsum_eq : ∑ f' : {f' : (M.addChord d₁ d₂).Face // f' ≠ fA ∧ f' ≠ fB},
          w ((M.addChord d₁ d₂).faceLen f'.1) =
        ∑ f : {f : M.Face // f ≠ M.face d₁}, w (M.faceLen f.1) := by
      rw [← Equiv.sum_comp eF]
      exact Finset.sum_congr rfl (fun f _ => by rw [heF_len f])
    rw [hsum1, hsum2, hsum_eq]
    dsimp only [fA, fB]
    rw [hlenA, hlenB]
    dsimp only [L]
    omega
  refine ⟨hg0', hsimp', ιV, hιV_src, hσ_sn.symm, hσ_n.symm, hιV_adj, hfA_ne_fB, hlenA, hlenB, hB_pow, hsum⟩

end
end DartMap

-- ============================================================================
-- Section 4: Minor Contraction, Simplification, and Triangulation
-- ============================================================================

namespace Triangulate
noncomputable section
open scoped Classical
open PermCycles GridDartMap DartMap

-- Helper: contracting connected fibers of a surjection onto V preserves genus 0.
lemma contract_partition {V : Type} [Fintype V] (hV2 : 2 ≤ Fintype.card V)
    {D : Type} [Fintype D] (M : DartMap D) (hg0 : M.IsGenusZero)
    (q : M.Vert → V) (hq_surj : Function.Surjective q)
    (hfib : ∀ v : V, (M.graph.induce {u : M.Vert | q u = v}).Connected) :
    ∃ (D' : Type) (_ : Fintype D') (M' : DartMap D'),
      M'.IsGenusZero ∧
      ∃ (e : V ≃ M'.Vert),
        ∀ a b : M.Vert, M.graph.Adj a b → q a ≠ q b → M'.graph.Adj (e (q a)) (e (q b)) := by
  generalize hn : M.V = n
  induction n using Nat.strong_induction_on generalizing D with
  | h n ih =>
    by_cases hinj : Function.Injective q
    · let e : V ≃ M.Vert := (Equiv.ofBijective q ⟨hinj, hq_surj⟩).symm
      have heq : ∀ u : M.Vert, e (q u) = u := fun u =>
        (Equiv.ofBijective q ⟨hinj, hq_surj⟩).symm_apply_apply u
      exact ⟨D, inferInstance, M, hg0, e, fun a b hab _ => by rw [heq a, heq b]; exact hab⟩
    · have hex_pair : ∃ u₁ u₂ : M.Vert, u₁ ≠ u₂ ∧ q u₁ = q u₂ := by
        by_contra h
        push Not at h
        exact hinj (fun a b hab => by_contra fun hne => h a b hne hab)
      obtain ⟨u₁, u₂, hu_ne, hu_q⟩ := hex_pair
      let v₀ := q u₁
      obtain ⟨w⟩ := (hfib v₀).preconnected ⟨u₁, rfl⟩ ⟨u₂, hu_q.symm⟩
      have hex_adj : ∃ a b : M.Vert, a ≠ b ∧ q a = v₀ ∧ q b = v₀ ∧ M.graph.Adj a b := by
        cases w with
        | nil => exact (hu_ne rfl).elim
        | @cons _ y _ hadj _ =>
          exact ⟨u₁, y.1, fun h => hadj.ne (Subtype.ext h), rfl, y.2, hadj⟩
      obtain ⟨a₀, b₀, hab_ne, hqa₀, hqb₀, hadj₀⟩ := hex_adj
      obtain ⟨_, d, hd_src, hd_dst⟩ := hadj₀
      have hd_ne : M.src d ≠ M.dst d := by rw [hd_src, hd_dst]; exact hab_ne
      have hq_d : q (M.src d) = q (M.dst d) := by rw [hd_src, hd_dst, hqa₀, hqb₀]
      -- Show 4 ≤ Fintype.card D using 3 distinct vertices in M.
      have hcard4 : 4 ≤ Fintype.card D := by
        have hex_v : ∃ v₁ : V, v₁ ≠ v₀ := by
          by_contra hall; push Not at hall
          have hle : Fintype.card V ≤ 1 := by
            have := Fintype.card_le_of_injective (fun v : V => (⟨v, hall v⟩ : ({v₀} : Set V)))
              (fun x y h => congrArg Subtype.val h)
            simpa using this
          omega
        obtain ⟨v₁, hv₁⟩ := hex_v
        obtain ⟨c₀, hqc₀⟩ := hq_surj v₁
        have h3V : 3 ≤ Fintype.card M.Vert := by
          have hsub : ({a₀, b₀, c₀} : Finset M.Vert).card ≤ Fintype.card M.Vert := Finset.card_le_univ _
          have hca : c₀ ≠ a₀ := fun h => hv₁ (by rw [← hqc₀, h, hqa₀])
          have hcb : c₀ ≠ b₀ := fun h => hv₁ (by rw [← hqc₀, h, hqb₀])
          have hc : ({a₀, b₀, c₀} : Finset M.Vert).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hcb.symm]
            · simp [hab_ne, hca.symm]
          omega
        have hleD : Fintype.card M.Vert ≤ Fintype.card D :=
          Fintype.card_le_of_surjective M.src (fun u => by
            induction u using Quotient.ind with | _ x => exact ⟨x, rfl⟩)
        have h2E := M.two_mul_E
        omega
      obtain ⟨hconn₁, hV₁, hF₁, hE₁, p, hp_surj, hp_src, hp_eq⟩ :=
        M.contractEdge_properties d hg0.1 hd_ne hcard4
      let M₁ := M.contractEdge d
      have hg0₁ : M₁.IsGenusZero := ⟨hconn₁, by have := hg0.2; dsimp only [M₁]; omega⟩
      let q₁ : M₁.Vert → V := fun u => q (Classical.choose (hp_surj u))
      have hq₁_comp : ∀ u : M.Vert, q₁ (p u) = q u := by
        intro u
        have hpu : p (Classical.choose (hp_surj (p u))) = p u :=
          Classical.choose_spec (hp_surj (p u))
        rcases (hp_eq _ _).mp hpu with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact congrArg q h
        · dsimp [q₁]; rw [h1, h2]; exact hq_d
        · dsimp [q₁]; rw [h1, h2]; exact hq_d.symm
      have hq₁_surj : Function.Surjective q₁ := fun v => by
        obtain ⟨u, hu⟩ := hq_surj v
        exact ⟨p u, (hq₁_comp u).trans hu⟩
      have hadj_push : ∀ x y : M.Vert, M.graph.Adj x y → p x ≠ p y → M₁.graph.Adj (p x) (p y) := by
        intro x y hxy hpne
        obtain ⟨_, e, hes, het⟩ := hxy
        have he_ne : e ≠ d ∧ e ≠ M.α d := by
          constructor
          · rintro rfl; exact hpne ((hp_eq x y).mpr (Or.inr (Or.inl ⟨hes.symm, het.symm⟩)))
          · rintro rfl
            exact hpne ((hp_eq x y).mpr (Or.inr (Or.inr
              ⟨by simpa [dst] using hes.symm, by simpa [dst, M.α_sq] using het.symm⟩)))
        refine ⟨hpne, ⟨e, he_ne⟩, (hp_src ⟨e, he_ne⟩).symm.trans (congrArg p hes), ?_⟩
        have hα : M₁.α ⟨e, he_ne⟩ = ⟨M.α e,
            ⟨fun h => he_ne.2 (M.α.injective (h.trans (M.α_sq d).symm)),
             fun h => he_ne.1 (M.α.injective h)⟩⟩ := rfl
        change M₁.src (M₁.α ⟨e, he_ne⟩) = p y
        rw [hα, ← hp_src]
        exact congrArg p het
      have hfib₁ : ∀ v : V, (M₁.graph.induce {u : M₁.Vert | q₁ u = v}).Connected := by
        intro v
        have hne : Nonempty {u : M₁.Vert | q₁ u = v} := by
          obtain ⟨⟨x, hx⟩⟩ := (hfib v).nonempty
          exact ⟨⟨p x, (hq₁_comp x).trans hx⟩⟩
        refine ⟨?_⟩
        rintro ⟨u, hu⟩ ⟨w, hw⟩
        obtain ⟨x, rfl⟩ := hp_surj u
        obtain ⟨y, rfl⟩ := hp_surj w
        have hx : q x = v := (hq₁_comp x).symm.trans hu
        have hy : q y = v := (hq₁_comp y).symm.trans hw
        obtain ⟨wk⟩ := (hfib v).preconnected ⟨x, hx⟩ ⟨y, hy⟩
        have liftWalk : ∀ {s t : {z : M.Vert | q z = v}},
            (M.graph.induce {z : M.Vert | q z = v}).Walk s t →
            (M₁.graph.induce {z : M₁.Vert | q₁ z = v}).Reachable
              ⟨p s.1, (hq₁_comp s.1).trans s.2⟩ ⟨p t.1, (hq₁_comp t.1).trans t.2⟩ := by
          intro s t wk'
          induction wk' with
          | nil => exact .rfl
          | @cons a b c hab _ ihw =>
            by_cases hpab : p a.1 = p b.1
            · have heq : (⟨p a.1, (hq₁_comp a.1).trans a.2⟩ : {z : M₁.Vert | q₁ z = v}) =
                  ⟨p b.1, (hq₁_comp b.1).trans b.2⟩ := Subtype.ext hpab
              rw [heq]; exact ihw
            · have hadj' : (M₁.graph.induce {z : M₁.Vert | q₁ z = v}).Adj
                  ⟨p a.1, (hq₁_comp a.1).trans a.2⟩ ⟨p b.1, (hq₁_comp b.1).trans b.2⟩ :=
                hadj_push a.1 b.1 hab hpab
              exact hadj'.reachable.trans ihw
        exact liftWalk wk
      obtain ⟨D', hF', M', hg0', e, he⟩ :=
        ih M₁.V (by dsimp only [M₁]; omega) M₁ hg0₁ q₁ hq₁_surj hfib₁ rfl
      refine ⟨D', hF', M', hg0', e, fun a b hab hqne => ?_⟩
      have hpne : p a ≠ p b := fun h => hqne (by rw [← hq₁_comp a, ← hq₁_comp b, h])
      have h1 := he (p a) (p b) (hadj_push a b hab hpne) (by rw [hq₁_comp, hq₁_comp]; exact hqne)
      rwa [hq₁_comp, hq₁_comp] at h1

theorem exists_genusZero_of_minorModel {V : Type} [Fintype V] {G : SimpleGraph V}
    (hV3 : 3 ≤ Fintype.card V) {r : ℕ}
    (MM : MinorModel G (GridGraph (2 * r + 1) (2 * r + 1))) :
    ∃ (D : Type) (_ : Fintype D) (M : DartMap D),
      M.IsGenusZero ∧
      ∃ (e : V ≃ M.Vert), ∀ u v : V, G.Adj u v → M.graph.Adj (e u) (e v) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let n := 2 * r + 1
  have hn : 1 ≤ n := by omega
  obtain ⟨B, hB_sub, hB_conn, hB_disj, hB_cover⟩ :=
    BranchPartition.extend (GridGraph n n) (gridGraph_connected n n)
      MM.branch MM.branch_connected MM.branches_disjoint
  obtain ⟨q₀, hq₀_surj, hq₀_iff⟩ :=
    BranchPartition.quotient (GridGraph n n) B hB_conn hB_disj hB_cover
  let M₀ := gridMap n n
  let gV : M₀.Vert ≃ Fin (n + 1) × Fin (n + 1) := gridVertEquiv hn
  let q : M₀.Vert → V := q₀ ∘ gV
  have hq_surj : Function.Surjective q := hq₀_surj.comp gV.surjective
  have hfib : ∀ v : V, (M₀.graph.induce {u : M₀.Vert | q u = v}).Connected := by
    intro v
    let iso : M₀.graph.induce {u : M₀.Vert | q u = v} ≃g (GridGraph n n).induce (B v) :=
      { toFun := fun u => ⟨gV u.1, (hq₀_iff (gV u.1) v).mp u.2⟩
        invFun := fun w => ⟨gV.symm w.1, by
          show q₀ (gV (gV.symm w.1)) = v
          rw [gV.apply_symm_apply]
          exact (hq₀_iff w.1 v).mpr w.2⟩
        left_inv := fun u => Subtype.ext (gV.symm_apply_apply u.1)
        right_inv := fun w => Subtype.ext (gV.apply_symm_apply w.1)
        map_rel_iff' := fun {a b} => (gridMap_graph_iso hn a.1 b.1).symm }
    exact iso.connected_iff.mpr (hB_conn v)
  obtain ⟨D', hF', M', hg0', e, he⟩ :=
    contract_partition (by omega) M₀ (gridMap_isGenusZero hn hn) q hq_surj hfib
  refine ⟨D', hF', M', hg0', e, fun u v huv => ?_⟩
  obtain ⟨a, ha, b, hb, hab⟩ := MM.adjacency u v huv
  have hqa : q (gV.symm a) = u := by
    show q₀ (gV (gV.symm a)) = u
    rw [gV.apply_symm_apply]
    exact (hq₀_iff a u).mpr (hB_sub u ha)
  have hqb : q (gV.symm b) = v := by
    show q₀ (gV (gV.symm b)) = v
    rw [gV.apply_symm_apply]
    exact (hq₀_iff b v).mpr (hB_sub v hb)
  have hadj₀ : M₀.graph.Adj (gV.symm a) (gV.symm b) :=
    (gridMap_graph_iso hn (gV.symm a) (gV.symm b)).mpr (by simpa [gV] using hab)
  have h1 := he (gV.symm a) (gV.symm b) hadj₀ (by rw [hqa, hqb]; exact huv.ne)
  rwa [hqa, hqb] at h1

-- Removing all self-loops and parallel edges preserves genus 0, vertex set, and simple graph.
theorem exists_simple_genusZero {D : Type} [Fintype D] (M : DartMap D)
    (hg0 : M.IsGenusZero) (hV3 : 3 ≤ M.V) :
    ∃ (D' : Type) (_ : Fintype D') (M' : DartMap D'),
      M'.IsGenusZero ∧ M'.IsSimple ∧
      ∃ (e : M.Vert ≃ M'.Vert), ∀ u v : M.Vert, M.graph.Adj u v ↔ M'.graph.Adj (e u) (e v) := by
  generalize hk : Fintype.card D = k
  induction k using Nat.strong_induction_on generalizing D with
  | h k ih =>
    by_cases hsimp : M.IsSimple
    · exact ⟨D, inferInstance, M, hg0, hsimp, Equiv.refl _, fun _ _ => Iff.rfl⟩
    · have hex_red : ∃ d : D, M.src d = M.dst d ∨
          ∃ e : D, e ≠ d ∧ e ≠ M.α d ∧ M.src e = M.src d ∧ M.dst e = M.dst d := by
        by_contra hno
        push Not at hno
        apply hsimp
        refine ⟨fun d => (hno d).1, fun d₁ d₂ hs ht => ?_⟩
        by_contra hne
        by_cases hα : d₂ = M.α d₁
        · exact (hno d₁).1 (hs.trans (by rw [hα]; rfl))
        · exact (hno d₁).2 d₂ (Ne.symm hne) hα hs.symm ht.symm
      obtain ⟨d, hkeep⟩ := hex_red
      obtain ⟨hg0₁, ι, _, hι_adj⟩ := M.deleteEdge_redundant d hg0 hkeep (by omega)
      have hcard_lt : Fintype.card {x : D // x ≠ d ∧ x ≠ M.α d} < k := by
        have := M.contractEdge_card d; omega
      have hV₁ : 3 ≤ (M.deleteEdge d).V := by
        rw [DartMap.V, numCycles_eq_card, Fintype.card_congr ι]
        rw [DartMap.V, numCycles_eq_card] at hV3
        exact hV3
      obtain ⟨D', hF', M', hg0', hsimp', e', he'⟩ :=
        ih _ hcard_lt (M.deleteEdge d) hg0₁ hV₁ rfl
      refine ⟨D', hF', M', hg0', hsimp', ι.symm.trans e', fun u v => ?_⟩
      change M.graph.Adj u v ↔ M'.graph.Adj (e' (ι.symm u)) (e' (ι.symm v))
      rw [← he' (ι.symm u) (ι.symm v), hι_adj (ι.symm u) (ι.symm v),
        ι.apply_symm_apply, ι.apply_symm_apply]

-- Face potential for triangulation induction.
def facePot (L : ℕ) : ℕ := if L ≤ 3 then 0 else 3 ^ (L - 3)

def mapPot {D : Type} [Fintype D] (M : DartMap D) : ℕ :=
  ∑ f : M.Face, facePot (M.faceLen f)

lemma addLeaf_sum_faceWeight {D : Type} [Fintype D] (M : DartMap D) (d : D)
    (ιF : M.Face ≃ (M.addLeaf d).Face)
    (hlen_ne : ∀ f : M.Face, f ≠ M.face d → (M.addLeaf d).faceLen (ιF f) = M.faceLen f)
    (hlen_eq : (M.addLeaf d).faceLen (ιF (M.face d)) = M.faceLen (M.face d) + 2)
    (w : ℕ → ℕ) :
    (∑ f' : (M.addLeaf d).Face, w ((M.addLeaf d).faceLen f')) + w (M.faceLen (M.face d)) =
      (∑ f : M.Face, w (M.faceLen f)) + w (M.faceLen (M.face d) + 2) := by
  rw [← Equiv.sum_comp ιF]
  rw [← Finset.add_sum_erase Finset.univ (fun f => w ((M.addLeaf d).faceLen (ιF f)))
    (Finset.mem_univ (M.face d))]
  rw [← Finset.add_sum_erase Finset.univ (fun f => w (M.faceLen f))
    (Finset.mem_univ (M.face d))]
  have hrest : ∑ f ∈ Finset.univ.erase (M.face d), w ((M.addLeaf d).faceLen (ιF f)) =
      ∑ f ∈ Finset.univ.erase (M.face d), w (M.faceLen f) :=
    Finset.sum_congr rfl fun f hf => by rw [hlen_ne f (Finset.mem_erase.mp hf).1]
  rw [hlen_eq, hrest]
  omega

-- Every simple genus-0 dart map with V >= 3 embeds into a simple triangulation!
theorem exists_triangulation_containing {D : Type} [Fintype D] (M : DartMap D)
    (hg0 : M.IsGenusZero) (hsimp : M.IsSimple) (hV3 : 3 ≤ M.V) :
    ∃ (D' : Type) (_ : Fintype D') (T : DartMap D'),
      T.IsTriangulation ∧
      ∃ (ι : M.Vert ↪ T.Vert), ∀ u v : M.Vert, M.graph.Adj u v → T.graph.Adj (ι u) (ι v) := by
  generalize hp : mapPot M = P
  induction P using Nat.strong_induction_on generalizing D with
  | h P ih =>
    by_cases hall : ∀ f : M.Face, M.faceLen f ≤ 3
    · exact ⟨D, inferInstance, M, M.isTriangulation_of_faceLen_le_three hg0 hsimp hV3 hall,
        Function.Embedding.refl _, fun _ _ h => h⟩
    · push Not at hall
      obtain ⟨f₀, hf₀⟩ := hall
      -- Pick a dart d₀ on face f₀.
      have hex_d0 : ∃ d₀ : D, M.face d₀ = f₀ := by
        induction f₀ using Quotient.ind with | _ x => exact ⟨x, rfl⟩
      obtain ⟨d₀, hd₀_face⟩ := hex_d0
      let L := M.faceLen f₀
      have hL4 : 4 ≤ L := hf₀
      -- Helper: one reduction step lowers mapPot strictly while embedding M.Vert into M'.Vert.
      suffices hstep : ∃ (D₁ : Type) (_ : Fintype D₁) (M₁ : DartMap D₁),
          M₁.IsGenusZero ∧ M₁.IsSimple ∧ 3 ≤ M₁.V ∧ mapPot M₁ < mapPot M ∧
          ∃ (ι₁ : M.Vert ↪ M₁.Vert), ∀ u v : M.Vert, M.graph.Adj u v → M₁.graph.Adj (ι₁ u) (ι₁ v) by
        obtain ⟨D₁, hF₁, M₁, hg0₁, hsimp₁, hV₁, hpot₁, ι₁, hι₁⟩ := hstep
        obtain ⟨D', hF', T, hT, ι₂, hι₂⟩ := ih (mapPot M₁) (by omega) M₁ hg0₁ hsimp₁ hV₁ rfl
        exact ⟨D', hF', T, hT, ι₁.trans ι₂, fun u v h => hι₂ _ _ (hι₁ u v h)⟩
      -- Case 1: L >= 6 -> addLeaf + 1 addChord at distance 4.
      by_cases hL6 : 6 ≤ L
      · have hex_d' : ∃ d' : D, M.face d' = f₀ ∧ M.src d' ≠ M.src ((M.φ ^ 3) d') := by
          by_cases h03 : M.src d₀ ≠ M.src ((M.φ ^ 3) d₀)
          · exact ⟨d₀, hd₀_face, h03⟩
          · push Not at h03
            refine ⟨M.φ d₀, (M.face_φ d₀).trans hd₀_face, ?_⟩
            intro h14
            have hsrc : M.src d₀ = M.src ((M.φ ^ 3) d₀) := h03
            have hdst : M.dst d₀ = M.dst ((M.φ ^ 3) d₀) := by
              rw [← M.src_φ d₀, ← M.src_φ ((M.φ ^ 3) d₀)]
              have heq : M.φ ((M.φ ^ 3) d₀) = (M.φ ^ 3) (M.φ d₀) := by
                rw [← Equiv.Perm.mul_apply, ← pow_succ', ← Equiv.Perm.mul_apply, ← pow_succ]
              rw [heq]; exact h14
            have hd_eq : d₀ = (M.φ ^ 3) d₀ := hsimp.2 d₀ ((M.φ ^ 3) d₀) hsrc hdst
            have h30 := (M.faceLen_pow_eq_iff d₀ (i := 0) (j := 3) (by rw [hd₀_face]; omega)
              (by rw [hd₀_face]; omega)).mp (by simpa using hd_eq)
            omega
        obtain ⟨d', hd'_face, hd'_ne3⟩ := hex_d'
        have hLd' : M.faceLen (M.face d') = L := by rw [hd'_face]
        let M₁ := M.addLeaf d'
        obtain ⟨hg0₁, hsimp₁, ιV₁, ιF₁, hιV₁_src, hιV₁_ne, hιV₁_adj, hw₁_adj,
          hιF₁_face, hφ₁_n, _, hlen₁_ne, hlen₁_eq⟩ := M.addLeaf_properties d' hg0 hsimp
        have hpot₁ : mapPot M₁ + facePot L = mapPot M + facePot (L + 2) := by
          simpa [mapPot, hLd'] using addLeaf_sum_faceWeight M d' ιF₁ hlen₁_ne hlen₁_eq facePot
        let d₂ : Option (Option D) := some (some ((M.φ ^ 3) d'))
        have hface₁ : M₁.face none = M₁.face d₂ := by
          rw [hφ₁_n, ← hιF₁_face ((M.φ ^ 3) d')]
          exact congrArg ιF₁ (toOrbit_pow M.φ 3 d').symm
        have hpow₁ : (M₁.φ ^ 4) none = d₂ := M.addLeaf_φ_pow d' 3 (by omega)
        have hsrc_ne₁ : M₁.src none ≠ M₁.src d₂ := by
          rw [← hιV₁_src]; exact (hιV₁_ne _).symm
        have hnadj₁ : ¬ M₁.graph.Adj (M₁.src none) (M₁.src d₂) := by
          rw [← hιV₁_src, hw₁_adj]; exact hd'_ne3.symm
        have hlen₁_n : M₁.faceLen (M₁.face none) = L + 2 := by
          rw [hφ₁_n, hlen₁_eq, hLd']
        let M₂ := M₁.addChord none d₂
        obtain ⟨hg0₂, hsimp₂, ιV₂, _, _, _, hιV₂_adj, _, _, _, _, hsum₂⟩ :=
          M₁.addChord_properties none d₂ hg0₁ hsimp₁ hface₁ (by simp [d₂]) hsrc_ne₁ hnadj₁
            (k₁ := 4) (by omega) (by rw [hlen₁_n]; omega) hpow₁
        have hpot₂ : mapPot M₂ + facePot (L + 2) =
            mapPot M₁ + facePot 5 + facePot (L - 1) := by
          have h := hsum₂ facePot
          rw [hlen₁_n, show L + 2 - 4 + 1 = L - 1 by omega] at h
          exact h
        have hdrop : facePot 5 + facePot (L - 1) < facePot L := by
          have hp5 : facePot 5 = 9 := by decide
          have hpL1 : facePot (L - 1) = 3 ^ (L - 4) := by
            simp [facePot, show ¬ (L - 1 ≤ 3) by omega, show L - 1 - 3 = L - 4 by omega]
          have hpL : facePot L = 3 ^ (L - 3) := by
            simp [facePot, show ¬ (L ≤ 3) by omega]
          have h3eq : 3 ^ (L - 3) = 3 * 3 ^ (L - 4) := by
            rw [show L - 3 = (L - 4) + 1 by omega, pow_succ, mul_comm]
          have h9le : 9 ≤ 3 ^ (L - 4) := by
            calc 9 = 3 ^ 2 := by norm_num
              _ ≤ 3 ^ (L - 4) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have hV₂ : 3 ≤ M₂.V := by
          rw [M₁.addChord_V, M.addLeaf_V]; omega
        exact ⟨_, inferInstance, M₂, hg0₂, hsimp₂, hV₂, by omega,
          ιV₁.trans ιV₂.toEmbedding,
          fun u v huv => (hιV₂_adj _ _).mpr (Or.inl (hιV₁_adj u v huv))⟩
      -- Case 2 & 3: L ∈ {4, 5}.
      · have hL45 : L = 4 ∨ L = 5 := by omega
        -- Check whether any distance-2 vertices coincide around f₀.
        by_cases hrep : ∃ i : ℕ, i < L ∧ M.src ((M.φ ^ i) d₀) = M.src ((M.φ ^ (i + 2)) d₀)
        · -- Case 2: distance-2 repeat -> degree-1 vertex at y = φ d', addChord y (φ^3 d')!
          obtain ⟨i, _, hi⟩ := hrep
          let d' := (M.φ ^ i) d₀
          have hd'_face : M.face d' = f₀ := (toOrbit_pow M.φ i d₀).trans hd₀_face
          have hLd' : M.faceLen (M.face d') = L := by rw [hd'_face]
          have hsrc02 : M.src d' = M.src ((M.φ ^ 2) d') := by
            rw [add_comm, pow_add, Equiv.Perm.mul_apply] at hi
            exact hi
          let y := M.φ d'
          let z := (M.φ ^ 2) d'
          let u := (M.φ ^ 3) d'
          have hy_α : y = M.α d' := by
            apply hsimp.2
            · exact M.src_φ d'
            · change M.dst (M.φ d') = M.src (M.α (M.α d'))
              rw [M.α_sq, ← M.src_φ (M.φ d')]
              have h2 : M.φ (M.φ d') = (M.φ ^ 2) d' := by simp [pow_succ, Equiv.Perm.mul_apply]
              rw [h2]; exact hsrc02.symm
          have hσy : M.σ y = y := by
            have : M.φ d' = M.σ (M.α d') := rfl
            rw [← hy_α] at this
            exact this.symm
          have huniq_y : ∀ w : D, M.src w = M.src y → w = y := fun w hw =>
            fix_orbit_unique M.σ hσy ((toOrbit_eq_iff M.σ y w).mp hw.symm)
          have hy_face : M.face y = f₀ := (M.face_φ d').trans hd'_face
          have hu_face : M.face u = f₀ := (toOrbit_pow M.φ 3 d').trans hd'_face
          have hface_yu : M.face y = M.face u := hy_face.trans hu_face.symm
          have hyu_pow : (M.φ ^ 2) y = u := by
            dsimp [y, u]; rw [← Equiv.Perm.mul_apply, ← pow_succ]
          have hy_ne_u : y ≠ u := by
            intro h
            have h13 := (M.faceLen_pow_eq_iff d' (i := 1) (j := 3) (by rw [hLd']; omega)
              (by rw [hLd']; omega)).mp (by simpa [y, u] using h)
            omega
          have hsrc_yu : M.src y ≠ M.src u := fun h => hy_ne_u (huniq_y u h.symm).symm
          have hnadj_yu : ¬ M.graph.Adj (M.src y) (M.src u) := by
            rintro ⟨_, w, hws, hwt⟩
            have hwy : w = y := huniq_y w hws
            subst hwy
            have hdst_y : M.dst y = M.src z := by
              rw [hy_α, dst, M.α_sq]; exact hsrc02
            have hdst_z : M.dst z = M.src u := by
              rw [← M.src_φ z]; rfl
            exact hsimp.1 z (hdst_y.symm.trans (hwt.trans hdst_z.symm))
          let M₁ := M.addChord y u
          obtain ⟨hg0₁, hsimp₁, ιV₁, _, _, _, hιV₁_adj, _, _, _, _, hsum₁⟩ :=
            M.addChord_properties y u hg0 hsimp hface_yu hy_ne_u hsrc_yu hnadj_yu
              (k₁ := 2) (by omega) (by rw [hy_face]; omega) hyu_pow
          have hpot₁ : mapPot M₁ + facePot L = mapPot M + facePot 3 + facePot (L - 1) := by
            have h := hsum₁ facePot
            rw [hy_face] at h
            change mapPot M₁ + facePot L = mapPot M + facePot 3 + facePot (L - 2 + 1) at h
            rw [show L - 2 + 1 = L - 1 by omega] at h
            exact h
          have hdrop : facePot 3 + facePot (L - 1) < facePot L := by
            rcases hL45 with hL | hL <;> simp [hL, facePot]
          have hV₁ : 3 ≤ M₁.V := by rw [M.addChord_V]; omega
          exact ⟨_, inferInstance, M₁, hg0₁, hsimp₁, hV₁, by omega,
            ιV₁.toEmbedding, fun a b hab => (hιV₁_adj a b).mpr (Or.inl hab)⟩
        · -- Case 3: L ∈ {4, 5}, no distance-2 repeat -> v 0, v 1, v 2, v 3 pairwise distinct!
          push Not at hrep
          let v : ℕ → M.Vert := fun j => M.src ((M.φ ^ j) d₀)
          have hper : (M.φ ^ L) d₀ = d₀ := by
            simpa [L, hd₀_face] using (M.faceLen_eq_min_period d₀).1
          have hne_adj : ∀ j : ℕ, v j ≠ v (j + 1) := by
            intro j
            have hdst : M.dst ((M.φ ^ j) d₀) = v (j + 1) := by
              rw [← M.src_φ ((M.φ ^ j) d₀)]; simp [v, pow_succ', Equiv.Perm.mul_apply]
            rw [← hdst]; exact hsimp.1 _
          have hv01 : v 0 ≠ v 1 := hne_adj 0
          have hv12 : v 1 ≠ v 2 := hne_adj 1
          have hv23 : v 2 ≠ v 3 := hne_adj 2
          have hv02 : v 0 ≠ v 2 := hrep 0 (by omega)
          have hv13 : v 1 ≠ v 3 := hrep 1 (by omega)
          have hv03 : v 0 ≠ v 3 := by
            rcases hL45 with hL | hL
            · have hv4 : v 4 = v 0 := by simp [v, ← hL, hper]
              rw [← hv4]; exact (hne_adj 3).symm
            · have hv5 : v 5 = v 0 := by simp [v, ← hL, hper]
              rw [← hv5]; exact (hrep 3 (by omega)).symm
          -- Step 1: M₁ := M.addLeaf d₀ (leaf vertex w₁, face length L + 2).
          let M₁ := M.addLeaf d₀
          obtain ⟨hg0₁, hsimp₁, ιV₁, ιF₁, hιV₁_src, hιV₁_ne, hιV₁_adj, hw₁_adj,
            hιF₁_face, hφ₁_n, _, hlen₁_ne, hlen₁_eq⟩ := M.addLeaf_properties d₀ hg0 hsimp
          have hLd0 : M.faceLen (M.face d₀) = L := by rw [hd₀_face]
          have hpot₁ : mapPot M₁ + facePot L = mapPot M + facePot (L + 2) := by
            simpa [mapPot, hLd0] using addLeaf_sum_faceWeight M d₀ ιF₁ hlen₁_ne hlen₁_eq facePot
          have hlen₁_n : M₁.faceLen (M₁.face none) = L + 2 := by rw [hφ₁_n, hlen₁_eq, hLd0]
          have hpow₁ : ∀ j, j < L → (M₁.φ ^ (j + 1)) none = some (some ((M.φ ^ j) d₀)) :=
            fun j hj => M.addLeaf_φ_pow d₀ j (by omega)
          -- Step 2: M₂ := M₁.addChord none (some (some (M.φ d₀))) (k₁ = 2 -> splits L+2 into 3 and L+1).
          let c₁ : Option (Option D) := some (some ((M.φ ^ 1) d₀))
          have hface₁ : M₁.face none = M₁.face c₁ := by
            rw [hφ₁_n, ← hιF₁_face]
            exact congrArg ιF₁ (toOrbit_pow M.φ 1 d₀).symm
          let M₂ := M₁.addChord none c₁
          obtain ⟨hg0₂, hsimp₂, ιV₂, hιV₂_src, hιV₂_sn, _, hιV₂_adj, _, _, hlen₂B, hpow₂, hsum₂⟩ :=
            M₁.addChord_properties none c₁ hg0₁ hsimp₁ hface₁ (by simp [c₁])
              (by rw [← hιV₁_src]; exact (hιV₁_ne _).symm)
              (by rw [← hιV₁_src, hw₁_adj]; exact hv01.symm)
              (k₁ := 2) (by omega) (by rw [hlen₁_n]; omega) (hpow₁ 1 (by omega))
          have hlen₂_sn : M₂.faceLen (M₂.face (some none)) = L + 1 := by
            rw [hlen₂B, hlen₁_n]; omega
          have hpot₂ : mapPot M₂ + facePot (L + 2) =
              mapPot M₁ + facePot 3 + facePot (L + 1) := by
            have h := hsum₂ facePot
            rw [hlen₁_n] at h
            simpa [mapPot, show L + 2 - 2 + 1 = L + 1 by omega] using h
          -- Step 3: M₃ := M₂.addChord (some none) (some (some (some (some ((M.φ ^ 2) d₀))))) (k₁ = 2 -> 3 and L).
          let c₂ := some (some (some (some ((M.φ ^ 2) d₀))))
          have hpow₂_2 : (M₂.φ ^ 2) (some none) = c₂ := by
            have h := hpow₂ 1 (by rw [hlen₁_n]; omega)
            rw [hpow₁ 2 (by omega)] at h
            exact h
          have hpow₂_3 : (M₂.φ ^ 3) (some none) = some (some (some (some ((M.φ ^ 3) d₀)))) := by
            have h := hpow₂ 2 (by rw [hlen₁_n]; omega)
            rw [hpow₁ 3 (by omega)] at h
            exact h
          have hface₂ : M₂.face (some none) = M₂.face c₂ := by
            rw [← hpow₂_2]; exact (toOrbit_pow M₂.φ 2 (some none)).symm
          have hsrc₂_sn : M₂.src (some none) = ιV₂ (M₁.src none) := hιV₂_sn.symm
          have hsrc₂_c2 : M₂.src c₂ = ιV₂ (ιV₁ (v 2)) := by
            rw [← hιV₂_src, ← hιV₁_src]
          have hnadj₂ : ¬ M₂.graph.Adj (M₂.src (some none)) (M₂.src c₂) := by
            rw [hsrc₂_sn, hsrc₂_c2, hιV₂_adj]
            rintro (hadj | ⟨_, h2⟩ | ⟨h1, _⟩)
            · exact hv02.symm ((hw₁_adj (v 2)).mp hadj)
            · rw [← hιV₁_src] at h2; exact hv12 (ιV₁.injective h2).symm
            · rw [← hιV₁_src] at h1; exact (hιV₁_ne _ h1.symm).elim
          let M₃ := M₂.addChord (some none) c₂
          obtain ⟨hg0₃, hsimp₃, ιV₃, hιV₃_src, hιV₃_sn, _, hιV₃_adj, _, _, hlen₃B, hpow₃, hsum₃⟩ :=
            M₂.addChord_properties (some none) c₂ hg0₂ hsimp₂ hface₂ (by simp [c₂])
              (by rw [hsrc₂_sn, hsrc₂_c2]; intro h; exact (hιV₁_ne _ (ιV₂.injective h).symm).elim)
              hnadj₂ (k₁ := 2) (by omega) (by rw [hlen₂_sn]; omega) hpow₂_2
          have hlen₃_sn : M₃.faceLen (M₃.face (some none)) = L := by
            rw [hlen₃B, hlen₂_sn]; omega
          have hpot₃ : mapPot M₃ + facePot (L + 1) =
              mapPot M₂ + facePot 3 + facePot L := by
            have h := hsum₃ facePot
            rw [hlen₂_sn, show L + 1 - 2 + 1 = L by omega] at h
            exact h
          -- Step 4: M₄ := M₃.addChord (some none) (some^6 ((M.φ ^ 3) d₀)) (k₁ = 2 -> 3 and L-1).
          let c₃ := some (some (some (some (some (some ((M.φ ^ 3) d₀))))))
          have hpow₃_2 : (M₃.φ ^ 2) (some none) = c₃ := by
            have h := hpow₃ 1 (by rw [hlen₂_sn]; omega)
            rw [hpow₂_3] at h
            exact h
          have hface₃ : M₃.face (some none) = M₃.face c₃ := by
            rw [← hpow₃_2]; exact (toOrbit_pow M₃.φ 2 (some none)).symm
          have hsrc₃_sn : M₃.src (some none) = ιV₃ (ιV₂ (M₁.src none)) := by
            rw [← hιV₃_sn, hsrc₂_sn]
          have hsrc₃_c3 : M₃.src c₃ = ιV₃ (ιV₂ (ιV₁ (v 3))) := by
            rw [← hιV₃_src, ← hιV₂_src, ← hιV₁_src]
          have hnadj₃ : ¬ M₃.graph.Adj (M₃.src (some none)) (M₃.src c₃) := by
            rw [hsrc₃_sn, hsrc₃_c3, hιV₃_adj]
            rintro (hadj | ⟨_, h2⟩ | ⟨h1, _⟩)
            · rw [hιV₂_adj] at hadj
              rcases hadj with hadj1 | ⟨_, h2⟩ | ⟨h1, _⟩
              · exact hv03.symm ((hw₁_adj (v 3)).mp hadj1)
              · rw [← hιV₁_src] at h2; exact hv13 (ιV₁.injective h2).symm
              · rw [← hιV₁_src] at h1; exact (hιV₁_ne _ h1.symm).elim
            · rw [hsrc₂_c2] at h2; exact hv23 (ιV₁.injective (ιV₂.injective h2)).symm
            · rw [hsrc₂_c2] at h1; exact (hιV₁_ne _ (ιV₂.injective h1).symm).elim
          let M₄ := M₃.addChord (some none) c₃
          obtain ⟨hg0₄, hsimp₄, ιV₄, _, _, _, hιV₄_adj, _, _, _, _, hsum₄⟩ :=
            M₃.addChord_properties (some none) c₃ hg0₃ hsimp₃ hface₃ (by simp [c₃])
              (by rw [hsrc₃_sn, hsrc₃_c3]; intro h; exact (hιV₁_ne _ (ιV₂.injective (ιV₃.injective h)).symm).elim)
              hnadj₃ (k₁ := 2) (by omega) (by rw [hlen₃_sn]; omega) hpow₃_2
          have hpot₄ : mapPot M₄ + facePot L =
              mapPot M₃ + facePot 3 + facePot (L - 1) := by
            have h := hsum₄ facePot
            rw [hlen₃_sn] at h
            simpa [mapPot, show L - 2 + 1 = L - 1 by omega] using h
          have hdrop : facePot 3 + facePot 3 + facePot 3 + facePot (L - 1) < facePot L := by
            rcases hL45 with hL | hL <;> simp [hL, facePot]
          have hV₄ : 3 ≤ M₄.V := by
            rw [M₃.addChord_V, M₂.addChord_V, M₁.addChord_V, M.addLeaf_V]; omega
          exact ⟨_, inferInstance, M₄, hg0₄, hsimp₄, hV₄, by omega,
            ((ιV₁.trans ιV₂.toEmbedding).trans ιV₃.toEmbedding).trans ιV₄.toEmbedding,
            fun a b hab =>
              (hιV₄_adj _ _).mpr (Or.inl ((hιV₃_adj _ _).mpr (Or.inl
                ((hιV₂_adj _ _).mpr (Or.inl (hιV₁_adj a b hab))))))⟩

end
end Triangulate

-- ============================================================================
-- Section 5: Homology Exactness, Contractible Edge Lemma, and Contraction
-- ============================================================================

namespace DartMap
noncomputable section
open scoped Classical
open PermCycles

-- Part 5A: Discrete Homology Exactness on Genus-0 Dart Maps (im δ = ker ∂)

section Homology

variable {D : Type} [Fintype D] (M : DartMap D)

omit [Fintype D] in
lemma face_α_eq_face_σ (d : D) : M.face (M.α d) = M.face (M.σ d) := by
  have h : M.φ (M.α d) = M.σ d := by simp [DartMap.φ, M.α_sq]
  rw [← h, M.face_φ]

omit [Fintype D] in
lemma src_σ_pow (k : ℕ) (d : D) : M.src ((M.σ ^ k) d) = M.src d :=
  toOrbit_pow M.σ k d

omit [Fintype D] in
lemma face_φ_pow (k : ℕ) (d : D) : M.face ((M.φ ^ k) d) = M.face d :=
  toOrbit_pow M.φ k d

def C1 : Submodule ℝ (D → ℝ) where
  carrier := {c : D → ℝ | ∀ d, c (M.α d) = - c d}
  add_mem' ha hb d := by simp [ha d, hb d]; ring
  zero_mem' d := by simp
  smul_mem' r _ ha d := by simp [ha d]

def cobdry : (M.Face → ℝ) →ₗ[ℝ] C1 M where
  toFun g := ⟨fun d => g (M.face d) - g (M.face (M.α d)), fun d => by
    simp only [M.α_sq]; ring⟩
  map_add' g₁ g₂ := Subtype.ext (funext fun d => by
    change (g₁ (M.face d) + g₂ (M.face d)) - (g₁ (M.face (M.α d)) + g₂ (M.face (M.α d))) =
      (g₁ (M.face d) - g₁ (M.face (M.α d))) + (g₂ (M.face d) - g₂ (M.face (M.α d)))
    ring)
  map_smul' r g := Subtype.ext (funext fun d => by
    change r * g (M.face d) - r * g (M.face (M.α d)) =
      r * (g (M.face d) - g (M.face (M.α d)))
    ring)

def bdry : C1 M →ₗ[ℝ] (M.Vert → ℝ) where
  toFun c v := ∑ d ∈ Finset.univ.filter (fun d => M.src d = v), c.1 d
  map_add' c₁ c₂ := by ext v; exact Finset.sum_add_distrib
  map_smul' r c := by ext v; exact (Finset.mul_sum _ _ _).symm

lemma bdry_cobdry (g : M.Face → ℝ) : bdry M (cobdry M g) = 0 := by
  ext v
  change ∑ d ∈ Finset.univ.filter (fun d => M.src d = v),
      (g (M.face d) - g (M.face (M.α d))) = 0
  have hrew : ∀ d : D, g (M.face d) - g (M.face (M.α d)) =
      g (M.face d) - g (M.face (M.σ d)) := fun d => by rw [M.face_α_eq_face_σ d]
  simp_rw [hrew, Finset.sum_sub_distrib]
  have hbij : ∑ d ∈ Finset.univ.filter (fun d => M.src d = v), g (M.face (M.σ d)) =
      ∑ d ∈ Finset.univ.filter (fun d => M.src d = v), g (M.face d) := by
    refine Finset.sum_bij (fun d _ => M.σ d) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      rw [M.src_σ]; exact hd
    · intro a _ b _ h; exact M.σ.injective h
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      refine ⟨M.σ⁻¹ d, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← M.src_σ (M.σ⁻¹ d)]; simpa using hd
    · intro _ _; rfl
  rw [hbij, sub_self]

lemma finrank_ker_cobdry_le_one (hconn : M.IsConnected) :
    Module.finrank ℝ (LinearMap.ker (cobdry M)) ≤ 1 := by
  obtain ⟨d₀⟩ := hconn.1
  have hconst : ∀ g : M.Face → ℝ, cobdry M g = 0 → ∀ f : M.Face, g f = g (M.face d₀) := by
    intro g hg
    have hα : ∀ x : D, g (M.face (M.α x)) = g (M.face x) := fun x => by
      have hx : g (M.face x) - g (M.face (M.α x)) = 0 :=
        congrArg (fun c : C1 M => c.1 x) hg
      linarith
    have hσ : ∀ x : D, g (M.face (M.σ x)) = g (M.face x) := fun x => by
      rw [← M.face_α_eq_face_σ x, hα x]
    have hσ_pow : ∀ (n : ℕ) (x : D), g (M.face ((M.σ ^ n) x)) = g (M.face x) := by
      intro n; induction n with
      | zero => intro x; rfl
      | succ n ih => intro x; rw [pow_succ', Equiv.Perm.mul_apply, hσ, ih]
    have hsrc : ∀ x y : D, M.src x = M.src y → g (M.face x) = g (M.face y) := by
      intro x y hxy
      obtain ⟨k, hk⟩ := (sameCycle_iff_exists_pow M.σ x y).mp ((toOrbit_eq_iff M.σ x y).mp hxy)
      rw [← hk, hσ_pow]
    have hwalk : ∀ {u v : M.Vert}, M.graph.Walk u v →
        ∀ x y : D, M.src x = u → M.src y = v → g (M.face x) = g (M.face y) := by
      intro u v w
      induction w with
      | nil => intro x y hx hy; exact hsrc x y (hx.trans hy.symm)
      | @cons a b c hadj _ ih =>
        intro x y hx hy
        obtain ⟨_, e, hes, het⟩ := hadj
        have h1 : g (M.face x) = g (M.face e) := hsrc x e (hx.trans hes.symm)
        have h2 : g (M.face e) = g (M.face (M.α e)) := (hα e).symm
        have h3 : g (M.face (M.α e)) = g (M.face y) := ih (M.α e) y het hy
        exact h1.trans (h2.trans h3)
    intro f
    induction f using Quotient.ind with
    | _ x =>
      obtain ⟨w⟩ := hconn.2 (M.src x) (M.src d₀)
      exact hwalk w x d₀ rfl rfl
  let eval0 : LinearMap.ker (cobdry M) →ₗ[ℝ] ℝ :=
    { toFun := fun g => g.1 (M.face d₀)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective eval0 := by
    intro g₁ g₂ h
    apply Subtype.ext; ext f
    rw [hconst g₁.1 (LinearMap.mem_ker.mp g₁.2) f,
      hconst g₂.1 (LinearMap.mem_ker.mp g₂.2) f]
    exact h
  calc Module.finrank ℝ (LinearMap.ker (cobdry M))
      ≤ Module.finrank ℝ ℝ := LinearMap.finrank_le_finrank_of_injective hinj
    _ = 1 := Module.finrank_self ℝ

lemma finrank_C1_le_E : Module.finrank ℝ (C1 M) ≤ M.E := by
  let evalOut : C1 M →ₗ[ℝ] (CycleOrbit M.α → ℝ) :=
    { toFun := fun c e => c.1 e.out
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hα_same : ∀ x y : D, M.α.SameCycle x y → y = x ∨ y = M.α x := by
    intro x y hxy
    obtain ⟨k, hk⟩ := (sameCycle_iff_exists_pow M.α x y).mp hxy
    subst hk
    clear hxy
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      rcases ih with h | h
      · exact Or.inr (congrArg M.α h)
      · exact Or.inl (by rw [h, M.α_sq])
  have hinj : Function.Injective evalOut := by
    intro c₁ c₂ h
    ext d
    have hout : c₁.1 (toOrbit M.α d).out = c₂.1 (toOrbit M.α d).out :=
      congrFun h (toOrbit M.α d)
    have hsc : M.α.SameCycle d (toOrbit M.α d).out :=
      (toOrbit_eq_iff M.α d _).mp (Quotient.out_eq (toOrbit M.α d)).symm
    rcases hα_same d _ hsc with h1 | h1
    · rw [h1] at hout; exact hout
    · rw [h1, c₁.2 d, c₂.2 d] at hout; linarith
  have hcardE : Fintype.card (CycleOrbit M.α) = M.E := by
    have hsum : Fintype.card D = ∑ e : CycleOrbit M.α,
        (Finset.univ.filter fun d : D => toOrbit M.α d = e).card := by
      simpa using (Finset.card_eq_sum_card_fiberwise (f := toOrbit M.α)
        (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _))
    have hfiber : ∀ e : CycleOrbit M.α,
        (Finset.univ.filter fun d : D => toOrbit M.α d = e).card = 2 := by
      intro e
      have hset : (Finset.univ.filter fun d : D => toOrbit M.α d = e) = {e.out, M.α e.out} := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hd
          have hsc : M.α.SameCycle e.out d :=
            (toOrbit_eq_iff M.α _ d).mp ((Quotient.out_eq e).trans hd.symm)
          exact hα_same e.out d hsc
        · rintro (rfl | rfl)
          · exact Quotient.out_eq e
          · rw [toOrbit_apply]; exact Quotient.out_eq e
      rw [hset, Finset.card_insert_of_notMem (by simp [(M.α_ne e.out).symm]), Finset.card_singleton]
    simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
    have h2E := M.two_mul_E
    omega
  calc Module.finrank ℝ (C1 M)
      ≤ Module.finrank ℝ (CycleOrbit M.α → ℝ) := LinearMap.finrank_le_finrank_of_injective hinj
    _ = Fintype.card (CycleOrbit M.α) := by simp
    _ = M.E := hcardE

def elemChain (d : D) : C1 M :=
  ⟨fun x => (if x = d then 1 else 0) - (if x = M.α d then 1 else 0), fun x => by
    have h1 : M.α x = d ↔ x = M.α d :=
      ⟨fun h => by rw [← h, M.α_sq], fun h => by rw [h, M.α_sq]⟩
    have h2 : M.α x = M.α d ↔ x = d := M.α.injective.eq_iff
    simp only [h1, h2]; ring⟩

lemma bdry_elemChain (d : D) (v : M.Vert) :
    bdry M (elemChain M d) v = (if M.src d = v then 1 else 0) - (if M.dst d = v then 1 else 0) := by
  change ∑ x ∈ Finset.univ.filter (fun x => M.src x = v),
      ((if x = d then (1 : ℝ) else 0) - (if x = M.α d then 1 else 0)) = _
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, DartMap.dst]
  rfl

lemma finrank_range_bdry_ge (hconn : M.IsConnected) :
    M.V - 1 ≤ Module.finrank ℝ (LinearMap.range (bdry M)) := by
  obtain ⟨d₀⟩ := hconn.1
  let v₀ := M.src d₀
  let sumMap : (M.Vert → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f => ∑ v : M.Vert, f v
      map_add' := fun _ _ => Finset.sum_add_distrib
      map_smul' := fun r f => by simpa using (Finset.mul_sum Finset.univ f r).symm }
  have hex_walk : ∀ {u v : M.Vert}, M.graph.Walk u v → ∃ c : C1 M,
      bdry M c = fun x => (if u = x then (1 : ℝ) else 0) - (if v = x then 1 else 0) := by
    intro u v w
    induction w with
    | nil => exact ⟨0, by ext x; simp⟩
    | @cons a b c hadj _ ih =>
      obtain ⟨_, e, hes, het⟩ := hadj
      obtain ⟨c₁, hc₁⟩ := ih
      refine ⟨elemChain M e + c₁, ?_⟩
      ext x
      rw [map_add, Pi.add_apply, bdry_elemChain, hc₁, hes, het]
      ring
  have hle : LinearMap.ker sumMap ≤ LinearMap.range (bdry M) := by
    intro f hf
    have hsum0 : ∑ v : M.Vert, f v = 0 := LinearMap.mem_ker.mp hf
    have hchoice : ∀ v : M.Vert, ∃ c : C1 M,
        bdry M c = fun x => (if v₀ = x then (1 : ℝ) else 0) - (if v = x then 1 else 0) :=
      fun v => let ⟨w⟩ := hconn.2 v₀ v; hex_walk w
    choose cs hcs using hchoice
    refine ⟨∑ v : M.Vert, (- f v) • cs v, ?_⟩
    rw [map_sum]
    ext x
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, hcs]
    calc ∑ v : M.Vert, (-f v) * ((if v₀ = x then (1 : ℝ) else 0) - (if v = x then 1 else 0))
        = (∑ v : M.Vert, (-f v) * (if v₀ = x then (1 : ℝ) else 0)) -
          (∑ v : M.Vert, (-f v) * (if v = x then (1 : ℝ) else 0)) := by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun v _ => by ring
      _ = (-(∑ v : M.Vert, f v)) * (if v₀ = x then (1 : ℝ) else 0) - (-f x) := by
            congr 1
            · rw [← Finset.sum_mul, Finset.sum_neg_distrib]
            · simp
      _ = f x := by rw [hsum0]; ring
  have hsurj : Function.Surjective sumMap := fun r => by
    refine ⟨fun x => if x = v₀ then r else 0, ?_⟩
    change ∑ x : M.Vert, (if x = v₀ then r else 0) = r
    simp
  have hrange_top : LinearMap.range sumMap = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrk := LinearMap.finrank_range_add_finrank_ker sumMap
  rw [hrange_top, finrank_top] at hrk
  have hdimV : Module.finrank ℝ (M.Vert → ℝ) = M.V := by
    rw [DartMap.V, numCycles_eq_card]; simp
  have hdimR : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  have hmono : Module.finrank ℝ (LinearMap.ker sumMap) ≤
      Module.finrank ℝ (LinearMap.range (bdry M)) := Submodule.finrank_mono hle
  omega

theorem exists_face_potential (hg0 : M.IsGenusZero)
    (c : D → ℝ) (hanti : ∀ d, c (M.α d) = - c d)
    (hbdry : ∀ v : M.Vert, ∑ d ∈ Finset.univ.filter (fun d => M.src d = v), c d = 0) :
    ∃ g : M.Face → ℝ, ∀ d : D, g (M.face d) - g (M.face (M.α d)) = c d := by
  have hle : LinearMap.range (cobdry M) ≤ LinearMap.ker (bdry M) := by
    rintro _ ⟨g, rfl⟩
    exact LinearMap.mem_ker.mpr (bdry_cobdry M g)
  have hrk_cob := LinearMap.finrank_range_add_finrank_ker (cobdry M)
  have hrk_bd := LinearMap.finrank_range_add_finrank_ker (bdry M)
  have hdimF : Module.finrank ℝ (M.Face → ℝ) = M.F := by
    rw [DartMap.F, numCycles_eq_card]; simp
  have hker_cob := finrank_ker_cobdry_le_one M hg0.1
  have hC1 := finrank_C1_le_E M
  have hrange_bd := finrank_range_bdry_ge M hg0.1
  have hV_pos : 1 ≤ M.V := by
    obtain ⟨d₀⟩ := hg0.1.1
    rw [DartMap.V, numCycles_eq_card]
    exact Fintype.card_pos_iff.mpr ⟨M.src d₀⟩
  have heuler := hg0.2
  have hfin_ge : Module.finrank ℝ (LinearMap.ker (bdry M)) ≤
      Module.finrank ℝ (LinearMap.range (cobdry M)) := by omega
  have heq : LinearMap.range (cobdry M) = LinearMap.ker (bdry M) :=
    Submodule.eq_of_le_of_finrank_le hle hfin_ge
  have hmem : (⟨c, hanti⟩ : C1 M) ∈ LinearMap.range (cobdry M) := by
    rw [heq]
    exact LinearMap.mem_ker.mpr (funext hbdry)
  obtain ⟨g, hg⟩ := hmem
  exact ⟨g, fun d => congrArg (fun x : C1 M => x.1 d) hg⟩

end Homology

-- Part 5B: Vertex Degrees, Triangulation Star Structure, and Contractible Edge Lemma

section TriangulationStar

variable {D : Type} [Fintype D] (T : DartMap D)

def vertDeg (v : T.Vert) : ℕ :=
  (Finset.univ.filter fun d : D => T.src d = v).card

def incident (v : T.Vert) (f : T.Face) : Prop :=
  ∃ d : D, T.src d = v ∧ T.face d = f

lemma vertDeg_pos (v : T.Vert) : 0 < T.vertDeg v := by
  induction v using Quotient.ind with
  | _ d =>
    change 0 < T.vertDeg (T.src d)
    exact Finset.card_pos.mpr ⟨d, by simp⟩

lemma vertDeg_eq_min_period (d : D) :
    (T.σ ^ T.vertDeg (T.src d)) d = d ∧
    ∀ k : ℕ, 0 < k → k < T.vertDeg (T.src d) → (T.σ ^ k) d ≠ d := by
  obtain ⟨k, hk0, hkeq, hkmin⟩ := exists_minimal_pos_pow T.σ (Equiv.Perm.SameCycle.refl T.σ d)
  have hmul : ∀ q : ℕ, (T.σ ^ (k * q)) d = d := by
    intro q; induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hkeq, ih]
  have hbij : (Finset.univ.filter fun x : D => T.src x = T.src d) =
      (Finset.range k).image (fun i => (T.σ ^ i) d) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hx
      have hsame : T.σ.SameCycle d x := ((toOrbit_eq_iff T.σ x d).mp hx).symm
      obtain ⟨m, _, hm⟩ := exists_pos_pow_eq T.σ hsame
      refine ⟨m % k, Nat.mod_lt m hk0, ?_⟩
      rw [← hm]
      conv_rhs => rw [← Nat.div_add_mod m k, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
    · rintro ⟨i, _, rfl⟩
      exact toOrbit_pow T.σ i d
  have hinj : Set.InjOn (fun i => (T.σ ^ i) d) (Finset.range k : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hdiff : (T.σ ^ (j - i)) d = d := by
        apply (T.σ ^ i).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, show i + (j - i) = j by omega]
        exact hij.symm
      exact (hkmin (j - i) (by omega) (by omega)).1 hdiff
    · have hdiff : (T.σ ^ (i - j)) d = d := by
        apply (T.σ ^ j).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, show j + (i - j) = i by omega]
        exact hij
      exact (hkmin (i - j) (by omega) (by omega)).1 hdiff
  have hcard : T.vertDeg (T.src d) = k := by
    dsimp only [vertDeg]
    rw [hbij, Finset.card_image_of_injOn hinj, Finset.card_range]
  rw [hcard]
  exact ⟨hkeq, fun j hj0 hjk => (hkmin j hj0 hjk).1⟩

lemma vertDeg_pow_eq_iff (d : D) {i j : ℕ}
    (hi : i < T.vertDeg (T.src d)) (hj : j < T.vertDeg (T.src d)) :
    (T.σ ^ i) d = (T.σ ^ j) d ↔ i = j := by
  constructor
  · intro heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hdiff : (T.σ ^ (j - i)) d = d := by
        apply (T.σ ^ i).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, show i + (j - i) = j by omega]
        exact heq.symm
      exact (T.vertDeg_eq_min_period d).2 (j - i) (by omega) (by omega) hdiff
    · have hdiff : (T.σ ^ (i - j)) d = d := by
        apply (T.σ ^ j).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, show j + (i - j) = i by omega]
        exact heq
      exact (T.vertDeg_eq_min_period d).2 (i - j) (by omega) (by omega) hdiff
  · rintro rfl; rfl

omit [Fintype D] in
lemma tri_φ_cubed (hT : T.IsTriangulation) (d : D) : T.φ (T.φ (T.φ d)) = d := by
  have h := hT.2.2 d
  simpa [pow_succ', Equiv.Perm.mul_apply] using h

omit [Fintype D] in
lemma tri_φ_sq_σ (hT : T.IsTriangulation) (d : D) : (T.φ ^ 2) (T.σ d) = T.α d := by
  have h1 : T.φ (T.α d) = T.σ d := by simp [DartMap.φ, T.α_sq]
  rw [← h1, ← Equiv.Perm.mul_apply, ← pow_succ]
  exact hT.2.2 (T.α d)

lemma tri_faceLen_eq_three (hT : T.IsTriangulation) (hV3 : 3 ≤ T.V) (f : T.Face) :
    T.faceLen f = 3 := by
  have hge := T.faceLen_ge_three hT.1.1 hT.2.1 hV3 f
  induction f using Quotient.ind with
  | _ d =>
    change T.faceLen (T.face d) = 3
    change 3 ≤ T.faceLen (T.face d) at hge
    by_contra hne
    have hgt : 3 < T.faceLen (T.face d) := by omega
    exact (T.faceLen_eq_min_period d).2 3 (by omega) hgt (hT.2.2 d)

lemma tri_face_darts (hT : T.IsTriangulation) (d x : D) (hx : T.face x = T.face d) :
    x = d ∨ x = T.φ d ∨ x = (T.φ ^ 2) d := by
  have hsame : T.φ.SameCycle d x := ((toOrbit_eq_iff T.φ x d).mp hx).symm
  obtain ⟨m, _, hm⟩ := exists_pos_pow_eq T.φ hsame
  have hmul : ∀ q : ℕ, (T.φ ^ (3 * q)) d = d := by
    intro q; induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hT.2.2 d, ih]
  have hmod : (T.φ ^ (m % 3)) d = x := by
    rw [← hm]
    conv_rhs => rw [← Nat.div_add_mod m 3, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
  have hlt : m % 3 < 3 := Nat.mod_lt m (by omega)
  interval_cases h : m % 3
  · left; simpa [h] using hmod.symm
  · right; left; simpa [h] using hmod.symm
  · right; right; simpa [h] using hmod.symm

omit [Fintype D] in
lemma tri_face_verts_ne (hT : T.IsTriangulation) (d : D) :
    T.src d ≠ T.dst d ∧ T.dst d ≠ T.dst (T.φ d) ∧ T.dst (T.φ d) ≠ T.src d := by
  have h1 : T.src d ≠ T.dst d := hT.2.1.1 d
  have h2 : T.src (T.φ d) ≠ T.dst (T.φ d) := hT.2.1.1 (T.φ d)
  rw [T.src_φ] at h2
  have h3 : T.src ((T.φ ^ 2) d) ≠ T.dst ((T.φ ^ 2) d) := hT.2.1.1 ((T.φ ^ 2) d)
  have hs2 : T.src ((T.φ ^ 2) d) = T.dst (T.φ d) := by
    rw [← T.src_φ (T.φ d)]; rfl
  have ht2 : T.dst ((T.φ ^ 2) d) = T.src d := by
    rw [← T.src_φ ((T.φ ^ 2) d)]
    have : T.φ ((T.φ ^ 2) d) = d := by rw [← Equiv.Perm.mul_apply, ← pow_succ']; exact hT.2.2 d
    rw [this]
  rw [hs2, ht2] at h3
  exact ⟨h1, h2, h3⟩

lemma tri_face_ne_α (hT : T.IsTriangulation) (d : D) : T.face d ≠ T.face (T.α d) := by
  intro heq
  rcases tri_face_darts T hT d (T.α d) heq.symm with h | h | h
  · exact T.α_ne d h
  · have hsrc := congrArg T.src h
    rw [T.src_φ] at hsrc
    have hdst := congrArg T.dst h
    have h1 : T.dst (T.α d) = T.src d := by simp [DartMap.dst, T.α_sq]
    rw [h1] at hdst
    exact (tri_face_verts_ne T hT d).2.2 hdst.symm
  · have hsrc := congrArg T.src h
    have hs2 : T.src ((T.φ ^ 2) d) = T.dst (T.φ d) := by rw [← T.src_φ (T.φ d)]; rfl
    rw [hs2] at hsrc
    exact (tri_face_verts_ne T hT d).2.1 hsrc

lemma tri_vertDeg_ge_two (hT : T.IsTriangulation) (v : T.Vert) : 2 ≤ T.vertDeg v := by
  induction v using Quotient.ind with
  | _ d =>
    change 2 ≤ T.vertDeg (T.src d)
    have hpos := T.vertDeg_pos (T.src d)
    by_contra hlt
    have h1 : T.vertDeg (T.src d) = 1 := by omega
    have hσd : T.σ d = d := by simpa [h1] using (T.vertDeg_eq_min_period d).1
    have hα : (T.φ ^ 2) d = T.α d := by simpa [hσd] using tri_φ_sq_σ T hT d
    have hloop : T.src (T.φ d) = T.dst (T.φ d) := by
      rw [T.src_φ, ← T.src_φ (T.φ d)]
      change T.dst d = T.src ((T.φ ^ 2) d)
      rw [hα]; rfl
    exact hT.2.1.1 (T.φ d) hloop

lemma tri_vertDeg_ge_three (hT : T.IsTriangulation) (hV4 : 4 ≤ T.V) (v : T.Vert) :
    3 ≤ T.vertDeg v := by
  induction v using Quotient.ind with
  | _ d₀ =>
    change 3 ≤ T.vertDeg (T.src d₀)
    have hge2 := tri_vertDeg_ge_two T hT (T.src d₀)
    by_contra hlt
    have h2 : T.vertDeg (T.src d₀) = 2 := by omega
    let d₁ := T.σ d₀
    have hd1_ne : d₁ ≠ d₀ := (T.vertDeg_eq_min_period d₀).2 1 (by omega) (by omega)
    have hσd1 : T.σ d₁ = d₀ := by
      have h := (T.vertDeg_eq_min_period d₀).1
      rw [h2] at h; simpa [d₁, pow_succ', Equiv.Perm.mul_apply] using h
    let e₀ := T.φ d₀
    let e₁ := T.φ d₁
    have hφ2_d0 : (T.φ ^ 2) d₀ = T.α d₁ := by
      simpa [hσd1] using tri_φ_sq_σ T hT d₁
    have hφ2_d1 : (T.φ ^ 2) d₁ = T.α d₀ := by
      simpa [d₁] using tri_φ_sq_σ T hT d₀
    have he0_eq : e₀ = T.α e₁ := by
      apply hT.2.1.2
      · rw [T.src_φ]
        change T.dst d₀ = T.dst e₁
        rw [← T.src_φ e₁]
        change T.dst d₀ = T.src ((T.φ ^ 2) d₁)
        rw [hφ2_d1]; rfl
      · change T.dst e₀ = T.src (T.α (T.α e₁))
        rw [T.α_sq, T.src_φ, ← T.src_φ e₀]
        change T.src ((T.φ ^ 2) d₀) = T.dst d₁
        rw [hφ2_d0]; rfl
    -- Now the 3 vertices {src d₀, dst d₀, dst d₁} are closed under adjacency!
    have hσ_αd0 : T.σ (T.α d₀) = e₀ := by simp [e₀, DartMap.φ]
    have hσ_e0 : T.σ e₀ = T.α d₀ := by
      rw [he0_eq]; change T.φ e₁ = T.α d₀
      exact hφ2_d1
    have hσ_αd1 : T.σ (T.α d₁) = e₁ := by simp [e₁, DartMap.φ]
    have hσ_e1 : T.σ e₁ = T.α d₁ := by
      have he1_eq : e₁ = T.α e₀ := by rw [he0_eq, T.α_sq]
      rw [he1_eq]; change T.φ e₀ = T.α d₁
      exact hφ2_d0
    have horb_2 : ∀ {a b : D}, T.σ a = b → T.σ b = a → ∀ x : D, T.src x = T.src a → x = a ∨ x = b := by
      intro a b hab hba x hx
      obtain ⟨m, _, hm⟩ := exists_pos_pow_eq T.σ ((toOrbit_eq_iff T.σ x a).mp hx).symm
      have hpow : ∀ n : ℕ, (T.σ ^ n) a = a ∨ (T.σ ^ n) a = b := by
        intro n; induction n with
        | zero => exact Or.inl rfl
        | succ n ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          rcases ih with h | h
          · exact Or.inr (by rw [h, hab])
          · exact Or.inl (by rw [h, hba])
      rw [← hm]; exact hpow m
    have hclosed : ∀ {a b : T.Vert}, T.graph.Walk a b →
        (a = T.src d₀ ∨ a = T.dst d₀ ∨ a = T.dst d₁) →
        (b = T.src d₀ ∨ b = T.dst d₀ ∨ b = T.dst d₁) := by
      intro a b w
      induction w with
      | nil => exact id
      | @cons u z _ hadj _ ih =>
        intro hu; apply ih
        obtain ⟨_, x, hxu, hxz⟩ := hadj
        rcases hu with rfl | rfl | rfl
        · rcases horb_2 (rfl : T.σ d₀ = d₁) hσd1 x hxu with rfl | rfl
          · exact Or.inr (Or.inl hxz.symm)
          · exact Or.inr (Or.inr hxz.symm)
        · rcases horb_2 hσ_αd0 hσ_e0 x hxu with rfl | rfl
          · exact Or.inl (by simpa [DartMap.dst, T.α_sq] using hxz.symm)
          · right; right
            rw [← hxz, ← T.src_φ e₀]
            change T.src ((T.φ ^ 2) d₀) = T.dst d₁
            rw [hφ2_d0]; rfl
        · rcases horb_2 hσ_αd1 hσ_e1 x hxu with rfl | rfl
          · left
            rw [← hxz]; change T.src (T.α (T.α d₁)) = T.src d₀
            rw [T.α_sq]; exact T.src_σ d₀
          · right; left
            rw [← hxz, ← T.src_φ e₁]
            change T.src ((T.φ ^ 2) d₁) = T.dst d₀
            rw [hφ2_d1]; rfl
    have hall : ∀ u : T.Vert, u = T.src d₀ ∨ u = T.dst d₀ ∨ u = T.dst d₁ := fun u =>
      let ⟨w⟩ := hT.1.1.2 (T.src d₀) u; hclosed w (Or.inl rfl)
    have hV3 : T.V ≤ 3 := by
      rw [DartMap.V, numCycles_eq_card]
      have hsub : (Finset.univ : Finset T.Vert) ⊆ {T.src d₀, T.dst d₀, T.dst d₁} := by
        intro u _; simp [hall u]
      have hle := Finset.card_le_card hsub
      have hle3 : ({T.src d₀, T.dst d₀, T.dst d₁} : Finset T.Vert).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (by
          have : ({T.dst d₀, T.dst d₁} : Finset T.Vert).card ≤ 2 := Finset.card_le_two
          omega)
      simpa [Vert] using hle.trans hle3
    omega

-- Star of v₀ = T.src d₀: basic properties of d_r = (T.σ ^ r) d₀, w_r = T.dst d_r, h_r = T.face d_r.
lemma star_w_inj (hT : T.IsTriangulation) (d₀ : D) {r s : ℕ}
    (hr : r < T.vertDeg (T.src d₀)) (hs : s < T.vertDeg (T.src d₀))
    (heq : T.dst ((T.σ ^ r) d₀) = T.dst ((T.σ ^ s) d₀)) : r = s := by
  have hd : (T.σ ^ r) d₀ = (T.σ ^ s) d₀ :=
    hT.2.1.2 _ _ ((toOrbit_pow T.σ r d₀).trans (toOrbit_pow T.σ s d₀).symm) heq
  exact (T.vertDeg_pow_eq_iff d₀ hr hs).mp hd

lemma star_face_inj (hT : T.IsTriangulation) (d₀ : D) {r s : ℕ}
    (hr : r < T.vertDeg (T.src d₀)) (hs : s < T.vertDeg (T.src d₀))
    (heq : T.face ((T.σ ^ r) d₀) = T.face ((T.σ ^ s) d₀)) : r = s := by
  rcases tri_face_darts T hT ((T.σ ^ s) d₀) ((T.σ ^ r) d₀) heq with h | h | h
  · exact (T.vertDeg_pow_eq_iff d₀ hr hs).mp h
  · exfalso
    have hsrc : T.src ((T.σ ^ r) d₀) = T.dst ((T.σ ^ s) d₀) := by rw [h, T.src_φ]
    rw [T.src_σ_pow r d₀, ← T.src_σ_pow s d₀] at hsrc
    exact hT.2.1.1 ((T.σ ^ s) d₀) hsrc
  · exfalso
    have hsrc : T.src ((T.σ ^ r) d₀) = T.dst (T.φ ((T.σ ^ s) d₀)) := by
      rw [h, ← T.src_φ (T.φ ((T.σ ^ s) d₀))]; rfl
    rw [T.src_σ_pow r d₀, ← T.src_σ_pow s d₀] at hsrc
    exact (tri_face_verts_ne T hT ((T.σ ^ s) d₀)).2.2 hsrc.symm

lemma star_adj_iff (hT : T.IsTriangulation) (d₀ : D) (u : T.Vert) :
    T.graph.Adj (T.src d₀) u ↔ ∃ r < T.vertDeg (T.src d₀), u = T.dst ((T.σ ^ r) d₀) := by
  constructor
  · rintro ⟨_, d, hds, hdt⟩
    have hsame : T.σ.SameCycle d₀ d := ((toOrbit_eq_iff T.σ d d₀).mp hds).symm
    obtain ⟨m, _, hm⟩ := exists_pos_pow_eq T.σ hsame
    let k := T.vertDeg (T.src d₀)
    have hper := (T.vertDeg_eq_min_period d₀).1
    have hmul : ∀ q : ℕ, (T.σ ^ (k * q)) d₀ = d₀ := by
      intro q; induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hper, ih]
    have hmod : (T.σ ^ (m % k)) d₀ = d := by
      rw [← hm]
      conv_rhs => rw [← Nat.div_add_mod m k, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
    exact ⟨m % k, Nat.mod_lt m (T.vertDeg_pos (T.src d₀)), by rw [← hdt, hmod]⟩
  · rintro ⟨r, _, rfl⟩
    refine ⟨?_, (T.σ ^ r) d₀, T.src_σ_pow r d₀, rfl⟩
    rw [← T.src_σ_pow r d₀]
    exact hT.2.1.1 ((T.σ ^ r) d₀)

lemma star_face_incident_iff (hT : T.IsTriangulation) (d₀ : D) (r : ℕ) (v : T.Vert) :
    T.incident v (T.face ((T.σ ^ (r + 1)) d₀)) ↔
      v = T.src d₀ ∨ v = T.dst ((T.σ ^ r) d₀) ∨ v = T.dst ((T.σ ^ (r + 1)) d₀) := by
  let dr := (T.σ ^ r) d₀
  let dr1 := (T.σ ^ (r + 1)) d₀
  have hdr1 : dr1 = T.σ dr := by simp [dr, dr1, pow_succ', Equiv.Perm.mul_apply]
  have hφ2 : (T.φ ^ 2) dr1 = T.α dr := by rw [hdr1]; exact tri_φ_sq_σ T hT dr
  constructor
  · rintro ⟨x, rfl, hxf⟩
    rcases tri_face_darts T hT dr1 x hxf with rfl | rfl | rfl
    · exact Or.inl (toOrbit_pow T.σ (r + 1) d₀)
    · exact Or.inr (Or.inr (T.src_φ dr1))
    · rw [hφ2]; exact Or.inr (Or.inl rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨dr1, toOrbit_pow T.σ (r + 1) d₀, rfl⟩
    · exact ⟨(T.φ ^ 2) dr1, by rw [hφ2]; rfl, toOrbit_pow T.φ 2 dr1⟩
    · exact ⟨T.φ dr1, T.src_φ dr1, T.face_φ dr1⟩

lemma star_v0_incident_iff (d₀ : D) (f : T.Face) :
    T.incident (T.src d₀) f ↔ ∃ r < T.vertDeg (T.src d₀), f = T.face ((T.σ ^ r) d₀) := by
  constructor
  · rintro ⟨d, hds, rfl⟩
    have hsame : T.σ.SameCycle d₀ d := ((toOrbit_eq_iff T.σ d d₀).mp hds).symm
    obtain ⟨m, _, hm⟩ := exists_pos_pow_eq T.σ hsame
    let k := T.vertDeg (T.src d₀)
    have hper := (T.vertDeg_eq_min_period d₀).1
    have hmul : ∀ q : ℕ, (T.σ ^ (k * q)) d₀ = d₀ := by
      intro q; induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hper, ih]
    have hmod : (T.σ ^ (m % k)) d₀ = d := by
      rw [← hm]
      conv_rhs => rw [← Nat.div_add_mod m k, add_comm, pow_add, Equiv.Perm.mul_apply, hmul]
    exact ⟨m % k, Nat.mod_lt m (T.vertDeg_pos (T.src d₀)), by rw [hmod]⟩
  · rintro ⟨r, _, rfl⟩
    exact ⟨(T.σ ^ r) d₀, toOrbit_pow T.σ r d₀, rfl⟩

-- Contractible Edge Lemma via discrete homology exactness!
theorem exists_contractible_neighbor (hT : T.IsTriangulation) (hV4 : 4 ≤ T.V) (d₀ : D) :
    ∃ i : ℕ, 1 ≤ i ∧ i < T.vertDeg (T.src d₀) - 1 ∧
      ∀ j : ℕ, j ≤ T.vertDeg (T.src d₀) - 1 →
        T.graph.Adj (T.dst ((T.σ ^ i) d₀)) (T.dst ((T.σ ^ j) d₀)) →
        j + 1 = i ∨ i + 1 = j := by
  let v₀ := T.src d₀
  have hdeg3 : 3 ≤ T.vertDeg (T.src d₀) := tri_vertDeg_ge_three T hT hV4 (T.src d₀)
  let k := T.vertDeg (T.src d₀) - 1
  have hk_def : k = T.vertDeg (T.src d₀) - 1 := rfl
  have hk2 : 2 ≤ k := by omega
  let d : ℕ → D := fun r => (T.σ ^ r) d₀
  let w : ℕ → T.Vert := fun r => T.dst (d r)
  let h : ℕ → T.Face := fun r => T.face (d r)
  let Bad : ℕ → ℕ → Prop := fun a b =>
    a < b ∧ b ≤ k ∧ a + 2 ≤ b ∧ ¬ (a = 0 ∧ b = k) ∧ T.graph.Adj (w a) (w b)
  by_cases hex : ∃ m : ℕ, ∃ a b : ℕ, b - a = m ∧ Bad a b
  · let m := Nat.find hex
    obtain ⟨a, b, hba, hab_lt, hbk, ha2b, hnot0k, hadj_ab⟩ := Nat.find_spec hex
    have hmin : ∀ a' b', Bad a' b' → m ≤ b' - a' := fun a' b' hbad =>
      Nat.find_min' hex ⟨a', b', rfl, hbad⟩
    refine ⟨a + 1, by omega, by omega, ?_⟩
    intro j hjk hadj_j
    by_contra hnot_adj
    push Not at hnot_adj
    have hj_ne_i : j ≠ a + 1 := fun heq => hadj_j.ne (by rw [heq])
    have hj_ne_a : j ≠ a := by omega
    have hj_ne_a2 : j ≠ a + 2 := by omega
    -- Subcase 1: a + 2 < j <= b contradicts minimality of m = b - a.
    by_cases hmid : a + 2 < j ∧ j ≤ b
    · have hbad' : Bad (a + 1) j := ⟨by omega, by omega, by omega, by omega, hadj_j⟩
      have := hmin (a + 1) j hbad'
      omega
    · -- Subcase 2: j < a or b < j -> 3-cycle v₀ -> w a -> w b -> v₀ separates w (a+1) and w j!
      have hout : j < a ∨ b < j := by omega
      obtain ⟨_, e_ab, hes_ab, het_ab⟩ := hadj_ab
      let c : D → ℝ := fun x =>
        (elemChain T (d a)).1 x + (elemChain T e_ab).1 x + (elemChain T (T.α (d b))).1 x
      have hanti : ∀ x, c (T.α x) = - c x := fun x => by
        dsimp only [c]
        rw [(elemChain T (d a)).2 x, (elemChain T e_ab).2 x, (elemChain T (T.α (d b))).2 x]
        ring
      have hbdry : ∀ v : T.Vert, ∑ x ∈ Finset.univ.filter (fun x => T.src x = v), c x = 0 := by
        intro v
        dsimp only [c]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        change bdry T (elemChain T (d a)) v + bdry T (elemChain T e_ab) v +
          bdry T (elemChain T (T.α (d b))) v = 0
        rw [bdry_elemChain, bdry_elemChain, bdry_elemChain]
        have h1 : T.src (d a) = v₀ := toOrbit_pow T.σ a d₀
        have h2 : T.dst (d a) = w a := rfl
        have h3 : T.src (T.α (d b)) = w b := rfl
        have h4 : T.dst (T.α (d b)) = v₀ := by
          change T.src (T.α (T.α (d b))) = v₀
          rw [T.α_sq]; exact T.src_σ_pow b d₀
        rw [h1, h2, hes_ab, het_ab, h3, h4]
        ring
      obtain ⟨χ, hχ⟩ := exists_face_potential T hT.1 c hanti hbdry
      have hχ_σ : ∀ x : D, χ (T.face x) - χ (T.face (T.σ x)) = c x := fun x => by
        rw [← face_α_eq_face_σ]; exact hχ x
      have hw_ne_v0 : ∀ r, w r ≠ v₀ := fun r => by
        intro heq; apply hT.2.1.1 (d r)
        exact (toOrbit_pow T.σ r d₀).trans heq.symm
      -- Compute c (d r) for 0 <= r <= k.
      have hc_dr : ∀ r, r ≤ k → c (d r) = (if r = a then 1 else 0) - (if r = b then 1 else 0) := by
        intro r hrk
        have hsrc_r : T.src (d r) = v₀ := toOrbit_pow T.σ r d₀
        have hne1 : d r ≠ T.α (d a) := fun heq => hw_ne_v0 a (by rw [← hsrc_r, heq]; rfl)
        have hne2 : d r ≠ e_ab := fun heq => hw_ne_v0 a (by rw [← hes_ab, ← heq, hsrc_r])
        have hne3 : d r ≠ T.α e_ab := fun heq => hw_ne_v0 b (by rw [← het_ab, DartMap.dst, ← heq, hsrc_r])
        have hne4 : d r ≠ T.α (d b) := fun heq => hw_ne_v0 b (by rw [← hsrc_r, heq]; rfl)
        have heq_a : d r = d a ↔ r = a := T.vertDeg_pow_eq_iff d₀ (by omega) (by omega)
        have heq_b : d r = d b ↔ r = b := T.vertDeg_pow_eq_iff d₀ (by omega) (by omega)
        dsimp only [c, elemChain]
        rw [T.α_sq]
        simp only [heq_a, heq_b, hne1, hne2, hne3, hne4, if_false]
        ring
      have hχ_hr : ∀ r, r ≤ k → χ (h r) = χ (h 0) - (if a < r ∧ r ≤ b then 1 else 0) := by
        intro r
        induction r with
        | zero => intro _; simp
        | succ r ih =>
          intro hrk
          have hstep : χ (h r) - χ (h (r + 1)) = c (d r) := by
            have hd_succ : d (r + 1) = T.σ (d r) := by simp [d, pow_succ', Equiv.Perm.mul_apply]
            simpa [h, hd_succ] using hχ_σ (d r)
          rw [ih (by omega), hc_dr r (by omega)] at hstep
          by_cases hra : r = a
          · subst hra
            rw [if_neg (by omega), if_pos rfl, if_neg (by omega)] at hstep
            rw [if_pos (by omega)]
            linarith
          · by_cases hrb : r = b
            · subst hrb
              rw [if_pos (by omega), if_neg hra, if_pos rfl] at hstep
              rw [if_neg (by omega)]
              linarith
            · by_cases hcond : a < r ∧ r ≤ b
              · rw [if_pos hcond, if_neg hra, if_neg hrb] at hstep
                rw [if_pos (by omega)]
                linarith
              · rw [if_neg hcond, if_neg hra, if_neg hrb] at hstep
                rw [if_neg (by omega)]
                linarith
      -- Any vertex u ∉ {v₀, w a, w b} has constant χ on all incident faces.
      have hconst_u : ∀ u : T.Vert, u ≠ v₀ → u ≠ w a → u ≠ w b →
          ∀ x y : D, T.src x = u → T.src y = u → χ (T.face x) = χ (T.face y) := by
        intro u hu0 hua hub
        have hc0 : ∀ x : D, T.src x = u → c x = 0 := by
          intro x hxu
          have h1 : x ≠ d a := fun heq => hu0 (by rw [← hxu, heq]; exact toOrbit_pow T.σ a d₀)
          have h2 : x ≠ T.α (d a) := fun heq => hua (by rw [← hxu, heq]; rfl)
          have h3 : x ≠ e_ab := fun heq => hua (by rw [← hxu, heq, hes_ab])
          have h4 : x ≠ T.α e_ab := fun heq => hub (by rw [← hxu, heq]; exact het_ab)
          have h5 : x ≠ T.α (d b) := fun heq => hub (by rw [← hxu, heq]; rfl)
          have h6 : x ≠ d b := fun heq => hu0 (by rw [← hxu, heq]; exact toOrbit_pow T.σ b d₀)
          dsimp only [c, elemChain]
          rw [T.α_sq]
          simp [h1, h2, h3, h4, h5, h6]
        have hstep_u : ∀ x : D, T.src x = u → χ (T.face (T.σ x)) = χ (T.face x) := fun x hx => by
          have := hχ_σ x
          rw [hc0 x hx] at this
          linarith
        have hpow_u : ∀ (n : ℕ) (x : D), T.src x = u → χ (T.face ((T.σ ^ n) x)) = χ (T.face x) := by
          intro n; induction n with
          | zero => intro x _; rfl
          | succ n ih =>
            intro x hx
            rw [pow_succ', Equiv.Perm.mul_apply, hstep_u _ ((toOrbit_pow T.σ n x).trans hx), ih x hx]
        intro x y hx hy
        obtain ⟨n, hn⟩ := (sameCycle_iff_exists_pow T.σ x y).mp
          ((toOrbit_eq_iff T.σ x y).mp (hx.trans hy.symm))
        rw [← hn, hpow_u n x hx]
      obtain ⟨_, e, hes, het⟩ := hadj_j
      have hwa1_ne_a : w (a + 1) ≠ w a := fun heq => by
        have := star_w_inj T hT d₀ (r := a + 1) (s := a) (by omega) (by omega) heq; omega
      have hwa1_ne_b : w (a + 1) ≠ w b := fun heq => by
        have := star_w_inj T hT d₀ (r := a + 1) (s := b) (by omega) (by omega) heq; omega
      have hwj_ne_a : w j ≠ w a := fun heq => by
        have := star_w_inj T hT d₀ (r := j) (s := a) (by omega) (by omega) heq; omega
      have hwj_ne_b : w j ≠ w b := fun heq => by
        have := star_w_inj T hT d₀ (r := j) (s := b) (by omega) (by omega) heq; omega
      have hval1 : χ (T.face e) = χ (h (a + 1)) := by
        have := hconst_u (w (a + 1)) (hw_ne_v0 (a + 1)) hwa1_ne_a hwa1_ne_b
          e (T.φ (d (a + 1))) hes (T.src_φ (d (a + 1)))
        simpa [h, T.face_φ] using this
      have hval2 : χ (T.face e) = χ (h j) := by
        have := hconst_u (w j) (hw_ne_v0 j) hwj_ne_a hwj_ne_b
          (T.φ e) (T.φ (d j)) (by rw [T.src_φ]; exact het) (T.src_φ (d j))
        simpa [h, T.face_φ] using this
      have hv1 := hχ_hr (a + 1) (by omega)
      have hv2 := hχ_hr j hjk
      rw [if_pos (by omega : a < a + 1 ∧ a + 1 ≤ b)] at hv1
      rw [if_neg (by omega : ¬ (a < j ∧ j ≤ b))] at hv2
      linarith
  · -- No bad chord exists -> i = 1 is contractible!
    push Not at hex
    refine ⟨1, by omega, by omega, ?_⟩
    intro j hjk hadj1
    by_contra hnot
    push Not at hnot
    have hj_ne1 : j ≠ 1 := fun heq => hadj1.ne (by rw [heq])
    have hj3 : 3 ≤ j := by omega
    exact hex (j - 1) 1 j rfl ⟨by omega, hjk, by omega, by omega, hadj1⟩

end TriangulationStar

-- Part 5C: Triangulation Edge Contraction (contractTriangulation)

section TriangulationContraction

variable {D : Type} [Fintype D] (T : DartMap D)

set_option maxHeartbeats 800000 in
theorem contractTriangulation (hT : T.IsTriangulation) (hV4 : 4 ≤ T.V) (d₀ : D) :
    ∃ (i : ℕ) (m : ℕ) (D' : Type) (_ : Fintype D') (T' : DartMap D') (d₀' : D'),
      1 ≤ i ∧ i < T.vertDeg (T.src d₀) - 1 ∧
      T'.IsTriangulation ∧
      T'.V + 1 = T.V ∧
      T'.vertDeg (T'.src d₀') - 1 = (T.vertDeg (T.src d₀) - 1) - 1 + m ∧
      ∃ (p : T.Vert → T'.Vert) (qF : T.Face → T'.Face),
        p (T.src d₀) = T'.src d₀' ∧
        p (T.dst ((T.σ ^ i) d₀)) = T'.src d₀' ∧
        (∀ a b : T.Vert, p a = p b ↔
          a = b ∨ (a = T.src d₀ ∧ b = T.dst ((T.σ ^ i) d₀)) ∨
          (a = T.dst ((T.σ ^ i) d₀) ∧ b = T.src d₀)) ∧
        (∀ r, r ≤ i - 1 → T'.dst ((T'.σ ^ r) d₀') = p (T.dst ((T.σ ^ r) d₀))) ∧
        (∀ r, i + m ≤ r → r ≤ (T.vertDeg (T.src d₀) - 1) - 1 + m →
          T'.dst ((T'.σ ^ r) d₀') = p (T.dst ((T.σ ^ (r + 1 - m)) d₀))) ∧
        qF (T.face d₀) = T'.face d₀' ∧
        (∀ f : T.Face, f ≠ T.face d₀ → qF f ≠ T'.face d₀') ∧
        qF (T.face ((T.σ ^ i) d₀)) = T'.face ((T'.σ ^ i) d₀') ∧
        qF (T.face ((T.σ ^ (i + 1)) d₀)) = T'.face ((T'.σ ^ (i + m)) d₀') ∧
        (∀ r, r < i - 1 → qF (T.face ((T.σ ^ (r + 1)) d₀)) = T'.face ((T'.σ ^ (r + 1)) d₀')) ∧
        (∀ r, i < r → r < T.vertDeg (T.src d₀) - 1 →
          qF (T.face ((T.σ ^ (r + 1)) d₀)) = T'.face ((T'.σ ^ (r + m)) d₀')) ∧
        (∀ f₁ f₂ : T.Face, f₁ ≠ T.face ((T.σ ^ i) d₀) → f₁ ≠ T.face ((T.σ ^ (i + 1)) d₀) →
          f₂ ≠ T.face ((T.σ ^ i) d₀) → f₂ ≠ T.face ((T.σ ^ (i + 1)) d₀) →
          qF f₁ = qF f₂ → f₁ = f₂) ∧
        (∀ f' : T'.Face, f' ≠ T'.face d₀' →
          ∃ f : T.Face, f ≠ T.face d₀ ∧ f ≠ T.face ((T.σ ^ i) d₀) ∧
            f ≠ T.face ((T.σ ^ (i + 1)) d₀) ∧ qF f = f') ∧
        (∀ a : T.Vert, ∀ f : T.Face, T.incident a f → T'.incident (p a) (qF f)) ∧
        (∀ f : T.Face, T.incident (T.dst ((T.σ ^ i) d₀)) f →
          f ≠ T.face d₀ ∧
          ∃ r, i - 1 ≤ r ∧ r ≤ i - 1 + m ∧ qF f = T'.face ((T'.σ ^ (r + 1)) d₀')) := by
  obtain ⟨i, hi1, hik, hcontr⟩ := T.exists_contractible_neighbor hT hV4 d₀
  let v₀ := T.src d₀
  let deg := T.vertDeg (T.src d₀)
  have hdeg3 : 3 ≤ deg := T.tri_vertDeg_ge_three hT hV4 (T.src d₀)
  let k := deg - 1
  have hk_def : k = deg - 1 := rfl
  let ds : ℕ → D := fun r => (T.σ ^ r) d₀
  let w : ℕ → T.Vert := fun r => T.dst (ds r)
  let d := ds i
  let dL := ds (i - 1)
  let dR := ds (i + 1)
  let u := w i
  let eL := T.φ d
  let eR := T.φ dR
  have hσ_dL : T.σ dL = d := by
    change T.σ ((T.σ ^ (i - 1)) d₀) = (T.σ ^ i) d₀
    rw [← Equiv.Perm.mul_apply, ← pow_succ', show i - 1 + 1 = i by omega]
  have hσ_d : T.σ d = dR := by
    change T.σ ((T.σ ^ i) d₀) = (T.σ ^ (i + 1)) d₀
    rw [← Equiv.Perm.mul_apply, ← pow_succ']
  have hds_src : ∀ r, T.src (ds r) = v₀ := fun r => T.src_σ_pow r d₀
  have hw_ne_v0 : ∀ r, w r ≠ v₀ := fun r heq => hT.2.1.1 (ds r) ((hds_src r).trans heq.symm)
  have hφ2_d : (T.φ ^ 2) d = T.α dL := by rw [← hσ_dL]; exact T.tri_φ_sq_σ hT dL
  have hφ2_dR : (T.φ ^ 2) dR = T.α d := by rw [← hσ_d]; exact T.tri_φ_sq_σ hT d
  -- Endpoints of the 6 removed darts {d, α d, eL, α eL, eR, α eR}:
  have hd_src : T.src d = v₀ := hds_src i
  have hd_dst : T.dst d = u := rfl
  have hαd_src : T.src (T.α d) = u := rfl
  have hαd_dst : T.dst (T.α d) = v₀ := by
    change T.src (T.α (T.α d)) = v₀; rw [T.α_sq]; exact hd_src
  have heL_src : T.src eL = u := T.src_φ d
  have heL_dst : T.dst eL = w (i - 1) := by
    rw [← T.src_φ eL]; change T.src ((T.φ ^ 2) d) = w (i - 1); rw [hφ2_d]; rfl
  have hαeL_src : T.src (T.α eL) = w (i - 1) := heL_dst
  have hαeL_dst : T.dst (T.α eL) = u := by
    change T.src (T.α (T.α eL)) = u; rw [T.α_sq]; exact heL_src
  have heR_src : T.src eR = w (i + 1) := T.src_φ dR
  have heR_dst : T.dst eR = u := by
    rw [← T.src_φ eR]; change T.src ((T.φ ^ 2) dR) = u; rw [hφ2_dR]; rfl
  have hαeR_src : T.src (T.α eR) = u := heR_dst
  have hαeR_dst : T.dst (T.α eR) = w (i + 1) := by
    change T.src (T.α (T.α eR)) = w (i + 1); rw [T.α_sq]; exact heR_src
  have hu_ne_v0 : u ≠ v₀ := hw_ne_v0 i
  have hwL_ne_v0 : w (i - 1) ≠ v₀ := hw_ne_v0 (i - 1)
  have hwR_ne_v0 : w (i + 1) ≠ v₀ := hw_ne_v0 (i + 1)
  have hwL_ne_u : w (i - 1) ≠ u := fun h => by
    have := T.star_w_inj hT d₀ (r := i - 1) (s := i) (by omega) (by omega) h; omega
  have hwR_ne_u : w (i + 1) ≠ u := fun h => by
    have := T.star_w_inj hT d₀ (r := i + 1) (s := i) (by omega) (by omega) h; omega
  have hwL_ne_wR : w (i - 1) ≠ w (i + 1) := fun h => by
    have := T.star_w_inj hT d₀ (r := i - 1) (s := i + 1) (by omega) (by omega) h; omega
  -- Pairwise distinctness of the 6 removed darts:
  have heL_ne_d : eL ≠ d := fun h => hu_ne_v0 (heL_src.symm.trans ((congrArg T.src h).trans hd_src))
  have heL_ne_αd : eL ≠ T.α d := fun h => hwL_ne_v0 (heL_dst.symm.trans ((congrArg T.dst h).trans hαd_dst))
  have hαeL_ne_d : T.α eL ≠ d := fun h => hwL_ne_v0 (hαeL_src.symm.trans ((congrArg T.src h).trans hd_src))
  have hαeL_ne_αd : T.α eL ≠ T.α d := fun h => hwL_ne_u (hαeL_src.symm.trans ((congrArg T.src h).trans hαd_src))
  have heR_ne_d : eR ≠ d := fun h => hwR_ne_v0 (heR_src.symm.trans ((congrArg T.src h).trans hd_src))
  have heR_ne_αd : eR ≠ T.α d := fun h => hwR_ne_u (heR_src.symm.trans ((congrArg T.src h).trans hαd_src))
  have hαeR_ne_d : T.α eR ≠ d := fun h => hu_ne_v0 (hαeR_src.symm.trans ((congrArg T.src h).trans hd_src))
  have hαeR_ne_αd : T.α eR ≠ T.α d := fun h => hwR_ne_v0 (hαeR_dst.symm.trans ((congrArg T.dst h).trans hαd_dst))
  have heR_ne_eL : eR ≠ eL := fun h => hwR_ne_u (heR_src.symm.trans ((congrArg T.src h).trans heL_src))
  have heR_ne_αeL : eR ≠ T.α eL := fun h =>
    hwL_ne_wR (hαeL_src.symm.trans ((congrArg T.src h).symm.trans heR_src))
  have hαeR_ne_eL : T.α eR ≠ eL := fun h => hwL_ne_wR (heL_dst.symm.trans ((congrArg T.dst h).symm.trans hαeR_dst))
  have hαeR_ne_αeL : T.α eR ≠ T.α eL := fun h => hwL_ne_u (hαeL_src.symm.trans ((congrArg T.src h).symm.trans hαeR_src))
  -- Cyclic σ-order around u: α d -> eL -> y 1 -> ... -> y m -> α eR -> α d
  have hσ_αd : T.σ (T.α d) = eL := by simp [eL, DartMap.φ]
  have hσ_αeR : T.σ (T.α eR) = T.α d := by
    have : T.σ (T.α eR) = T.φ eR := rfl
    rw [this]; change (T.φ ^ 2) dR = T.α d; exact hφ2_dR
  have hdu3 : 3 ≤ T.vertDeg u := T.tri_vertDeg_ge_three hT hV4 u
  let m := T.vertDeg u - 3
  have hm_eq : T.vertDeg u = m + 3 := by omega
  let ys : ℕ → D := fun t => (T.σ ^ t) (T.α d)
  have hys_0 : ys 0 = T.α d := rfl
  have hys_1 : ys 1 = eL := by simpa [ys] using hσ_αd
  have hys_last : ys (m + 2) = T.α eR := by
    apply T.σ.injective
    have h1 : T.σ (ys (m + 2)) = (T.σ ^ (m + 3)) (T.α d) := by
      simp [ys, pow_succ', Equiv.Perm.mul_apply]
    rw [h1, ← hm_eq, show u = T.src (T.α d) from rfl, (T.vertDeg_eq_min_period (T.α d)).1, hσ_αeR]
  -- Helper: any dart x with T.src x ≠ u and T.dst x ≠ u is outside R6!
  have hnotR6_of_ne_u : ∀ x : D, T.src x ≠ u → T.dst x ≠ u →
      x ≠ d ∧ x ≠ T.α d ∧ x ≠ eL ∧ x ≠ T.α eL ∧ x ≠ eR ∧ x ≠ T.α eR := by
    intro x hxs hxt
    refine ⟨fun h => hxt (h ▸ hd_dst), fun h => hxs (h ▸ hαd_src),
      fun h => hxs (h ▸ heL_src), fun h => hxt (h ▸ hαeL_dst),
      fun h => hxt (h ▸ heR_dst), fun h => hxs (h ▸ hαeR_src)⟩
  -- Helper: ds r for r ≠ i (0 <= r <= k) is outside R6!
  have hds_notR6 : ∀ r, r ≤ k → r ≠ i →
      ds r ≠ d ∧ ds r ≠ T.α d ∧ ds r ≠ eL ∧ ds r ≠ T.α eL ∧ ds r ≠ eR ∧ ds r ≠ T.α eR := by
    intro r hrk hri
    apply hnotR6_of_ne_u
    · rw [hds_src]; exact hu_ne_v0.symm
    · intro h; exact hri (T.star_w_inj hT d₀ (by omega) (by omega) h)
  -- Helper: α (ds r) for r ≠ i (0 <= r <= k) is outside R6!
  have hαds_notR6 : ∀ r, r ≤ k → r ≠ i →
      T.α (ds r) ≠ d ∧ T.α (ds r) ≠ T.α d ∧ T.α (ds r) ≠ eL ∧
      T.α (ds r) ≠ T.α eL ∧ T.α (ds r) ≠ eR ∧ T.α (ds r) ≠ T.α eR := by
    intro r hrk hri
    apply hnotR6_of_ne_u
    · intro h; exact hri (T.star_w_inj hT d₀ (by omega) (by omega) h)
    · change T.src (T.α (T.α (ds r))) ≠ u; rw [T.α_sq, hds_src]; exact hu_ne_v0.symm
  -- Helper: ys t for 2 <= t <= m + 1 is outside R6!
  have hys_notR6 : ∀ t, 2 ≤ t → t ≤ m + 1 →
      ys t ≠ d ∧ ys t ≠ T.α d ∧ ys t ≠ eL ∧ ys t ≠ T.α eL ∧ ys t ≠ eR ∧ ys t ≠ T.α eR := by
    intro t ht2 htm
    have hsrc_t : T.src (ys t) = u := T.src_σ_pow t (T.α d)
    have hne_u_dst : T.dst (ys t) ≠ u := fun h => hT.2.1.1 (ys t) (hsrc_t.trans h.symm)
    have hne0 : ys t ≠ T.α d := by
      rw [← hys_0]; intro h
      have := (T.vertDeg_pow_eq_iff (T.α d) (i := t) (j := 0) (by change t < T.vertDeg u; omega)
        (by change 0 < T.vertDeg u; omega)).mp h
      omega
    have hne1 : ys t ≠ eL := by
      rw [← hys_1]; intro h
      have := (T.vertDeg_pow_eq_iff (T.α d) (i := t) (j := 1) (by change t < T.vertDeg u; omega)
        (by change 1 < T.vertDeg u; omega)).mp h
      omega
    have hneL : ys t ≠ T.α eR := by
      rw [← hys_last]; intro h
      have := (T.vertDeg_pow_eq_iff (T.α d) (i := t) (j := m + 2) (by change t < T.vertDeg u; omega)
        (by change m + 2 < T.vertDeg u; omega)).mp h
      omega
    exact ⟨fun h => hne_u_dst (h ▸ hd_dst), hne0, hne1,
      fun h => hne_u_dst (h ▸ hαeL_dst), fun h => hne_u_dst (h ▸ heR_dst), hneL⟩
  -- Step 1: M₁ := T.contractEdge d
  have hcard4 : 4 ≤ Fintype.card D := by
    have hle : Fintype.card T.Vert ≤ Fintype.card D :=
      Fintype.card_le_of_surjective T.src (fun v => by
        induction v using Quotient.ind with | _ x => exact ⟨x, rfl⟩)
    rw [DartMap.V, numCycles_eq_card] at hV4
    change 4 ≤ Fintype.card T.Vert at hV4
    omega
  let M₁ := T.contractEdge d
  obtain ⟨hconn₁, hV₁, hF₁, hE₁, p₁, hp₁_surj, hp₁_src, hp₁_eq⟩ :=
    T.contractEdge_properties d hT.1.1 (hT.2.1.1 d) hcard4
  have hg0₁ : M₁.IsGenusZero := ⟨hconn₁, by have := hT.1.2; dsimp only [M₁]; omega⟩
  have hV₁_ge2 : 2 ≤ M₁.V := by dsimp only [M₁]; omega
  -- Step 2: M₂ := M₁.deleteEdge eL₁ (parallel to dL in M₁!)
  let eL₁ : {x : D // x ≠ d ∧ x ≠ T.α d} := ⟨eL, heL_ne_d, heL_ne_αd⟩
  have hkeep₁ : M₁.src eL₁ = M₁.dst eL₁ ∨ ∃ e : {x : D // x ≠ d ∧ x ≠ T.α d},
      e ≠ eL₁ ∧ e ≠ M₁.α eL₁ ∧ M₁.src e = M₁.src eL₁ ∧ M₁.dst e = M₁.dst eL₁ := by
    right
    have hdL_ok := hds_notR6 (i - 1) (by omega) (by omega)
    refine ⟨⟨dL, hdL_ok.1, hdL_ok.2.1⟩, fun h => hdL_ok.2.2.1 (congrArg Subtype.val h),
      fun h => hdL_ok.2.2.2.1 (congrArg Subtype.val h), ?_, ?_⟩
    · rw [← hp₁_src, ← hp₁_src, hds_src (i - 1), heL_src]
      exact (hp₁_eq v₀ u).mpr (Or.inr (Or.inl ⟨hd_src.symm, rfl⟩))
    · change M₁.src (M₁.α ⟨dL, _⟩) = M₁.src (M₁.α eL₁)
      rw [← hp₁_src, ← hp₁_src]; exact congrArg p₁ heL_dst.symm
  let M₂ := M₁.deleteEdge eL₁
  obtain ⟨hg0₂, ι₂, hι₂_src, _⟩ := M₁.deleteEdge_redundant eL₁ hg0₁ hkeep₁ hV₁_ge2
  have hV₂ : M₂.V = M₁.V := by
    rw [DartMap.V, DartMap.V, numCycles_eq_card, numCycles_eq_card, Fintype.card_congr ι₂]
  have hV₂_ge2 : 2 ≤ M₂.V := by omega
  -- Step 3: T' := M₂.deleteEdge eR₂ (parallel to α dR in M₂!)
  let eR₂ : {x : {y : D // y ≠ d ∧ y ≠ T.α d} // x ≠ eL₁ ∧ x ≠ M₁.α eL₁} :=
    ⟨⟨eR, heR_ne_d, heR_ne_αd⟩,
      fun h => heR_ne_eL (congrArg Subtype.val h),
      fun h => heR_ne_αeL (congrArg Subtype.val h)⟩
  have hkeep₂ : M₂.src eR₂ = M₂.dst eR₂ ∨
      ∃ e : {x : {y : D // y ≠ d ∧ y ≠ T.α d} // x ≠ eL₁ ∧ x ≠ M₁.α eL₁},
      e ≠ eR₂ ∧ e ≠ M₂.α eR₂ ∧ M₂.src e = M₂.src eR₂ ∧ M₂.dst e = M₂.dst eR₂ := by
    right
    have hαdR_ok := hαds_notR6 (i + 1) (by omega) (by omega)
    let aR_in : {x : {y : D // y ≠ d ∧ y ≠ T.α d} // x ≠ eL₁ ∧ x ≠ M₁.α eL₁} :=
      ⟨⟨T.α dR, hαdR_ok.1, hαdR_ok.2.1⟩,
        fun h => hαdR_ok.2.2.1 (congrArg Subtype.val h),
        fun h => hαdR_ok.2.2.2.1 (congrArg Subtype.val h)⟩
    refine ⟨aR_in, fun h => hαdR_ok.2.2.2.2.1 (congrArg (fun z => z.1.1) h),
      fun h => hαdR_ok.2.2.2.2.2 (congrArg (fun z => z.1.1) h), ?_, ?_⟩
    · apply ι₂.injective
      rw [hι₂_src, hι₂_src, ← hp₁_src, ← hp₁_src]
      exact congrArg p₁ heR_src.symm
    · apply ι₂.injective
      change ι₂ (M₂.src (M₂.α aR_in)) = ι₂ (M₂.src (M₂.α eR₂))
      rw [hι₂_src, hι₂_src, ← hp₁_src, ← hp₁_src]
      change p₁ (T.src (T.α (T.α dR))) = p₁ (T.src (T.α eR))
      rw [T.α_sq, hds_src (i + 1), hαeR_src]
      exact (hp₁_eq v₀ u).mpr (Or.inr (Or.inl ⟨hd_src.symm, rfl⟩))
  let T' := M₂.deleteEdge eR₂
  obtain ⟨hg0', ι₃, hι₃_src, _⟩ := M₂.deleteEdge_redundant eR₂ hg0₂ hkeep₂ hV₂_ge2
  let D' := {x : {y : {z : D // z ≠ d ∧ z ≠ T.α d} // y ≠ eL₁ ∧ y ≠ M₁.α eL₁} //
    x ≠ eR₂ ∧ x ≠ M₂.α eR₂}
  -- Helper val3 : D' -> D and mkD' : (x : D) -> notR6 x -> D'
  let val3 : D' → D := fun x => x.1.1.1
  have val3_inj : Function.Injective val3 := fun a b h =>
    Subtype.ext (Subtype.ext (Subtype.ext h))
  let mkD' : ∀ (x : D), (x ≠ d ∧ x ≠ T.α d ∧ x ≠ eL ∧ x ≠ T.α eL ∧ x ≠ eR ∧ x ≠ T.α eR) → D' :=
    fun x hx => ⟨⟨⟨x, hx.1, hx.2.1⟩,
      fun h => hx.2.2.1 (congrArg Subtype.val h),
      fun h => hx.2.2.2.1 (congrArg Subtype.val h)⟩,
      fun h => hx.2.2.2.2.1 (congrArg (fun z => z.1.1) h),
      fun h => hx.2.2.2.2.2 (congrArg (fun z => z.1.1) h)⟩
  have hnotR6_val3 : ∀ x : D',
      val3 x ≠ d ∧ val3 x ≠ T.α d ∧ val3 x ≠ eL ∧ val3 x ≠ T.α eL ∧
      val3 x ≠ eR ∧ val3 x ≠ T.α eR := fun x =>
    ⟨x.1.1.2.1, x.1.1.2.2,
     fun h => x.1.2.1 (Subtype.ext h), fun h => x.1.2.2 (Subtype.ext h),
     fun h => x.2.1 (Subtype.ext (Subtype.ext h)), fun h => x.2.2 (Subtype.ext (Subtype.ext h))⟩
  have hval3_α : ∀ x : D', val3 (T'.α x) = T.α (val3 x) := fun _ => rfl
  -- Vertex map p : T.Vert -> T'.Vert
  let p : T.Vert → T'.Vert := fun v => ι₃.symm (ι₂.symm (p₁ v))
  have hp_src : ∀ x : D', p (T.src (val3 x)) = T'.src x := fun x => by
    dsimp only [p, val3]
    rw [hp₁_src, ← hι₂_src, ι₂.symm_apply_apply, ← hι₃_src, ι₃.symm_apply_apply]
  have hp_dst : ∀ x : D', p (T.dst (val3 x)) = T'.dst x := fun x => by
    change p (T.src (T.α (val3 x))) = T'.src (T'.α x)
    rw [← hval3_α x, hp_src]
  have hp_eq : ∀ a b : T.Vert, p a = p b ↔ a = b ∨ (a = v₀ ∧ b = u) ∨ (a = u ∧ b = v₀) := by
    intro a b
    have h1 : p a = p b ↔ p₁ a = p₁ b := by
      constructor
      · intro h; exact ι₂.symm.injective (ι₃.symm.injective h)
      · intro h; exact congrArg (fun z => ι₃.symm (ι₂.symm z)) h
    rw [h1, hp₁_eq, hd_src, hd_dst]
  have hV' : T'.V + 1 = T.V := by
    have hV3 : T'.V = M₂.V := by
      rw [DartMap.V, DartMap.V, numCycles_eq_card, numCycles_eq_card, Fintype.card_congr ι₃]
    have hV1' : M₁.V + 1 = T.V := hV₁
    omega
  -- Prove T'.IsSimple using contractibility of i!
  have hsimp' : T'.IsSimple := by
    constructor
    · intro x hloop
      rw [← hp_src x, ← hp_dst x, hp_eq] at hloop
      have hx := hnotR6_val3 x
      rcases hloop with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hT.2.1.1 (val3 x) h
      · exact hx.1 (hT.2.1.2 (val3 x) d (h1.trans hd_src.symm) (h2.trans hd_dst.symm))
      · exact hx.2.1 (hT.2.1.2 (val3 x) (T.α d) (h1.trans hαd_src.symm) (h2.trans hαd_dst.symm))
    · intro x y hs ht
      rw [← hp_src x, ← hp_src y, hp_eq] at hs
      rw [← hp_dst x, ← hp_dst y, hp_eq] at ht
      have hx := hnotR6_val3 x
      have hy := hnotR6_val3 y
      have hbad_pair : ∀ (a b : D'), T.src (val3 a) = v₀ → T.src (val3 b) = u →
          T.dst (val3 a) = T.dst (val3 b) → False := by
        intro a b ha hb hdst_eq
        have hadj_v0 : T.graph.Adj v₀ (T.dst (val3 a)) :=
          ⟨by rw [← ha]; exact hT.2.1.1 (val3 a), val3 a, ha, rfl⟩
        obtain ⟨j, hjd, hjeq⟩ := (T.star_adj_iff hT d₀ _).mp hadj_v0
        have hadj_u : T.graph.Adj u (w j) :=
          ⟨by dsimp only [w, ds]; rw [← hb, ← hjeq, hdst_eq]; exact hT.2.1.1 (val3 b),
            val3 b, hb, hdst_eq.symm.trans hjeq⟩
        have hcase := hcontr j (by omega) hadj_u
        have hbR6 := hnotR6_val3 b
        rcases hcase with hjL | hjR
        · have hj_eq : j = i - 1 := by omega
          subst hj_eq
          exact hbR6.2.2.1 (hT.2.1.2 (val3 b) eL (hb.trans heL_src.symm)
            ((hdst_eq.symm.trans hjeq).trans heL_dst.symm))
        · have hj_eq : j = i + 1 := by omega
          subst hj_eq
          exact hbR6.2.2.2.2.2 (hT.2.1.2 (val3 b) (T.α eR) (hb.trans hαeR_src.symm)
            ((hdst_eq.symm.trans hjeq).trans hαeR_dst.symm))
      rcases hs with hs0 | ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩
      · rcases ht with ht0 | ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
        · exact val3_inj (hT.2.1.2 (val3 x) (val3 y) hs0 ht0)
        · exfalso; exact hbad_pair (T'.α x) (T'.α y) ht1 ht2
            (by simpa [DartMap.dst, hval3_α, T.α_sq] using hs0)
        · exfalso; exact hbad_pair (T'.α y) (T'.α x) ht2 ht1
            (by simpa [DartMap.dst, hval3_α, T.α_sq] using hs0.symm)
      · rcases ht with ht0 | ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
        · exact (hbad_pair x y hs1 hs2 ht0).elim
        · exact (hT.2.1.1 (val3 x) (hs1.trans ht1.symm)).elim
        · exact (hx.1 (hT.2.1.2 (val3 x) d (hs1.trans hd_src.symm) (ht1.trans hd_dst.symm))).elim
      · rcases ht with ht0 | ⟨ht1, ht2⟩ | ⟨ht1, ht2⟩
        · exact (hbad_pair y x hs2 hs1 ht0.symm).elim
        · exact (hx.2.1 (hT.2.1.2 (val3 x) (T.α d) (hs1.trans hαd_src.symm) (ht1.trans hαd_dst.symm))).elim
        · exact (hT.2.1.1 (val3 x) (hs1.trans ht1.symm)).elim
  -- Compute T'.σ via skipTwo_val!
  have hσ1_val : ∀ z : {y : D // y ≠ d ∧ y ≠ T.α d},
      (M₁.σ z).1 =
        if (if T.σ z.1 = d then T.σ (T.α d) else if T.σ z.1 = T.α d then T.σ d else T.σ z.1) = T.α d
        then T.σ d
        else (if T.σ z.1 = d then T.σ (T.α d) else if T.σ z.1 = T.α d then T.σ d else T.σ z.1) := by
    intro z
    change (skipTwo (T.σ * Equiv.swap d (T.α d)) d (T.α d) (T.α_ne d) z).1 = _
    rw [skipTwo_val]
    have hsw_z : (T.σ * Equiv.swap d (T.α d)) z.1 = T.σ z.1 := by
      simp [Equiv.swap_apply_of_ne_of_ne z.2.1 z.2.2]
    have hsw_d : (T.σ * Equiv.swap d (T.α d)) d = T.σ (T.α d) := by simp
    have hsw_αd : (T.σ * Equiv.swap d (T.α d)) (T.α d) = T.σ d := by simp
    have hσ_αd_ne : T.σ (T.α d) ≠ d := by rw [hσ_αd]; exact heL_ne_d
    have hσ_d_ne : T.σ d ≠ d := by rw [hσ_d]; exact (hds_notR6 (i + 1) (by omega) (by omega)).1
    simp only [hsw_z, hsw_d, hsw_αd, if_neg hσ_d_ne]
    by_cases h1 : T.σ z.1 = d
    · rw [if_pos h1, if_pos h1, if_neg (by rw [hσ_αd]; exact heL_ne_αd)]
    · rw [if_neg h1, if_neg h1]
      by_cases h2 : T.σ z.1 = T.α d
      · rw [if_pos h2]; simp
      · rw [if_neg h2, if_neg h2]
  have hσ_eL_val : (M₁.σ eL₁).1 = T.σ eL := by
    rw [hσ1_val eL₁]
    have hne1 : T.σ eL ≠ d := fun h => by
      have : T.src (T.σ eL) = T.src d := congrArg T.src h
      rw [T.src_σ, heL_src, hd_src] at this; exact hu_ne_v0 this
    have hne2 : T.σ eL ≠ T.α d := by
      rw [← hys_1, ← hys_0]
      change (T.σ ^ 2) (T.α d) ≠ (T.σ ^ 0) (T.α d)
      intro h
      have := (T.vertDeg_pow_eq_iff (T.α d) (i := 2) (j := 0) (by change 2 < T.vertDeg u; omega)
        (by change 0 < T.vertDeg u; omega)).mp h
      omega
    simp [eL₁, hne1, hne2]
  have hσ_αeR_val : (M₁.σ ⟨T.α eR, hαeR_ne_d, hαeR_ne_αd⟩).1 = dR := by
    rw [hσ1_val]
    have h1 : T.σ (T.α eR) = T.α d := hσ_αeR
    have h2 : T.α d ≠ d := T.α_ne d
    simp [h1, h2, hσ_d]
  -- Exact T'.σ on the star of v₀' = p v₀:
  let d₀' : D' := mkD' d₀ (hds_notR6 0 (by omega) (by omega))
  have hσ'_normal : ∀ x : D',
      T.σ (val3 x) ≠ d ∧ T.σ (val3 x) ≠ T.α d ∧ T.σ (val3 x) ≠ eL ∧
      T.σ (val3 x) ≠ T.α eL ∧ T.σ (val3 x) ≠ eR ∧ T.σ (val3 x) ≠ T.α eR →
      val3 (T'.σ x) = T.σ (val3 x) := by
    intro x hx
    have h1 : (M₁.σ x.1.1).1 = T.σ (val3 x) := by
      rw [hσ1_val]; simp [val3, hx.1, hx.2.1]
    have h2 : (M₂.σ x.1).1.1 = T.σ (val3 x) := by
      change ((skipTwo M₁.σ eL₁ (M₁.α eL₁) (M₁.α_ne eL₁) x.1).1).1 = _
      have hne1 : M₁.σ x.1.1 ≠ eL₁ := fun h => hx.2.2.1 (h1.symm.trans (congrArg Subtype.val h))
      have hne2 : M₁.σ x.1.1 ≠ M₁.α eL₁ := fun h => hx.2.2.2.1 (h1.symm.trans (congrArg Subtype.val h))
      have hskip : (skipTwo M₁.σ eL₁ (M₁.α eL₁) (M₁.α_ne eL₁) x.1).1 = M₁.σ x.1.1 := by
        rw [skipTwo_val]; simp [hne1, hne2]
      rw [hskip, h1]
    have h3 : (T'.σ x).1.1.1 = T.σ (val3 x) := by
      change (((skipTwo M₂.σ eR₂ (M₂.α eR₂) (M₂.α_ne eR₂) x).1).1).1 = _
      have hne1 : M₂.σ x.1 ≠ eR₂ := fun h => hx.2.2.2.2.1 (h2.symm.trans (congrArg (fun z => z.1.1) h))
      have hne2 : M₂.σ x.1 ≠ M₂.α eR₂ := fun h => hx.2.2.2.2.2 (h2.symm.trans (congrArg (fun z => z.1.1) h))
      have hskip : (skipTwo M₂.σ eR₂ (M₂.α eR₂) (M₂.α_ne eR₂) x).1 = M₂.σ x.1 := by
        rw [skipTwo_val]; simp [hne1, hne2]
      rw [hskip, h2]
    exact h3
  have hσ'_dL : ∀ x : D', val3 x = dL →
      val3 (T'.σ x) = if m = 0 then dR else ys 2 := by
    intro x hx
    have h1 : M₁.σ x.1.1 = eL₁ := by
      apply Subtype.ext; rw [hσ1_val]
      change _ = eL
      have : T.σ x.1.1.1 = d := by rw [show x.1.1.1 = dL from hx]; exact hσ_dL
      rw [if_pos this, if_neg (by rw [hσ_αd]; exact heL_ne_αd), hσ_αd]
    have h2 : (M₂.σ x.1).1.1 = T.σ eL := by
      change ((skipTwo M₁.σ eL₁ (M₁.α eL₁) (M₁.α_ne eL₁) x.1).1).1 = _
      have hne_αeL : M₁.σ eL₁ ≠ M₁.α eL₁ := fun h => by
        have hv : T.σ eL = T.α eL := hσ_eL_val.symm.trans (congrArg Subtype.val h)
        have : T.src (T.σ eL) = T.src (T.α eL) := congrArg T.src hv
        rw [T.src_σ, heL_src, hαeL_src] at this; exact hwL_ne_u this.symm
      rw [skipTwo_val, if_pos h1, if_neg hne_αeL, hσ_eL_val]
    have hσ_eL_ys2 : T.σ eL = ys 2 := by
      rw [← hys_1]; simp [ys, pow_succ', Equiv.Perm.mul_apply]
    by_cases hm0 : m = 0
    · rw [if_pos hm0]
      have hys2_eq : T.σ eL = T.α eR := by rw [hσ_eL_ys2, ← hys_last, hm0]
      have hM2_x : M₂.σ x.1 = M₂.α eR₂ := Subtype.ext (Subtype.ext (h2.trans hys2_eq))
      have hM2_αeR : (M₂.σ (M₂.α eR₂)).1.1 = dR := by
        change ((skipTwo M₁.σ eL₁ (M₁.α eL₁) (M₁.α_ne eL₁) (M₂.α eR₂)).1).1 = dR
        have hm1_αeR : (M₁.σ (M₂.α eR₂).1).1 = dR := hσ_αeR_val
        have hdR_ok := hds_notR6 (i + 1) (by omega) (by omega)
        have hne1 : M₁.σ (M₂.α eR₂).1 ≠ eL₁ := fun h => hdR_ok.2.2.1 (hm1_αeR.symm.trans (congrArg Subtype.val h))
        have hne2 : M₁.σ (M₂.α eR₂).1 ≠ M₁.α eL₁ := fun h => hdR_ok.2.2.2.1 (hm1_αeR.symm.trans (congrArg Subtype.val h))
        have hskip : (skipTwo M₁.σ eL₁ (M₁.α eL₁) (M₁.α_ne eL₁) (M₂.α eR₂)).1 = M₁.σ (M₂.α eR₂).1 := by
          rw [skipTwo_val]; simp [hne1, hne2]
        rw [hskip, hm1_αeR]
      have hM2_αeR_ne : M₂.σ (M₂.α eR₂) ≠ eR₂ := fun h =>
        (hds_notR6 (i + 1) (by omega) (by omega)).2.2.2.2.1 (hM2_αeR.symm.trans (congrArg (fun z => z.1.1) h))
      change (((skipTwo M₂.σ eR₂ (M₂.α eR₂) (M₂.α_ne eR₂) x).1).1).1 = dR
      rw [skipTwo_val]
      simp [hM2_x, M₂.α_ne eR₂, hM2_αeR_ne, hM2_αeR]
    · rw [if_neg hm0]
      have hok2 := hys_notR6 2 (by omega) (by omega)
      have h2' : (M₂.σ x.1).1.1 = ys 2 := h2.trans hσ_eL_ys2
      have hne1 : M₂.σ x.1 ≠ eR₂ := fun h => hok2.2.2.2.2.1 (h2'.symm.trans (congrArg (fun z => z.1.1) h))
      have hne2 : M₂.σ x.1 ≠ M₂.α eR₂ := fun h => hok2.2.2.2.2.2 (h2'.symm.trans (congrArg (fun z => z.1.1) h))
      change (((skipTwo M₂.σ eR₂ (M₂.α eR₂) (M₂.α_ne eR₂) x).1).1).1 = ys 2
      rw [skipTwo_val]; simp [hne1, hne2, h2']
  have hσ'_ym : ∀ (hm1 : 1 ≤ m) (x : D'), val3 x = ys (m + 1) → val3 (T'.σ x) = dR := by
    intro hm1 x hx
    have hσ_x : T.σ (val3 x) = T.α eR := by
      rw [hx, ← hys_last]; simp [ys, pow_succ', Equiv.Perm.mul_apply]
    have h1 : (M₁.σ x.1.1).1 = T.α eR := by
      rw [hσ1_val]
      rw [show T.σ x.1.1.1 = T.α eR from hσ_x, if_neg hαeR_ne_d, if_neg hαeR_ne_αd, if_neg hαeR_ne_αd]
    have h2 : M₂.σ x.1 = M₂.α eR₂ := by
      apply Subtype.ext; apply Subtype.ext
      change ((skipTwo M₁.σ eL₁ (M₁.α eL₁) (M₁.α_ne eL₁) x.1).1).1 = T.α eR
      have hne1 : M₁.σ x.1.1 ≠ eL₁ := fun h => hαeR_ne_eL (h1.symm.trans (congrArg Subtype.val h))
      have hne2 : M₁.σ x.1.1 ≠ M₁.α eL₁ := fun h => hαeR_ne_αeL (h1.symm.trans (congrArg Subtype.val h))
      rw [skipTwo_val]; simp [hne1, hne2, h1]
    have hM2_αeR : (M₂.σ (M₂.α eR₂)).1.1 = dR := by
      change ((skipTwo M₁.σ eL₁ (M₁.α eL₁) (M₁.α_ne eL₁) (M₂.α eR₂)).1).1 = dR
      have hm1_αeR : (M₁.σ (M₂.α eR₂).1).1 = dR := hσ_αeR_val
      have hdR_ok := hds_notR6 (i + 1) (by omega) (by omega)
      have hne1 : M₁.σ (M₂.α eR₂).1 ≠ eL₁ := fun h => hdR_ok.2.2.1 (hm1_αeR.symm.trans (congrArg Subtype.val h))
      have hne2 : M₁.σ (M₂.α eR₂).1 ≠ M₁.α eL₁ := fun h => hdR_ok.2.2.2.1 (hm1_αeR.symm.trans (congrArg Subtype.val h))
      rw [skipTwo_val]; simp [hne1, hne2, hm1_αeR]
    have hM2_αeR_ne : M₂.σ (M₂.α eR₂) ≠ eR₂ := fun h =>
      (hds_notR6 (i + 1) (by omega) (by omega)).2.2.2.2.1 (hM2_αeR.symm.trans (congrArg (fun z => z.1.1) h))
    change (((skipTwo M₂.σ eR₂ (M₂.α eR₂) (M₂.α_ne eR₂) x).1).1).1 = dR
    rw [skipTwo_val]
    simp [h2, M₂.α_ne eR₂, hM2_αeR_ne, hM2_αeR]
  -- Compute ((T'.σ ^ r) d₀').val3 for all 0 <= r <= k + m!
  have hstar'_pow : ∀ r, r ≤ k - 1 + m →
      val3 ((T'.σ ^ r) d₀') =
        if r ≤ i - 1 then ds r
        else if r < i + m then ys (r - i + 2)
        else ds (r + 1 - m) := by
    intro r
    induction r with
    | zero => intro _; simp [d₀', mkD', val3, ds]
    | succ r ih =>
      intro hr
      rw [pow_succ', Equiv.Perm.mul_apply]
      have hprev := ih (by omega)
      by_cases h1 : r + 1 ≤ i - 1
      · rw [if_pos h1]; rw [if_pos (by omega)] at hprev
        have hstep : T.σ (val3 ((T'.σ ^ r) d₀')) = ds (r + 1) := by
          rw [hprev]; simp [ds, pow_succ', Equiv.Perm.mul_apply]
        rw [hσ'_normal _ (by rw [hstep]; exact hds_notR6 (r + 1) (by omega) (by omega)), hstep]
      · by_cases h2 : r = i - 1
        · rw [if_neg h1]
          rw [if_pos (by omega)] at hprev
          rw [hσ'_dL _ (by simpa [h2, dL] using hprev)]
          by_cases hm0 : m = 0
          · rw [if_pos hm0, if_neg (by omega)]
            simp [dR, show r + 1 + 1 - m = i + 1 by omega]
          · rw [if_neg hm0, if_pos (by omega)]
            simp [show r + 1 - i + 2 = 2 by omega]
        · by_cases h3 : r + 1 < i + m
          · rw [if_neg h1, if_pos h3]
            rw [if_neg (by omega), if_pos (by omega)] at hprev
            have hstep : T.σ (val3 ((T'.σ ^ r) d₀')) = ys (r + 1 - i + 2) := by
              rw [hprev, show r + 1 - i + 2 = (r - i + 2) + 1 by omega]
              simp [ys, pow_succ', Equiv.Perm.mul_apply]
            rw [hσ'_normal _ (by rw [hstep]; exact hys_notR6 _ (by omega) (by omega)), hstep]
          · by_cases h4 : r + 1 = i + m
            · rw [if_neg h1, if_neg h3]
              have hm1 : 1 ≤ m := by omega
              rw [if_neg (by omega), if_pos (by omega)] at hprev
              rw [hσ'_ym hm1 _ (by simpa [show r - i + 2 = m + 1 by omega] using hprev)]
              simp [dR, show r + 1 + 1 - m = i + 1 by omega]
            · rw [if_neg h1, if_neg h3]
              rw [if_neg (by omega), if_neg (by omega)] at hprev
              have hstep : T.σ (val3 ((T'.σ ^ r) d₀')) = ds (r + 1 + 1 - m) := by
                rw [hprev, show r + 1 + 1 - m = (r + 1 - m) + 1 by omega]
                simp [ds, pow_succ', Equiv.Perm.mul_apply]
              rw [hσ'_normal _ (by rw [hstep]; exact hds_notR6 _ (by omega) (by omega)), hstep]
  have hstar'_per : (T'.σ ^ (k + m)) d₀' = d₀' := by
    apply val3_inj
    rw [show k + m = (k - 1 + m) + 1 by omega, pow_succ', Equiv.Perm.mul_apply]
    have hlast := hstar'_pow (k - 1 + m) le_rfl
    rw [if_neg (by omega), if_neg (by omega), show k - 1 + m + 1 - m = k by omega] at hlast
    have hstep : T.σ (val3 ((T'.σ ^ (k - 1 + m)) d₀')) = d₀ := by
      rw [hlast]
      have h1 : T.σ (ds k) = (T.σ ^ (k + 1)) d₀ := by simp [ds, pow_succ', Equiv.Perm.mul_apply]
      rw [h1, show k + 1 = T.vertDeg (T.src d₀) by omega]
      exact (T.vertDeg_eq_min_period d₀).1
    rw [hσ'_normal _ (by rw [hstep]; exact hds_notR6 0 (by omega) (by omega)), hstep]
  have hstar'_min : ∀ r, 0 < r → r < k + m → (T'.σ ^ r) d₀' ≠ d₀' := by
    intro r hr0 hrlt heq
    have hv := congrArg val3 heq
    rw [hstar'_pow r (by omega)] at hv
    change _ = d₀ at hv
    by_cases h1 : r ≤ i - 1
    · rw [if_pos h1] at hv
      have := (T.vertDeg_pow_eq_iff d₀ (i := r) (j := 0) (by omega) (by omega)).mp hv
      omega
    · by_cases h2 : r < i + m
      · rw [if_neg h1, if_pos h2] at hv
        have := congrArg T.src hv
        rw [T.src_σ_pow] at this
        exact hu_ne_v0 this
      · rw [if_neg h1, if_neg h2] at hv
        have := (T.vertDeg_pow_eq_iff d₀ (i := r + 1 - m) (j := 0) (by omega) (by omega)).mp hv
        omega
  have hdeg' : T'.vertDeg (T'.src d₀') = k + m := by
    obtain ⟨hp, hm'⟩ := T'.vertDeg_eq_min_period d₀'
    have hpos := T'.vertDeg_pos (T'.src d₀')
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hstar'_min _ hpos hlt hp
    · exact hm' (k + m) (by omega) hgt hstar'_per
  -- Now compute T'.φ explicitly and prove (T'.φ ^ 3) x = x!
  let aL := T.φ (T.α eL)
  let bL := (T.φ ^ 2) (T.α eL)
  let aR := T.φ (T.α eR)
  let bR := (T.φ ^ 2) (T.α eR)
  have haL_eq_σeL : aL = T.σ eL := by simp [aL, DartMap.φ, T.α_sq]
  have haL_eq_ys2 : aL = ys 2 := by
    rw [haL_eq_σeL, ← hys_1]; simp [ys, pow_succ', Equiv.Perm.mul_apply]
  have hφ_bL : T.φ bL = T.α eL := by
    dsimp only [bL]; rw [← Equiv.Perm.mul_apply, ← pow_succ']; exact hT.2.2 (T.α eL)
  have hφ_bR : T.φ bR = T.α eR := by
    dsimp only [bR]; rw [← Equiv.Perm.mul_apply, ← pow_succ']; exact hT.2.2 (T.α eR)
  have hφ_αdL : T.φ (T.α dL) = d := by
    rw [← hσ_dL]; simp [DartMap.φ, T.α_sq]
  have hφ_d : T.φ d = eL := rfl
  have hφ_eL : T.φ eL = T.α dL := hφ2_d
  have hφ_dR : T.φ dR = eR := rfl
  have hφ_eR : T.φ eR = T.α d := hφ2_dR
  have hφ_αd : T.φ (T.α d) = dR := by rw [← hσ_d]; simp [DartMap.φ, T.α_sq]
  have hbL_notR6 : bL ≠ d ∧ bL ≠ T.α d ∧ bL ≠ eL ∧ bL ≠ T.α eL ∧ bL ≠ eR ∧ bL ≠ T.α eR := by
    apply hnotR6_of_ne_u
    · have h1 : T.src bL = T.dst aL := by rw [← T.src_φ aL]; rfl
      rw [h1, haL_eq_ys2]
      intro h; exact hT.2.1.1 (ys 2) ((T.src_σ_pow 2 (T.α d)).trans h.symm)
    · rw [← T.src_φ bL, hφ_bL, hαeL_src]; exact hwL_ne_u
  have haR_notR6 : aR ≠ d ∧ aR ≠ T.α d ∧ aR ≠ eL ∧ aR ≠ T.α eL ∧ aR ≠ eR ∧ aR ≠ T.α eR := by
    apply hnotR6_of_ne_u
    · rw [T.src_φ, hαeR_dst]; exact hwR_ne_u
    · rw [← T.src_φ aR]
      have h1 : T.src (T.φ aR) ≠ T.dst (T.φ aR) := hT.2.1.1 (T.φ aR)
      change T.src bR ≠ u
      have h2 : T.dst bR = u := by rw [← T.src_φ bR, hφ_bR, hαeR_src]
      rw [← h2]; exact hT.2.1.1 bR
  have hbR_notR6 : 1 ≤ m →
      bR ≠ d ∧ bR ≠ T.α d ∧ bR ≠ eL ∧ bR ≠ T.α eL ∧ bR ≠ eR ∧ bR ≠ T.α eR := by
    intro hm1
    have hαbR : T.α bR = ys (m + 1) := by
      apply T.σ.injective
      have h1 : T.σ (T.α bR) = T.α eR := by change T.φ bR = T.α eR; exact hφ_bR
      have h2 : T.σ (ys (m + 1)) = T.α eR := by
        rw [← hys_last]; simp [ys, pow_succ', Equiv.Perm.mul_apply]
      exact h1.trans h2.symm
    have hok := hys_notR6 (m + 1) (by omega) (by omega)
    rw [← hαbR] at hok
    exact ⟨fun h => hok.2.1 (by rw [h]), fun h => hok.1 (by rw [h, T.α_sq]),
      fun h => hok.2.2.2.1 (by rw [h]), fun h => hok.2.2.1 (by rw [h, T.α_sq]),
      fun h => hok.2.2.2.2.2 (by rw [h]), fun h => hok.2.2.2.2.1 (by rw [h, T.α_sq])⟩
  have hαdL_ok := hαds_notR6 (i - 1) (by omega) (by omega)
  have hdR_ok := hds_notR6 (i + 1) (by omega) (by omega)
  -- Helper: compute M₁.φ on any z : {y // y ≠ d ∧ y ≠ α d}
  have hφ1_val : ∀ z : {y : D // y ≠ d ∧ y ≠ T.α d},
      (M₁.φ z).1 = if z.1 = T.α dL then eL else if z.1 = eR then dR else T.φ z.1 := by
    intro z
    rw [T.contractEdge_φ_eq d, skipTwo_val]
    by_cases h1 : z.1 = T.α dL
    · rw [if_pos h1, h1, hφ_αdL, if_pos rfl, if_neg heL_ne_αd, hφ_d]
    · have hne_d : T.φ z.1 ≠ d := fun h => h1 (T.φ.injective (h.trans hφ_αdL.symm))
      rw [if_neg h1, if_neg hne_d]
      by_cases h2 : z.1 = eR
      · rw [if_pos h2, h2, hφ_eR, if_pos rfl, hφ_αd, if_neg hdR_ok.1]
      · have hne_αd : T.φ z.1 ≠ T.α d := fun h => h2 (T.φ.injective (h.trans hφ_eR.symm))
        rw [if_neg h2, if_neg hne_αd]
  -- Helper: compute M₂.φ on any z : {y // y ≠ eL₁ ∧ y ≠ M₁.α eL₁}
  have hφ2_val : ∀ z : {y : {w : D // w ≠ d ∧ w ≠ T.α d} // y ≠ eL₁ ∧ y ≠ M₁.α eL₁},
      (M₂.φ z).1.1 =
        if z.1.1 = T.α dL then aL
        else if z.1.1 = bL then T.α dL
        else if z.1.1 = eR then dR
        else T.φ z.1.1 := by
    intro z
    have hdel : M₂.φ = skipTwo (M₁.φ * Equiv.swap eL₁ (M₁.α eL₁)) eL₁ (M₁.α eL₁) (M₁.α_ne eL₁) := by
      convert M₁.deleteEdge_φ_eq eL₁
    rw [hdel]
    have hsw_z : (M₁.φ * Equiv.swap eL₁ (M₁.α eL₁)) z.1 = M₁.φ z.1 := by
      simp [Equiv.swap_apply_of_ne_of_ne z.2.1 z.2.2]
    have hsw_eL : (M₁.φ * Equiv.swap eL₁ (M₁.α eL₁)) eL₁ = M₁.φ (M₁.α eL₁) := by simp
    have hsw_αeL : (M₁.φ * Equiv.swap eL₁ (M₁.α eL₁)) (M₁.α eL₁) = M₁.φ eL₁ := by simp
    have hm1_eL : (M₁.φ eL₁).1 = T.α dL := by
      rw [hφ1_val]; simp [eL₁, heR_ne_eL.symm, hφ_eL]
    have hm1_αeL : (M₁.φ (M₁.α eL₁)).1 = aL := by
      rw [hφ1_val]
      change (if T.α eL = T.α dL then eL else if T.α eL = eR then dR else T.φ (T.α eL)) = aL
      rw [if_neg hαdL_ok.2.2.2.1.symm, if_neg heR_ne_αeL.symm]
    have haL_ne_eL : aL ≠ eL := by
      rw [haL_eq_ys2, ← hys_1]
      intro h
      have := (T.vertDeg_pow_eq_iff (T.α d) (i := 2) (j := 1)
        (by change 2 < T.vertDeg u; omega) (by change 1 < T.vertDeg u; omega)).mp h
      omega
    have haL_ne_αeL : aL ≠ T.α eL := fun h => by
      have : T.src aL = T.src (T.α eL) := congrArg T.src h
      rw [haL_eq_ys2, T.src_σ_pow, hαeL_src] at this; exact hwL_ne_u this.symm
    have h1_val : (M₁.φ z.1).1 = if z.1.1 = T.α dL then eL else if z.1.1 = eR then dR else T.φ z.1.1 :=
      hφ1_val z.1
    rw [skipTwo_val]
    simp only [hsw_z, hsw_eL, hsw_αeL]
    by_cases h1 : z.1.1 = T.α dL
    · rw [if_pos h1]
      have hme : M₁.φ z.1 = eL₁ := Subtype.ext (by rw [h1_val, if_pos h1])
      have hne : M₁.φ (M₁.α eL₁) ≠ M₁.α eL₁ := fun h => haL_ne_αeL (hm1_αeL.symm.trans (congrArg Subtype.val h))
      rw [if_pos hme, if_neg hne, hm1_αeL]
    · rw [if_neg h1]
      have hne_eL : M₁.φ z.1 ≠ eL₁ := by
        intro h
        have hv := h1_val.symm.trans (congrArg Subtype.val h)
        rw [if_neg h1] at hv
        by_cases he : z.1.1 = eR
        · rw [if_pos he] at hv; exact hdR_ok.2.2.1 hv
        · rw [if_neg he] at hv
          exact z.1.2.1 (T.φ.injective (hv.trans hφ_d.symm))
      rw [if_neg hne_eL]
      by_cases h2 : z.1.1 = bL
      · rw [if_pos h2]
        have hbL_ne_eR : bL ≠ eR := hbL_notR6.2.2.2.2.1
        have hmα : M₁.φ z.1 = M₁.α eL₁ := Subtype.ext (by
          rw [h1_val, if_neg h1, if_neg (h2 ▸ hbL_ne_eR), h2, hφ_bL]; rfl)
        have hne_eL' : M₁.φ eL₁ ≠ eL₁ := fun h => hαdL_ok.2.2.1 (hm1_eL.symm.trans (congrArg Subtype.val h))
        rw [if_pos hmα, if_neg hne_eL', hm1_eL]
      · rw [if_neg h2]
        have hne_αeL : M₁.φ z.1 ≠ M₁.α eL₁ := by
          intro h
          have hv := h1_val.symm.trans (congrArg Subtype.val h)
          rw [if_neg h1] at hv
          by_cases he : z.1.1 = eR
          · rw [if_pos he] at hv; exact hdR_ok.2.2.2.1 hv
          · rw [if_neg he] at hv
            exact h2 (T.φ.injective (hv.trans hφ_bL.symm))
        rw [if_neg hne_αeL, h1_val, if_neg h1]
  -- Helper: compute T'.φ on any x : D'!
  have hφ'_val : ∀ x : D',
      val3 (T'.φ x) =
        if m = 0 then
          if val3 x = T.α dL then dR
          else if val3 x = dR then bL
          else if val3 x = bL then T.α dL
          else T.φ (val3 x)
        else
          if val3 x = T.α dL then aL
          else if val3 x = bL then T.α dL
          else if val3 x = dR then aR
          else if val3 x = bR then dR
          else T.φ (val3 x) := by
    intro x
    have hdel : T'.φ = skipTwo (M₂.φ * Equiv.swap eR₂ (M₂.α eR₂)) eR₂ (M₂.α eR₂) (M₂.α_ne eR₂) := by
      convert M₂.deleteEdge_φ_eq eR₂
    rw [hdel]
    have hsw_x : (M₂.φ * Equiv.swap eR₂ (M₂.α eR₂)) x.1 = M₂.φ x.1 := by
      simp [Equiv.swap_apply_of_ne_of_ne x.2.1 x.2.2]
    have hsw_eR : (M₂.φ * Equiv.swap eR₂ (M₂.α eR₂)) eR₂ = M₂.φ (M₂.α eR₂) := by simp
    have hsw_αeR : (M₂.φ * Equiv.swap eR₂ (M₂.α eR₂)) (M₂.α eR₂) = M₂.φ eR₂ := by simp
    have hm2_eR : (M₂.φ eR₂).1.1 = dR := by
      rw [hφ2_val]
      change (if eR = T.α dL then aL else if eR = bL then T.α dL else if eR = eR then dR else T.φ eR) = dR
      rw [if_neg hαdL_ok.2.2.2.2.1.symm, if_neg hbL_notR6.2.2.2.2.1.symm, if_pos rfl]
    have hm2_αeR : (M₂.φ (M₂.α eR₂)).1.1 = aR := by
      rw [hφ2_val]
      change (if T.α eR = T.α dL then aL else if T.α eR = bL then T.α dL else if T.α eR = eR then dR else T.φ (T.α eR)) = aR
      rw [if_neg hαdL_ok.2.2.2.2.2.symm, if_neg hbL_notR6.2.2.2.2.2.symm, if_neg (T.α_ne eR)]
    have h2_val : (M₂.φ x.1).1.1 =
        if val3 x = T.α dL then aL else if val3 x = bL then T.α dL else T.φ (val3 x) := by
      have h := hφ2_val x.1
      rw [if_neg (hnotR6_val3 x).2.2.2.2.1] at h
      exact h
    have hαdL_ne_bL : T.α dL ≠ bL := fun h => by
      have : T.dst (T.α dL) = T.dst bL := congrArg T.dst h
      have h1 : T.dst (T.α dL) = v₀ := by change T.src (T.α (T.α dL)) = v₀; rw [T.α_sq]; exact hds_src (i - 1)
      have h2 : T.dst bL = w (i - 1) := by rw [← T.src_φ bL, hφ_bL, hαeL_src]
      rw [h1, h2] at this; exact hwL_ne_v0 this.symm
    have hαdL_ne_dR : T.α dL ≠ dR := fun h => by
      have : T.src (T.α dL) = T.src dR := congrArg T.src h
      rw [hds_src] at this; exact hwL_ne_v0 this
    have hdR_ne_bL : dR ≠ bL := fun h => by
      have : T.dst dR = T.dst bL := congrArg T.dst h
      have h2 : T.dst bL = w (i - 1) := by rw [← T.src_φ bL, hφ_bL, hαeL_src]
      rw [h2] at this; exact hwL_ne_wR this.symm
    have hm2_dR : M₂.φ x.1 = eR₂ ↔ val3 x = dR := by
      constructor
      · intro h
        have hv := h2_val.symm.trans (congrArg (fun z => z.1.1) h)
        by_cases h1 : val3 x = T.α dL
        · rw [if_pos h1] at hv
          have : T.src aL = T.src eR := congrArg T.src hv
          rw [haL_eq_ys2, T.src_σ_pow, heR_src] at this; exact (hwR_ne_u this.symm).elim
        · rw [if_neg h1] at hv
          by_cases h2 : val3 x = bL
          · rw [if_pos h2] at hv; exact (hαdL_ok.2.2.2.2.1 hv).elim
          · rw [if_neg h2] at hv; exact T.φ.injective (hv.trans hφ_dR.symm)
      · intro h
        apply Subtype.ext; apply Subtype.ext
        rw [h2_val, if_neg (h ▸ hαdL_ne_dR.symm), if_neg (h ▸ hdR_ne_bL), h, hφ_dR]
    dsimp only [val3]
    rw [skipTwo_val]
    simp only [hsw_x, hsw_eR, hsw_αeR]
    have hne_eR_eR : M₂.φ eR₂ ≠ eR₂ := fun h => hdR_ok.2.2.2.2.1 (hm2_eR.symm.trans (congrArg (fun z => z.1.1) h))
    have hne_αeR_αeR : M₂.φ (M₂.α eR₂) ≠ M₂.α eR₂ := fun h =>
      haR_notR6.2.2.2.2.2 (hm2_αeR.symm.trans (congrArg (fun z => z.1.1) h))
    by_cases hm0 : m = 0
    · rw [if_pos hm0]
      have haL_αeR : aL = T.α eR := by rw [haL_eq_ys2, ← hys_last, hm0]
      have haR_bL : aR = bL := by
        dsimp only [aR, bL]; rw [← haL_αeR, show aL = T.φ (T.α eL) from rfl]
        simp [pow_succ', Equiv.Perm.mul_apply]
      by_cases h1 : val3 x = T.α dL
      · rw [if_pos h1]
        have hne1 : M₂.φ x.1 ≠ eR₂ := fun h => hαdL_ne_dR (h1.symm.trans (hm2_dR.mp h))
        have hme2 : M₂.φ x.1 = M₂.α eR₂ := Subtype.ext (Subtype.ext (by rw [h2_val, if_pos h1, haL_αeR]; rfl))
        rw [if_neg hne1, if_pos hme2, if_neg hne_eR_eR, hm2_eR]
      · rw [if_neg h1]
        by_cases h2 : val3 x = dR
        · rw [if_pos h2, if_pos (hm2_dR.mpr h2), if_neg hne_αeR_αeR, hm2_αeR, haR_bL]
        · rw [if_neg h2, if_neg (fun h => h2 (hm2_dR.mp h))]
          by_cases h3 : val3 x = bL
          · rw [if_pos h3]
            have hne2 : M₂.φ x.1 ≠ M₂.α eR₂ := fun h =>
              hαdL_ok.2.2.2.2.2 ((by rw [h2_val, if_neg h1, if_pos h3] : (M₂.φ x.1).1.1 = T.α dL).symm.trans
                (congrArg (fun z => z.1.1) h))
            rw [if_neg hne2, h2_val, if_neg h1, if_pos h3]
          · rw [if_neg h3]
            have hne2 : M₂.φ x.1 ≠ M₂.α eR₂ := fun h => by
              have hv := (by rw [h2_val, if_neg h1, if_neg h3] : (M₂.φ x.1).1.1 = T.φ (val3 x)).symm.trans
                (congrArg (fun z => z.1.1) h)
              have hx_eq : val3 x = T.α eL := T.φ.injective (hv.trans haL_αeR.symm)
              exact (hnotR6_val3 x).2.2.2.1 hx_eq
            rw [if_neg hne2, h2_val, if_neg h1, if_neg h3]
    · rw [if_neg hm0]
      have hm1 : 1 ≤ m := by omega
      have haL_ok := hys_notR6 2 (by omega) (by omega)
      rw [← haL_eq_ys2] at haL_ok
      by_cases h1 : val3 x = T.α dL
      · rw [if_pos h1]
        have hne1 : M₂.φ x.1 ≠ eR₂ := fun h => hαdL_ne_dR (h1.symm.trans (hm2_dR.mp h))
        have hne2 : M₂.φ x.1 ≠ M₂.α eR₂ := fun h =>
          haL_ok.2.2.2.2.2 ((by rw [h2_val, if_pos h1] : (M₂.φ x.1).1.1 = aL).symm.trans
            (congrArg (fun z => z.1.1) h))
        rw [if_neg hne1, if_neg hne2, h2_val, if_pos h1]
      · rw [if_neg h1]
        by_cases h2 : val3 x = bL
        · rw [if_pos h2]
          have hne1 : M₂.φ x.1 ≠ eR₂ := fun h => hdR_ne_bL ((hm2_dR.mp h).symm.trans h2)
          have hne2 : M₂.φ x.1 ≠ M₂.α eR₂ := fun h =>
            hαdL_ok.2.2.2.2.2 ((by rw [h2_val, if_neg h1, if_pos h2] : (M₂.φ x.1).1.1 = T.α dL).symm.trans
              (congrArg (fun z => z.1.1) h))
          rw [if_neg hne1, if_neg hne2, h2_val, if_neg h1, if_pos h2]
        · rw [if_neg h2]
          by_cases h3 : val3 x = dR
          · rw [if_pos h3, if_pos (hm2_dR.mpr h3), if_neg hne_αeR_αeR, hm2_αeR]
          · rw [if_neg h3, if_neg (fun h => h3 (hm2_dR.mp h))]
            by_cases h4 : val3 x = bR
            · rw [if_pos h4]
              have hmα : M₂.φ x.1 = M₂.α eR₂ := Subtype.ext (Subtype.ext (by
                rw [h2_val, if_neg h1, if_neg h2, h4, hφ_bR]; rfl))
              rw [if_pos hmα, if_neg hne_eR_eR, hm2_eR]
            · rw [if_neg h4]
              have hne2 : M₂.φ x.1 ≠ M₂.α eR₂ := fun h => by
                have hv := (by rw [h2_val, if_neg h1, if_neg h2] : (M₂.φ x.1).1.1 = T.φ (val3 x)).symm.trans
                  (congrArg (fun z => z.1.1) h)
                exact h4 (T.φ.injective (hv.trans hφ_bR.symm))
              rw [if_neg hne2, h2_val, if_neg h1, if_neg h2]
  -- Verify (T'.φ ^ 3) x = x -> T'.IsTriangulation!
  have hαdL_ne_bL : T.α dL ≠ bL := fun h => by
    have : T.dst (T.α dL) = T.dst bL := congrArg T.dst h
    have h1 : T.dst (T.α dL) = v₀ := by change T.src (T.α (T.α dL)) = v₀; rw [T.α_sq]; exact hds_src (i - 1)
    have h2 : T.dst bL = w (i - 1) := by rw [← T.src_φ bL, hφ_bL, hαeL_src]
    rw [h1, h2] at this; exact hwL_ne_v0 this.symm
  have hαdL_ne_dR : T.α dL ≠ dR := fun h => by
    have : T.src (T.α dL) = T.src dR := congrArg T.src h
    rw [hds_src] at this; exact hwL_ne_v0 this
  have hdR_ne_bL : dR ≠ bL := fun h => by
    have : T.dst dR = T.dst bL := congrArg T.dst h
    have h2 : T.dst bL = w (i - 1) := by rw [← T.src_φ bL, hφ_bL, hαeL_src]
    rw [h2] at this; exact hwL_ne_wR this.symm
  have hφ_aL : T.φ aL = bL := by simp [aL, bL, pow_succ', Equiv.Perm.mul_apply]
  have hφ_aR : T.φ aR = bR := by simp [aR, bR, pow_succ', Equiv.Perm.mul_apply]
  have hφ'_cubed : ∀ x : D', (T'.φ ^ 3) x = x := by
    intro x
    apply val3_inj
    change val3 (T'.φ (T'.φ (T'.φ x))) = val3 x
    by_cases hm0 : m = 0
    · by_cases h1 : val3 x = T.α dL
      · have s1 : val3 (T'.φ x) = dR := by rw [hφ'_val, if_pos hm0, if_pos h1]
        have s2 : val3 (T'.φ (T'.φ x)) = bL := by
          rw [hφ'_val, if_pos hm0, if_neg (s1 ▸ hαdL_ne_dR.symm), if_pos s1]
        rw [hφ'_val, if_pos hm0, if_neg (s2 ▸ hαdL_ne_bL.symm), if_neg (s2 ▸ hdR_ne_bL.symm),
          if_pos s2, h1]
      · by_cases h2 : val3 x = dR
        · have s1 : val3 (T'.φ x) = bL := by rw [hφ'_val, if_pos hm0, if_neg h1, if_pos h2]
          have s2 : val3 (T'.φ (T'.φ x)) = T.α dL := by
            rw [hφ'_val, if_pos hm0, if_neg (s1 ▸ hαdL_ne_bL.symm), if_neg (s1 ▸ hdR_ne_bL.symm), if_pos s1]
          rw [hφ'_val, if_pos hm0, if_pos s2, h2]
        · by_cases h3 : val3 x = bL
          · have s1 : val3 (T'.φ x) = T.α dL := by rw [hφ'_val, if_pos hm0, if_neg h1, if_neg h2, if_pos h3]
            have s2 : val3 (T'.φ (T'.φ x)) = dR := by rw [hφ'_val, if_pos hm0, if_pos s1]
            rw [hφ'_val, if_pos hm0, if_neg (s2 ▸ hαdL_ne_dR.symm), if_pos s2, h3]
          · have hstep_other : ∀ y : D', val3 y ≠ T.α dL → val3 y ≠ dR → val3 y ≠ bL →
                val3 (T'.φ y) = T.φ (val3 y) ∧
                val3 (T'.φ y) ≠ T.α dL ∧ val3 (T'.φ y) ≠ dR ∧ val3 (T'.φ y) ≠ bL := by
              intro y hy1 hy2 hy3
              have hval : val3 (T'.φ y) = T.φ (val3 y) := by
                rw [hφ'_val, if_pos hm0, if_neg hy1, if_neg hy2, if_neg hy3]
              have haL_αeR : aL = T.α eR := by rw [haL_eq_ys2, ← hys_last, hm0]
              have haR_bL : aR = bL := by
                dsimp only [aR, bL]; rw [← haL_αeR]; simp [aL, pow_succ', Equiv.Perm.mul_apply]
              refine ⟨hval, ?_, ?_, ?_⟩
              · rw [hval]; intro h; exact (hnotR6_val3 y).2.2.1 (T.φ.injective (h.trans hφ_eL.symm))
              · rw [hval]; intro h; exact (hnotR6_val3 y).2.1 (T.φ.injective (h.trans hφ_αd.symm))
              · rw [hval, ← haR_bL]; intro h; exact (hnotR6_val3 y).2.2.2.2.2 (T.φ.injective h)
            obtain ⟨s1, n11, n12, n13⟩ := hstep_other x h1 h2 h3
            obtain ⟨s2, n21, n22, n23⟩ := hstep_other (T'.φ x) n11 n12 n13
            obtain ⟨s3, _, _, _⟩ := hstep_other (T'.φ (T'.φ x)) n21 n22 n23
            rw [s3, s2, s1]; exact T.tri_φ_cubed hT (val3 x)
    · have hm1 : 1 ≤ m := by omega
      have haL_ne_αdL : aL ≠ T.α dL := fun h => by
        have : T.src aL = T.src (T.α dL) := congrArg T.src h
        rw [haL_eq_ys2, T.src_σ_pow] at this; exact hwL_ne_u this.symm
      have haL_ne_bL : aL ≠ bL := fun h => by
        have : T.src aL = T.src bL := congrArg T.src h
        rw [haL_eq_ys2, T.src_σ_pow] at this
        have h1 : T.src bL = T.dst (ys 2) := by rw [← haL_eq_ys2, ← T.src_φ aL]; rfl
        rw [h1] at this; exact hT.2.1.1 (ys 2) ((T.src_σ_pow 2 (T.α d)).trans this)
      have haL_ne_dR : aL ≠ dR := fun h => by
        have : T.src aL = T.src dR := congrArg T.src h
        rw [haL_eq_ys2, T.src_σ_pow, hds_src] at this; exact hu_ne_v0 this
      have haL_ne_bR : aL ≠ bR := fun h => by
        have : T.src aL = T.src bR := congrArg T.src h
        rw [haL_eq_ys2, T.src_σ_pow] at this
        have hdst : T.dst bR = u := by rw [← T.src_φ bR, hφ_bR, hαeR_src]
        exact hT.2.1.1 bR (this.symm.trans hdst.symm)
      have haR_ne_αdL : aR ≠ T.α dL := fun h => by
        have : T.src aR = T.src (T.α dL) := congrArg T.src h
        rw [T.src_φ, hαeR_dst] at this; exact hwL_ne_wR this.symm
      have haR_ne_bL : aR ≠ bL := fun h => by
        have : T.src aR = T.src bL := congrArg T.src h
        rw [T.src_φ, hαeR_dst] at this
        have h1 : T.src bL = T.dst (ys 2) := by rw [← haL_eq_ys2, ← T.src_φ aL]; rfl
        rw [h1] at this
        have hy2_eq : ys 2 = T.α eR := hT.2.1.2 (ys 2) (T.α eR)
          ((T.src_σ_pow 2 (T.α d)).trans hαeR_src.symm) (this.symm.trans hαeR_dst.symm)
        exact (hys_notR6 2 (by omega) (by omega)).2.2.2.2.2 hy2_eq
      have haR_ne_dR : aR ≠ dR := fun h => by
        have : T.src aR = T.src dR := congrArg T.src h
        rw [T.src_φ, hαeR_dst, hds_src] at this; exact hwR_ne_v0 this
      have haR_ne_bR : aR ≠ bR := fun h => by
        have : T.dst aR = T.dst bR := congrArg T.dst h
        have h1 : T.dst aR = T.src bR := by rw [← T.src_φ aR]; rfl
        rw [h1] at this; exact hT.2.1.1 bR this
      have hbR_ne_αdL : bR ≠ T.α dL := fun h => by
        have : T.dst bR = T.dst (T.α dL) := congrArg T.dst h
        have h1 : T.dst bR = u := by rw [← T.src_φ bR, hφ_bR, hαeR_src]
        have h2 : T.dst (T.α dL) = v₀ := by change T.src (T.α (T.α dL)) = v₀; rw [T.α_sq]; exact hds_src (i - 1)
        rw [h1, h2] at this; exact hu_ne_v0 this
      have hbR_ne_bL : bR ≠ bL := fun h => by
        have : T.dst bR = T.dst bL := congrArg T.dst h
        have h1 : T.dst bR = u := by rw [← T.src_φ bR, hφ_bR, hαeR_src]
        have h2 : T.dst bL = w (i - 1) := by rw [← T.src_φ bL, hφ_bL, hαeL_src]
        rw [h1, h2] at this; exact hwL_ne_u this.symm
      have hbR_ne_dR : bR ≠ dR := fun h => by
        have : T.dst bR = T.dst dR := congrArg T.dst h
        have h1 : T.dst bR = u := by rw [← T.src_φ bR, hφ_bR, hαeR_src]
        rw [h1] at this; exact hwR_ne_u this.symm
      by_cases h1 : val3 x = T.α dL
      · have s1 : val3 (T'.φ x) = aL := by rw [hφ'_val, if_neg hm0, if_pos h1]
        have s2 : val3 (T'.φ (T'.φ x)) = bL := by
          rw [hφ'_val, if_neg hm0, if_neg (s1 ▸ haL_ne_αdL), if_neg (s1 ▸ haL_ne_bL),
            if_neg (s1 ▸ haL_ne_dR), if_neg (s1 ▸ haL_ne_bR), s1, hφ_aL]
        rw [hφ'_val, if_neg hm0, if_neg (s2 ▸ hαdL_ne_bL.symm), if_pos s2, h1]
      · by_cases h2 : val3 x = aL
        · have s1 : val3 (T'.φ x) = bL := by
            rw [hφ'_val, if_neg hm0, if_neg h1, if_neg (h2 ▸ haL_ne_bL),
              if_neg (h2 ▸ haL_ne_dR), if_neg (h2 ▸ haL_ne_bR), h2, hφ_aL]
          have s2 : val3 (T'.φ (T'.φ x)) = T.α dL := by
            rw [hφ'_val, if_neg hm0, if_neg (s1 ▸ hαdL_ne_bL.symm), if_pos s1]
          rw [hφ'_val, if_neg hm0, if_pos s2, h2]
        · by_cases h3 : val3 x = bL
          · have s1 : val3 (T'.φ x) = T.α dL := by rw [hφ'_val, if_neg hm0, if_neg h1, if_pos h3]
            have s2 : val3 (T'.φ (T'.φ x)) = aL := by rw [hφ'_val, if_neg hm0, if_pos s1]
            rw [hφ'_val, if_neg hm0, if_neg (s2 ▸ haL_ne_αdL), if_neg (s2 ▸ haL_ne_bL),
              if_neg (s2 ▸ haL_ne_dR), if_neg (s2 ▸ haL_ne_bR), s2, hφ_aL, h3]
          · by_cases h4 : val3 x = dR
            · have s1 : val3 (T'.φ x) = aR := by rw [hφ'_val, if_neg hm0, if_neg h1, if_neg h3, if_pos h4]
              have s2 : val3 (T'.φ (T'.φ x)) = bR := by
                rw [hφ'_val, if_neg hm0, if_neg (s1 ▸ haR_ne_αdL), if_neg (s1 ▸ haR_ne_bL),
                  if_neg (s1 ▸ haR_ne_dR), if_neg (s1 ▸ haR_ne_bR), s1, hφ_aR]
              rw [hφ'_val, if_neg hm0, if_neg (s2 ▸ hbR_ne_αdL), if_neg (s2 ▸ hbR_ne_bL),
                if_neg (s2 ▸ hbR_ne_dR), if_pos s2, h4]
            · by_cases h5 : val3 x = aR
              · have s1 : val3 (T'.φ x) = bR := by
                  rw [hφ'_val, if_neg hm0, if_neg h1, if_neg h3, if_neg h4,
                    if_neg (h5 ▸ haR_ne_bR), h5, hφ_aR]
                have s2 : val3 (T'.φ (T'.φ x)) = dR := by
                  rw [hφ'_val, if_neg hm0, if_neg (s1 ▸ hbR_ne_αdL), if_neg (s1 ▸ hbR_ne_bL),
                    if_neg (s1 ▸ hbR_ne_dR), if_pos s1]
                rw [hφ'_val, if_neg hm0, if_neg (s2 ▸ hαdL_ne_dR.symm), if_neg (s2 ▸ hdR_ne_bL),
                  if_pos s2, h5]
              · by_cases h6 : val3 x = bR
                · have s1 : val3 (T'.φ x) = dR := by
                    rw [hφ'_val, if_neg hm0, if_neg h1, if_neg h3, if_neg h4, if_pos h6]
                  have s2 : val3 (T'.φ (T'.φ x)) = aR := by
                    rw [hφ'_val, if_neg hm0, if_neg (s1 ▸ hαdL_ne_dR.symm), if_neg (s1 ▸ hdR_ne_bL), if_pos s1]
                  rw [hφ'_val, if_neg hm0, if_neg (s2 ▸ haR_ne_αdL), if_neg (s2 ▸ haR_ne_bL),
                    if_neg (s2 ▸ haR_ne_dR), if_neg (s2 ▸ haR_ne_bR), s2, hφ_aR, h6]
                · have hstep_other : ∀ y : D',
                      val3 y ≠ T.α dL → val3 y ≠ aL → val3 y ≠ bL →
                      val3 y ≠ dR → val3 y ≠ aR → val3 y ≠ bR →
                      val3 (T'.φ y) = T.φ (val3 y) ∧
                      val3 (T'.φ y) ≠ T.α dL ∧ val3 (T'.φ y) ≠ aL ∧ val3 (T'.φ y) ≠ bL ∧
                      val3 (T'.φ y) ≠ dR ∧ val3 (T'.φ y) ≠ aR ∧ val3 (T'.φ y) ≠ bR := by
                    intro y n1 n2 n3 n4 n5 n6
                    have hval : val3 (T'.φ y) = T.φ (val3 y) := by
                      rw [hφ'_val, if_neg hm0, if_neg n1, if_neg n3, if_neg n4, if_neg n6]
                    refine ⟨hval, ?_, ?_, ?_, ?_, ?_, ?_⟩
                    · rw [hval]; intro h; exact (hnotR6_val3 y).2.2.1 (T.φ.injective (h.trans hφ_eL.symm))
                    · rw [hval]; intro h; exact (hnotR6_val3 y).2.2.2.1 (T.φ.injective h)
                    · rw [hval]; intro h; exact n2 (T.φ.injective (h.trans hφ_aL.symm))
                    · rw [hval]; intro h; exact (hnotR6_val3 y).2.1 (T.φ.injective (h.trans hφ_αd.symm))
                    · rw [hval]; intro h; exact (hnotR6_val3 y).2.2.2.2.2 (T.φ.injective h)
                    · rw [hval]; intro h; exact n5 (T.φ.injective (h.trans hφ_aR.symm))
                  obtain ⟨s1, n11, n12, n13, n14, n15, n16⟩ := hstep_other x h1 h2 h3 h4 h5 h6
                  obtain ⟨s2, n21, n22, n23, n24, n25, n26⟩ := hstep_other (T'.φ x) n11 n12 n13 n14 n15 n16
                  obtain ⟨s3, _, _, _, _, _, _⟩ := hstep_other (T'.φ (T'.φ x)) n21 n22 n23 n24 n25 n26
                  rw [s3, s2, s1]; exact T.tri_φ_cubed hT (val3 x)
  have hT' : T'.IsTriangulation := ⟨hg0', hsimp', hφ'_cubed⟩
  -- Build projD : D -> D' and qF : T.Face -> T'.Face!
  let αdL' : D' := mkD' (T.α dL) hαdL_ok
  let dR' : D' := mkD' dR hdR_ok
  let bL' : D' := mkD' bL hbL_notR6
  let aR' : D' := mkD' aR haR_notR6
  let projD : D → D' := fun x =>
    if hx : x ≠ d ∧ x ≠ T.α d ∧ x ≠ eL ∧ x ≠ T.α eL ∧ x ≠ eR ∧ x ≠ T.α eR
    then mkD' x hx
    else if x = d ∨ x = eL ∨ x = T.α eL then αdL'
    else dR'
  have hprojD_val : ∀ x : D', projD (val3 x) = x := fun x => by
    dsimp only [projD]; rw [dif_pos (hnotR6_val3 x)]
  have hprojD_face_φ : ∀ x : D, T'.face (projD (T.φ x)) = T'.face (projD x) := by
    intro x
    by_cases hx : x ≠ d ∧ x ≠ T.α d ∧ x ≠ eL ∧ x ≠ T.α eL ∧ x ≠ eR ∧ x ≠ T.α eR
    · let x' : D' := mkD' x hx
      have hpx : projD x = x' := by dsimp only [projD]; rw [dif_pos hx]
      rw [hpx]
      by_cases h1 : x = T.α dL
      · have hfx : T.φ x = d := by rw [h1]; exact hφ_αdL
        have hpx' : x' = αdL' := val3_inj h1
        rw [hfx, hpx']
        dsimp only [projD]; rw [dif_neg (by simp), if_pos (Or.inl rfl)]
      · by_cases h2 : x = bL
        · have hfx : T.φ x = T.α eL := by rw [h2]; exact hφ_bL
          have hpx' : x' = bL' := val3_inj h2
          rw [hfx, hpx']
          dsimp only [projD]; rw [dif_neg (by simp), if_pos (Or.inr (Or.inr rfl))]
          have hstep : T'.φ bL' = αdL' := val3_inj (by
            rw [hφ'_val]; by_cases hm0 : m = 0
            · rw [if_pos hm0, if_neg hαdL_ne_bL.symm, if_neg hdR_ne_bL.symm, if_pos rfl]
            · rw [if_neg hm0, if_neg hαdL_ne_bL.symm, if_pos rfl])
          rw [← hstep, T'.face_φ]
        · by_cases h3 : x = dR
          · have hfx : T.φ x = eR := by rw [h3]
            have hpx' : x' = dR' := val3_inj h3
            rw [hfx, hpx']
            dsimp only [projD]; rw [dif_neg (by simp), if_neg (by simp [heR_ne_d, heR_ne_eL, heR_ne_αeL])]
          · by_cases h4 : x = bR
            · have hfx : T.φ x = T.α eR := by rw [h4]; exact hφ_bR
              rw [hfx]
              dsimp only [projD]
              rw [dif_neg (by simp), if_neg (by simp [hαeR_ne_d, hαeR_ne_eL, hαeR_ne_αeL])]
              have hm0_false : m ≠ 0 := by
                intro hm0
                have haL_αeR : aL = T.α eR := by rw [haL_eq_ys2, ← hys_last, hm0]
                have hbR_eq : bR = T.α eL := T.φ.injective (hφ_bR.trans haL_αeR.symm)
                exact hx.2.2.2.1 (h4.trans hbR_eq)
              have hstep : T'.φ x' = dR' := val3_inj (by
                rw [hφ'_val, if_neg hm0_false]
                change (if x = T.α dL then aL else if x = bL then T.α dL else if x = dR then aR else if x = bR then dR else T.φ x) = dR
                rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4])
              rw [← hstep, T'.face_φ]
            · have hφx_ok : T.φ x ≠ d ∧ T.φ x ≠ T.α d ∧ T.φ x ≠ eL ∧ T.φ x ≠ T.α eL ∧
                  T.φ x ≠ eR ∧ T.φ x ≠ T.α eR :=
                ⟨fun h => h1 (T.φ.injective (h.trans hφ_αdL.symm)),
                 fun h => hx.2.2.2.2.1 (T.φ.injective (h.trans hφ_eR.symm)),
                 fun h => hx.1 (T.φ.injective (h.trans hφ_d.symm)),
                 fun h => h2 (T.φ.injective (h.trans hφ_bL.symm)),
                 fun h => h3 (T.φ.injective (h.trans hφ_dR.symm)),
                 fun h => h4 (T.φ.injective (h.trans hφ_bR.symm))⟩
              have hstep : T'.φ x' = mkD' (T.φ x) hφx_ok := val3_inj (by
                rw [hφ'_val]
                by_cases hm0 : m = 0
                · rw [if_pos hm0]; change (if x = T.α dL then dR else if x = dR then bL else if x = bL then T.α dL else T.φ x) = T.φ x
                  rw [if_neg h1, if_neg h3, if_neg h2]
                · rw [if_neg hm0]; change (if x = T.α dL then aL else if x = bL then T.α dL else if x = dR then aR else if x = bR then dR else T.φ x) = T.φ x
                  rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4])
              dsimp only [projD]; rw [dif_pos hφx_ok, ← hstep, T'.face_φ]
    · push Not at hx
      by_cases h1 : x = d
      · subst h1; dsimp only [projD]; rw [hφ_d, dif_neg (by simp), dif_neg (by simp), if_pos (Or.inl rfl), if_pos (Or.inr (Or.inl rfl))]
      · by_cases h2 : x = T.α d
        · subst h2; dsimp only [projD]; rw [hφ_αd, dif_pos hdR_ok, dif_neg (by simp), if_neg (by simp [T.α_ne d, heL_ne_αd.symm, hαeL_ne_αd.symm])]
        · by_cases h3 : x = eL
          · subst h3; dsimp only [projD]; rw [hφ_eL, dif_pos hαdL_ok, dif_neg (by simp), if_pos (Or.inr (Or.inl rfl))]
          · by_cases h4 : x = T.α eL
            · subst h4
              have hp1 : projD (T.α eL) = αdL' := by
                dsimp only [projD]; rw [dif_neg (by simp), if_pos (Or.inr (Or.inr rfl))]
              rw [hp1]
              by_cases hm0 : m = 0
              · have haL_αeR : T.φ (T.α eL) = T.α eR := by
                  change aL = T.α eR; rw [haL_eq_ys2, ← hys_last, hm0]
                have hp2 : projD (T.φ (T.α eL)) = dR' := by
                  rw [haL_αeR]; dsimp only [projD]; rw [dif_neg (by simp), if_neg (by simp [hαeR_ne_d, hαeR_ne_eL, hαeR_ne_αeL])]
                rw [hp2]
                have hstep : T'.φ αdL' = dR' := val3_inj (by
                  rw [hφ'_val, if_pos hm0]; dsimp only [αdL', dR', mkD', val3]; rw [if_pos rfl])
                rw [← hstep, T'.face_φ]
              · have haL_ok := hys_notR6 2 (by omega) (by omega)
                rw [← haL_eq_ys2] at haL_ok
                have hp2 : projD (T.φ (T.α eL)) = mkD' aL haL_ok := by
                  dsimp only [projD]; rw [dif_pos haL_ok]
                rw [hp2]
                have hstep : T'.φ αdL' = mkD' aL haL_ok := val3_inj (by
                  rw [hφ'_val, if_neg hm0]; dsimp only [αdL', mkD', val3]; rw [if_pos rfl])
                rw [← hstep, T'.face_φ]
            · by_cases h5 : x = eR
              · subst h5; dsimp only [projD]
                rw [hφ_eR, dif_neg (by simp), dif_neg (by simp),
                  if_neg (by simp [T.α_ne d, heL_ne_αd.symm, hαeL_ne_αd.symm]),
                  if_neg (by simp [heR_ne_d, heR_ne_eL, heR_ne_αeL])]
              · have h6 : x = T.α eR := hx h1 h2 h3 h4 h5
                subst h6
                have hp1 : projD (T.α eR) = dR' := by
                  dsimp only [projD]; rw [dif_neg (by simp), if_neg (by simp [hαeR_ne_d, hαeR_ne_eL, hαeR_ne_αeL])]
                have hp2 : projD (T.φ (T.α eR)) = aR' := by
                  dsimp only [projD]; rw [dif_pos haR_notR6]
                rw [hp1, hp2]
                have hstep : T'.φ dR' = aR' := val3_inj (by
                  rw [hφ'_val]
                  by_cases hm0 : m = 0
                  · have haL_αeR : aL = T.α eR := by rw [haL_eq_ys2, ← hys_last, hm0]
                    have haR_bL : aR = bL := by
                      dsimp only [aR, bL]; rw [← haL_αeR]; simp [aL, pow_succ', Equiv.Perm.mul_apply]
                    rw [if_pos hm0]; simp [dR', aR', mkD', val3, hαdL_ne_dR.symm, haR_bL]
                  · rw [if_neg hm0]; simp [dR', aR', mkD', val3, hαdL_ne_dR.symm, hdR_ne_bL])
                rw [← hstep, T'.face_φ]
  have hprojD_well : ∀ x y : D, T.φ.SameCycle x y → T'.face (projD x) = T'.face (projD y) := by
    intro x y hxy
    obtain ⟨n, hn⟩ := (sameCycle_iff_exists_pow T.φ x y).mp hxy
    rw [← hn]
    clear hxy hn
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hprojD_face_φ, ih]
  let qF : T.Face → T'.Face := fun f =>
    Quotient.liftOn f (fun x => T'.face (projD x)) hprojD_well
  have hqF_face : ∀ x : D, qF (T.face x) = T'.face (projD x) := fun _ => rfl
  -- Star face identifications for qF:
  have hqF_out : qF (T.face d₀) = T'.face d₀' := by
    rw [hqF_face, show d₀ = val3 d₀' from rfl, hprojD_val]
  have hqF_FL : qF (T.face d) = T'.face ((T'.σ ^ i) d₀') := by
    rw [hqF_face]
    have hp_d : projD d = αdL' := by dsimp only [projD]; rw [dif_neg (by simp), if_pos (Or.inl rfl)]
    rw [hp_d]
    have hα : αdL' = T'.α ((T'.σ ^ (i - 1)) d₀') := val3_inj (by
      rw [hval3_α, hstar'_pow (i - 1) (by omega), if_pos le_rfl])
    rw [hα, T'.face_α_eq_face_σ]
    congr 1
    have hpow_step : T'.σ ((T'.σ ^ (i - 1)) d₀') = (T'.σ ^ ((i - 1) + 1)) d₀' := by
      rw [pow_succ', Equiv.Perm.mul_apply]
    exact hpow_step.trans (congrArg (fun r => (T'.σ ^ r) d₀') (by omega))
  have hqF_FR : qF (T.face dR) = T'.face ((T'.σ ^ (i + m)) d₀') := by
    rw [hqF_face]
    have hp_dR : projD dR = dR' := by dsimp only [projD]; rw [dif_pos hdR_ok]
    rw [hp_dR]
    have hdR_eq : dR' = (T'.σ ^ (i + m)) d₀' := val3_inj (by
      rw [hstar'_pow (i + m) (by omega), if_neg (by omega), if_neg (by omega)]
      simp [dR', dR, mkD', val3, show i + m + 1 - m = i + 1 by omega])
    rw [hdR_eq]
  have hqF_left : ∀ r, r < i - 1 → qF (T.face (ds (r + 1))) = T'.face ((T'.σ ^ (r + 1)) d₀') := by
    intro r hr
    rw [hqF_face]
    have heq : projD (ds (r + 1)) = (T'.σ ^ (r + 1)) d₀' := val3_inj (by
      dsimp only [projD]; rw [dif_pos (hds_notR6 (r + 1) (by omega) (by omega))]
      rw [hstar'_pow (r + 1) (by omega), if_pos (by omega)])
    rw [heq]
  have hqF_right : ∀ r, i < r → r < k → qF (T.face (ds (r + 1))) = T'.face ((T'.σ ^ (r + m)) d₀') := by
    intro r hr1 hr2
    rw [hqF_face]
    have heq : projD (ds (r + 1)) = (T'.σ ^ (r + m)) d₀' := val3_inj (by
      dsimp only [projD]; rw [dif_pos (hds_notR6 (r + 1) (by omega) (by omega))]
      rw [hstar'_pow (r + m) (by omega), if_neg (by omega), if_neg (by omega)]
      simp [mkD', val3, show r + m + 1 - m = r + 1 by omega])
    rw [heq]
  -- Surjectivity of qF on {f // f ≠ F_L ∧ f ≠ F_R}, and hence bijectivity by cardinality!
  have hFL_ne_FR : T.face d ≠ T.face dR := fun h => by
    have := T.star_face_inj hT d₀ (r := i) (s := i + 1) (by omega) (by omega) h; omega
  have hFL_ne_out : T.face d ≠ T.face d₀ := fun h => by
    have := T.star_face_inj hT d₀ (r := i) (s := 0) (by omega) (by omega) h; omega
  have hFR_ne_out : T.face dR ≠ T.face d₀ := fun h => by
    have := T.star_face_inj hT d₀ (r := i + 1) (s := 0) (by omega) (by omega) h; omega
  have hfLstar_ne : T.face bL ≠ T.face d ∧ T.face bL ≠ T.face dR := by
    constructor
    · intro h
      rcases T.tri_face_darts hT d bL h with h1 | h1 | h1
      · exact hbL_notR6.1 h1
      · exact hbL_notR6.2.2.1 h1
      · exact hαdL_ne_bL (h1.trans hφ2_d).symm
    · intro h
      rcases T.tri_face_darts hT dR bL h with h1 | h1 | h1
      · exact hdR_ne_bL h1.symm
      · exact hbL_notR6.2.2.2.2.1 h1
      · exact hbL_notR6.2.1 (h1.trans hφ2_dR)
  have hfRstar_ne : T.face aR ≠ T.face d ∧ T.face aR ≠ T.face dR := by
    constructor
    · intro h
      rcases T.tri_face_darts hT d aR h with h1 | h1 | h1
      · exact haR_notR6.1 h1
      · exact haR_notR6.2.2.1 h1
      · rw [hφ2_d] at h1
        have : T.src aR = T.src (T.α dL) := congrArg T.src h1
        rw [T.src_φ, hαeR_dst] at this; exact hwL_ne_wR this.symm
    · intro h
      rcases T.tri_face_darts hT dR aR h with h1 | h1 | h1
      · have : T.src aR = T.src dR := congrArg T.src h1
        rw [T.src_φ, hαeR_dst, hds_src] at this; exact hwR_ne_v0 this
      · exact haR_notR6.2.2.2.2.1 h1
      · exact haR_notR6.2.1 (h1.trans hφ2_dR)
  have hqF_surj_restr : Function.Surjective
      (fun f : {f : T.Face // f ≠ T.face d ∧ f ≠ T.face dR} => qF f.1) := by
    intro f'
    induction f' using Quotient.ind with
    | _ x' =>
      change ∃ f : {f : T.Face // f ≠ T.face d ∧ f ≠ T.face dR}, qF f.1 = T'.face x'
      by_cases hx1 : T.face (val3 x') = T.face d
      · refine ⟨⟨T.face bL, hfLstar_ne⟩, ?_⟩
        rw [hqF_face, show projD bL = bL' by dsimp only [projD]; rw [dif_pos hbL_notR6]]
        have hx_eq : x' = αdL' := val3_inj (by
          rcases T.tri_face_darts hT d (val3 x') hx1 with h | h | h
          · exact ((hnotR6_val3 x').1 h).elim
          · exact ((hnotR6_val3 x').2.2.1 h).elim
          · exact h.trans hφ2_d)
        rw [hx_eq]
        have hstep : T'.φ bL' = αdL' := val3_inj (by
          rw [hφ'_val]; by_cases hm0 : m = 0
          · rw [if_pos hm0, if_neg hαdL_ne_bL.symm, if_neg hdR_ne_bL.symm, if_pos rfl]
          · rw [if_neg hm0, if_neg hαdL_ne_bL.symm, if_pos rfl])
        rw [← hstep, T'.face_φ]
      · by_cases hx2 : T.face (val3 x') = T.face dR
        · refine ⟨⟨T.face aR, hfRstar_ne⟩, ?_⟩
          rw [hqF_face, show projD aR = aR' by dsimp only [projD]; rw [dif_pos haR_notR6]]
          have hx_eq : x' = dR' := val3_inj (by
            rcases T.tri_face_darts hT dR (val3 x') hx2 with h | h | h
            · exact h
            · exact ((hnotR6_val3 x').2.2.2.2.1 h).elim
            · exact ((hnotR6_val3 x').2.1 (h.trans hφ2_dR)).elim)
          rw [hx_eq]
          have hstep : T'.φ dR' = aR' := val3_inj (by
            rw [hφ'_val]; by_cases hm0 : m = 0
            · have haL_αeR : aL = T.α eR := by rw [haL_eq_ys2, ← hys_last, hm0]
              have haR_bL : aR = bL := by
                dsimp only [aR, bL]; rw [← haL_αeR]; simp [aL, pow_succ', Equiv.Perm.mul_apply]
              rw [if_pos hm0]; simp [dR', aR', mkD', val3, hαdL_ne_dR.symm, haR_bL]
            · rw [if_neg hm0]; simp [dR', aR', mkD', val3, hαdL_ne_dR.symm, hdR_ne_bL])
          rw [← hstep, T'.face_φ]
        · exact ⟨⟨T.face (val3 x'), hx1, hx2⟩, by rw [hqF_face, hprojD_val]⟩
  have hF_card : Fintype.card {f : T.Face // f ≠ T.face d ∧ f ≠ T.face dR} = Fintype.card T'.Face := by
    have hE' : T'.E + 3 = T.E := by
      have h1 := T.contractEdge_E d
      have h2 := M₁.deleteEdge_E eL₁
      have h3 := M₂.deleteEdge_E eR₂
      dsimp only [M₁, M₂, T'] at h1 h2 h3 ⊢; omega
    have hF' : T'.F + 2 = T.F := by
      have hg1 : T.V + T.F = T.E + 2 := hT.1.2
      have hg2 : T'.V + T'.F = T'.E + 2 := hg0'.2
      omega
    have hsub : (Finset.univ.filter fun f : T.Face => f ≠ T.face d ∧ f ≠ T.face dR) =
        (Finset.univ.erase (T.face d)).erase (T.face dR) := by
      ext f; simp [and_comm]
    rw [Fintype.card_subtype, hsub, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hFL_ne_FR.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    rw [DartMap.F, numCycles_eq_card] at hF'
    rw [DartMap.F, numCycles_eq_card] at hF'
    change Fintype.card T'.Face + 2 = Fintype.card T.Face at hF'
    omega
  have hqF_bij : Function.Bijective (fun f : {f : T.Face // f ≠ T.face d ∧ f ≠ T.face dR} => qF f.1) :=
    (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hqF_surj_restr, hF_card⟩
  have hqF_inj : ∀ f₁ f₂ : T.Face, f₁ ≠ T.face d → f₁ ≠ T.face dR →
      f₂ ≠ T.face d → f₂ ≠ T.face dR → qF f₁ = qF f₂ → f₁ = f₂ := fun f₁ f₂ h1a h1b h2a h2b heq =>
    congrArg Subtype.val (hqF_bij.1 (a₁ := ⟨f₁, h1a, h1b⟩) (a₂ := ⟨f₂, h2a, h2b⟩) heq)
  have hqF_ne_out : ∀ f : T.Face, f ≠ T.face d₀ → qF f ≠ T'.face d₀' := by
    intro f hf heq
    by_cases h1 : f = T.face d
    · rw [h1, hqF_FL] at heq
      have := T'.star_face_inj hT' d₀' (r := i) (s := 0) (by omega) (by omega) heq; omega
    · by_cases h2 : f = T.face dR
      · rw [h2, hqF_FR] at heq
        have := T'.star_face_inj hT' d₀' (r := i + m) (s := 0) (by omega) (by omega) heq; omega
      · exact hf (hqF_inj f (T.face d₀) h1 h2 hFL_ne_out.symm hFR_ne_out.symm (heq.trans hqF_out.symm))
  -- Incidence preservation:
  have hinc_pres : ∀ a : T.Vert, ∀ f : T.Face, T.incident a f → T'.incident (p a) (qF f) := by
    rintro a f ⟨x, rfl, rfl⟩
    by_cases hx : x ≠ d ∧ x ≠ T.α d ∧ x ≠ eL ∧ x ≠ T.α eL ∧ x ≠ eR ∧ x ≠ T.α eR
    · refine ⟨mkD' x hx, (hp_src (mkD' x hx)).symm, ?_⟩
      rw [hqF_face]; dsimp only [projD]; rw [dif_pos hx]
    · push Not at hx
      by_cases h1 : x = d
      · subst h1
        refine ⟨(T'.σ ^ i) d₀', ?_, hqF_FL.symm⟩
        rw [T'.src_σ_pow, ← hp_src d₀']; exact congrArg p hd_src.symm
      · by_cases h2 : x = T.α d
        · subst h2
          have hface : T.face (T.α d) = T.face dR := by rw [← hφ_αd, T.face_φ]
          refine ⟨(T'.σ ^ (i + m)) d₀', ?_, by rw [hface, hqF_FR]⟩
          rw [T'.src_σ_pow, ← hp_src d₀']
          exact (hp_eq v₀ u).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · by_cases h3 : x = eL
          · subst h3
            have hface : T.face eL = T.face d := T.face_φ d
            refine ⟨(T'.σ ^ i) d₀', ?_, by rw [hface, hqF_FL]⟩
            rw [T'.src_σ_pow, ← hp_src d₀', heL_src]
            exact (hp_eq v₀ u).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
          · by_cases h4 : x = T.α eL
            · subst h4
              refine ⟨αdL', ?_, ?_⟩
              · rw [← hp_src αdL']; exact congrArg p hαeL_src.symm
              · rw [hqF_face]; dsimp only [projD]; rw [dif_neg (by simp), if_pos (Or.inr (Or.inr rfl))]
            · by_cases h5 : x = eR
              · subst h5
                have hface : T.face eR = T.face dR := T.face_φ dR
                refine ⟨T'.φ dR', ?_, ?_⟩
                · rw [T'.src_φ, ← hp_dst dR']; exact congrArg p heR_src.symm
                · rw [T'.face_φ, hface, hqF_face]
                  dsimp only [projD]; rw [dif_pos hdR_ok]
              · have h6 : x = T.α eR := hx h1 h2 h3 h4 h5
                subst h6
                refine ⟨dR', ?_, ?_⟩
                · rw [← hp_src dR', hds_src, hαeR_src]
                  exact (hp_eq v₀ u).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
                · rw [hqF_face]; dsimp only [projD]
                  rw [dif_neg (by simp), if_neg (by simp [hαeR_ne_d, hαeR_ne_eL, hαeR_ne_αeL])]
  -- Faces incident to u map into G'_r for i - 1 <= r <= i - 1 + m!
  have hinc_u : ∀ f : T.Face, T.incident u f →
      f ≠ T.face d₀ ∧ ∃ r, i - 1 ≤ r ∧ r ≤ i - 1 + m ∧ qF f = T'.face ((T'.σ ^ (r + 1)) d₀') := by
    intro f hfu
    obtain ⟨t, htlt, rfl⟩ := (T.star_v0_incident_iff (T.α d) f).mp hfu
    have ht_le : t ≤ m + 2 := by change t < T.vertDeg u at htlt; omega
    have hex_r : ∃ r, i - 1 ≤ r ∧ r ≤ i - 1 + m ∧
        qF (T.face (ys t)) = T'.face ((T'.σ ^ (r + 1)) d₀') := by
      by_cases ht0 : t = 0
      · subst ht0
        have hface : T.face (T.α d) = T.face dR := by rw [← hφ_αd, T.face_φ]
        exact ⟨i - 1 + m, by omega, le_rfl, by rw [hys_0, hface, hqF_FR, show i - 1 + m + 1 = i + m by omega]⟩
      · by_cases ht1 : t = 1
        · subst ht1
          have hface : T.face eL = T.face d := T.face_φ d
          exact ⟨i - 1, le_rfl, by omega, by rw [hys_1, hface, hqF_FL, show i - 1 + 1 = i by omega]⟩
        · by_cases htlast : t = m + 2
          · subst htlast
            refine ⟨i - 1 + m, by omega, le_rfl, ?_⟩
            rw [hys_last, hqF_face]
            have hp_αeR : projD (T.α eR) = dR' := by
              dsimp only [projD]; rw [dif_neg (by simp), if_neg (by simp [hαeR_ne_d, hαeR_ne_eL, hαeR_ne_αeL])]
            have hdR_eq : dR' = (T'.σ ^ (i + m)) d₀' := val3_inj (by
              rw [hstar'_pow (i + m) (by omega), if_neg (by omega), if_neg (by omega)]
              simp [dR', dR, mkD', val3, show i + m + 1 - m = i + 1 by omega])
            rw [hp_αeR, hdR_eq, show i - 1 + m + 1 = i + m by omega]
          · refine ⟨i + t - 3, by omega, by omega, ?_⟩
            rw [hqF_face]
            have heq : projD (ys t) = (T'.σ ^ (i + t - 2)) d₀' := val3_inj (by
              dsimp only [projD]; rw [dif_pos (hys_notR6 t (by omega) (by omega))]
              rw [hstar'_pow (i + t - 2) (by omega), if_neg (by omega), if_pos (by omega)]
              simp [mkD', val3, show i + t - 2 - i + 2 = t by omega])
            rw [heq, show i + t - 3 + 1 = i + t - 2 by omega]
    obtain ⟨r, hr1, hr2, hrq⟩ := hex_r
    refine ⟨?_, r, hr1, hr2, hrq⟩
    intro heq
    rw [heq, hqF_out] at hrq
    have := T'.star_face_inj hT' d₀' (r := 0) (s := r + 1) (by omega) (by omega) hrq
    omega
  -- Assemble the full result!
  refine ⟨i, m, D', inferInstance, T', d₀', hi1, hik, hT', hV', ?_,
    p, qF, ?_, ?_, hp_eq, ?_, ?_, hqF_out, hqF_ne_out, hqF_FL, hqF_FR,
    hqF_left, hqF_right, hqF_inj, ?_, hinc_pres, hinc_u⟩
  · omega
  · exact hp_src d₀'
  · rw [← hp_src d₀']; exact (hp_eq u v₀).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  · intro r hr
    rw [← hp_dst ((T'.σ ^ r) d₀'), hstar'_pow r (by omega), if_pos hr]
  · intro r hr1 hr2
    rw [← hp_dst ((T'.σ ^ r) d₀'), hstar'_pow r (by omega), if_neg (by omega), if_neg (by omega)]
  · intro f' hf'
    obtain ⟨⟨f, hf1, hf2⟩, rfl⟩ := hqF_surj_restr f'
    exact ⟨f, fun h => hf' (h ▸ hqF_out), hf1, hf2, rfl⟩

end TriangulationContraction
end
end DartMap

-- ============================================================================
-- Section 6: Face-Region Partition Induction and Straight-Line Drawing
-- ============================================================================

namespace StraightLine
noncomputable section
open scoped Classical
open PermCycles DartMap OMA.S_wp_harborth_s_conjecture

abbrev IntFace {D : Type} (T : DartMap D) (d₀ : D) : Type :=
  {f : T.Face // f ≠ T.face d₀}

def regSet {D : Type} [Fintype D] {T : DartMap D} {d₀ : D}
    (reg : T.Vert → IntFace T d₀ → Fin 3) (z : T.Vert) (c : Fin 3) : Finset (IntFace T d₀) :=
  Finset.univ.filter fun F => reg z F = c

lemma mem_regSet {D : Type} [Fintype D] {T : DartMap D} {d₀ : D}
    (reg : T.Vert → IntFace T d₀ → Fin 3) (z : T.Vert) (c : Fin 3) (F : IntFace T d₀) :
    F ∈ regSet reg z c ↔ reg z F = c := by
  simp [regSet]

-- Existence of the Schnyder face-region partition by induction on T.V!
set_option maxHeartbeats 800000 in
theorem exists_face_region {D : Type} [Fintype D] (T : DartMap D)
    (hT : T.IsTriangulation) (hV3 : 3 ≤ T.V) (d₀ : D) :
    ∃ reg : T.Vert → IntFace T d₀ → Fin 3,
      (∀ F : IntFace T d₀,
        reg (T.src d₀) F = 0 ∧
        reg (T.dst d₀) F = 1 ∧
        reg (T.dst ((T.σ ^ (T.vertDeg (T.src d₀) - 1)) d₀)) F = 2) ∧
      (∀ r, r ≤ T.vertDeg (T.src d₀) - 1 →
        ∀ j (hj : j < T.vertDeg (T.src d₀) - 1),
          let Gj : IntFace T d₀ := ⟨T.face ((T.σ ^ (j + 1)) d₀), fun heq => by
            have := T.star_face_inj hT d₀ (r := j + 1) (s := 0) (by omega) (by omega) heq; omega⟩
          (j < r → reg (T.dst ((T.σ ^ r) d₀)) Gj = 2) ∧
          (r ≤ j → reg (T.dst ((T.σ ^ r) d₀)) Gj = 1)) ∧
      (∀ z : T.Vert, z ≠ T.src d₀ →
        (∀ j (hj : j < T.vertDeg (T.src d₀) - 1),
          let Gj : IntFace T d₀ := ⟨T.face ((T.σ ^ (j + 1)) d₀), fun heq => by
            have := T.star_face_inj hT d₀ (r := j + 1) (s := 0) (by omega) (by omega) heq; omega⟩
          reg z Gj ≠ 0) ∧
        (∀ r s (hr : r < T.vertDeg (T.src d₀) - 1) (hs : s < T.vertDeg (T.src d₀) - 1),
          let Gr : IntFace T d₀ := ⟨T.face ((T.σ ^ (r + 1)) d₀), fun heq => by
            have := T.star_face_inj hT d₀ (r := r + 1) (s := 0) (by omega) (by omega) heq; omega⟩
          let Gs : IntFace T d₀ := ⟨T.face ((T.σ ^ (s + 1)) d₀), fun heq => by
            have := T.star_face_inj hT d₀ (r := s + 1) (s := 0) (by omega) (by omega) heq; omega⟩
          r ≤ s → reg z Gr = 1 → reg z Gs = 1)) ∧
      (∀ (F : IntFace T d₀) (a z : T.Vert),
        T.incident a F.1 → z ≠ a → regSet reg a (reg z F) ⊂ regSet reg z (reg z F)) := by
  generalize hn : T.V = n
  induction n using Nat.strong_induction_on generalizing D with
  | h n ih =>
    let v₀ := T.src d₀
    let deg := T.vertDeg (T.src d₀)
    have hdeg2 : 2 ≤ deg := T.tri_vertDeg_ge_two hT (T.src d₀)
    let k := deg - 1
    let w : ℕ → T.Vert := fun r => T.dst ((T.σ ^ r) d₀)
    have hw_ne_v0 : ∀ r, w r ≠ v₀ := fun r h =>
      hT.2.1.1 ((T.σ ^ r) d₀) ((T.src_σ_pow r d₀).trans h.symm)
    have hG_ne : ∀ j, j < k → T.face ((T.σ ^ (j + 1)) d₀) ≠ T.face d₀ := fun j hj heq => by
      have := T.star_face_inj hT d₀ (r := j + 1) (s := 0) (by omega) (by omega) heq; omega
    let G : ∀ j, j < k → IntFace T d₀ := fun j hj => ⟨T.face ((T.σ ^ (j + 1)) d₀), hG_ne j hj⟩
    by_cases hV4 : 4 ≤ T.V
    · -- Inductive step: contract a contractible edge at v₀!
      obtain ⟨i, m, D', hF', T', d₀', hi1, hik, hT', hV', hk', p, qF,
        hp_v0, hp_u, hp_eq, hw'_left, hw'_right, hqF_out, hqF_ne_out,
        hqF_FL, hqF_FR, hqF_left, hqF_right, hqF_inj, hqF_surj, hinc_pres, hinc_u⟩ :=
        T.contractTriangulation hT hV4 d₀
      obtain ⟨reg', hI_out', hI_nbr', hI_star', hI_face'⟩ :=
        ih T'.V (by omega) T' hT' (by omega) d₀' rfl
      let v₀' := T'.src d₀'
      let deg' := T'.vertDeg (T'.src d₀')
      have hdeg'2 : 2 ≤ deg' := T'.tri_vertDeg_ge_two hT' (T'.src d₀')
      let k' := deg' - 1
      have hk'_eq : k' = k - 1 + m := hk'
      let w' : ℕ → T'.Vert := fun r => T'.dst ((T'.σ ^ r) d₀')
      have hG'_ne : ∀ j, j < k' → T'.face ((T'.σ ^ (j + 1)) d₀') ≠ T'.face d₀' := fun j hj heq => by
        have := T'.star_face_inj hT' d₀' (r := j + 1) (s := 0) (by omega) (by omega) heq; omega
      let G' : ∀ j, j < k' → IntFace T' d₀' := fun j hj => ⟨T'.face ((T'.σ ^ (j + 1)) d₀'), hG'_ne j hj⟩
      let qFi : IntFace T d₀ → IntFace T' d₀' := fun F => ⟨qF F.1, hqF_ne_out F.1 F.2⟩
      let u := w i
      let FL : IntFace T d₀ := G (i - 1) (by omega)
      let FR : IntFace T d₀ := G i (by omega)
      have hFL_val : FL.1 = T.face ((T.σ ^ i) d₀) := by
        change T.face ((T.σ ^ (i - 1 + 1)) d₀) = _; rw [show i - 1 + 1 = i by omega]
      have hFR_val : FR.1 = T.face ((T.σ ^ (i + 1)) d₀) := rfl
      have hFL_ne_FR : FL ≠ FR := fun h => by
        have h1 : T.face ((T.σ ^ i) d₀) = T.face ((T.σ ^ (i + 1)) d₀) :=
          hFL_val.symm.trans ((congrArg Subtype.val h).trans hFR_val)
        have := T.star_face_inj hT d₀ (r := i) (s := i + 1) (by omega) (by omega) h1; omega
      have hqFi_FL : qFi FL = G' (i - 1) (by omega) := Subtype.ext (by
        change qF FL.1 = T'.face ((T'.σ ^ (i - 1 + 1)) d₀')
        rw [hFL_val, hqF_FL, show i - 1 + 1 = i by omega])
      have hqFi_FR : qFi FR = G' (i - 1 + m) (by omega) := Subtype.ext (by
        change qF FR.1 = T'.face ((T'.σ ^ (i - 1 + m + 1)) d₀')
        rw [hFR_val, hqF_FR, show i - 1 + m + 1 = i + m by omega])
      have hqFi_G : ∀ j (hj : j < k),
          qFi (G j hj) = if hlt : j ≤ i - 1 then G' j (by omega) else G' (j - 1 + m) (by omega) := by
        intro j hj
        by_cases h1 : j < i - 1
        · rw [dif_pos (by omega)]; exact Subtype.ext (hqF_left j h1)
        · by_cases h2 : j = i - 1
          · rw [dif_pos (by omega)]
            apply Subtype.ext
            change qF (T.face ((T.σ ^ (j + 1)) d₀)) = T'.face ((T'.σ ^ (j + 1)) d₀')
            rw [show j + 1 = i by omega, hqF_FL]
          · by_cases h3 : j = i
            · rw [dif_neg (by omega)]
              apply Subtype.ext
              change qF (T.face ((T.σ ^ (j + 1)) d₀)) = T'.face ((T'.σ ^ (j - 1 + m + 1)) d₀')
              rw [h3, hqF_FR, show i - 1 + m + 1 = i + m by omega]
            · rw [dif_neg (by omega)]
              apply Subtype.ext
              change qF (T.face ((T.σ ^ (j + 1)) d₀)) = T'.face ((T'.σ ^ (j - 1 + m + 1)) d₀')
              rw [hqF_right j (by omega) hj, show j - 1 + m + 1 = j + m by omega]
      let wL' := w' (i - 1)
      let wR' := w' (i + m)
      have hwL'_eq : wL' = p (w (i - 1)) := hw'_left (i - 1) le_rfl
      have hwR'_eq : wR' = p (w (i + 1)) := by
        have h := hw'_right (i + m) le_rfl (by omega)
        simpa [wR', w', w, show i + m + 1 - m = i + 1 by omega] using h
      have hp_inj_ne : ∀ a b : T.Vert, a ≠ u → b ≠ u → p a = p b → a = b := by
        intro a b ha hb h
        rcases (hp_eq a b).mp h with h1 | ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h1
        · exact (hb h2).elim
        · exact (ha h1).elim
      have hwL_ne_u : w (i - 1) ≠ u := fun h => by
        have := T.star_w_inj hT d₀ (r := i - 1) (s := i) (by omega) (by omega) h; omega
      have hwR_ne_u : w (i + 1) ≠ u := fun h => by
        have := T.star_w_inj hT d₀ (r := i + 1) (s := i) (by omega) (by omega) h; omega
      have hwL'_ne_wR' : wL' ≠ wR' := fun h => by
        have := T'.star_w_inj hT' d₀' (r := i - 1) (s := i + m) (by omega) (by omega) h; omega
      -- Key disjointness: reg' wR' F' = 1 and reg' wL' F' = 2 cannot both hold!
      have hdisj : ∀ F' : IntFace T' d₀', ¬ (reg' wR' F' = 1 ∧ reg' wL' F' = 2) := by
        intro F' ⟨h1, h2⟩
        by_cases hi1' : i - 1 = 0
        · have hw0 : wL' = T'.dst d₀' := by simp [wL', w', hi1']
          rw [hw0, (hI_out' F').2.1] at h2; cases h2
        · have hinc : T'.incident wL' (G' (i - 2) (by omega)).1 :=
            (T'.star_face_incident_iff hT' d₀' (i - 2) wL').mpr
              (Or.inr (Or.inr (by simp [wL', w', show i - 2 + 1 = i - 1 by omega])))
          have hregR : reg' wR' (G' (i - 2) (by omega)) = 2 :=
            (hI_nbr' (i + m) (by omega) (i - 2) (by omega)).1 (by omega)
          have hsub := hI_face' (G' (i - 2) (by omega)) wL' wR' hinc hwL'_ne_wR'.symm
          rw [hregR] at hsub
          have hmem : F' ∈ regSet reg' wR' 2 := hsub.1 ((mem_regSet reg' wL' 2 F').mpr h2)
          rw [mem_regSet] at hmem
          rw [hmem] at h1; cases h1
      -- Define reg on T!
      let reg : T.Vert → IntFace T d₀ → Fin 3 := fun z F =>
        if z = u then
          if F = FL then 2
          else if F = FR then 1
          else if reg' wR' (qFi F) = 1 then 1
          else if reg' wL' (qFi F) = 2 then 2
          else 0
        else reg' (p z) (qFi F)
      have hreg_ne : ∀ z : T.Vert, z ≠ u → ∀ F : IntFace T d₀, reg z F = reg' (p z) (qFi F) :=
        fun z hz F => by simp [reg, hz]
      have hreg_u_FL : reg u FL = 2 := by simp [reg]
      have hreg_u_FR : reg u FR = 1 := by simp [reg, hFL_ne_FR.symm]
      have hreg_u_other : ∀ F : IntFace T d₀, F ≠ FL → F ≠ FR →
          reg u F = if reg' wR' (qFi F) = 1 then 1 else if reg' wL' (qFi F) = 2 then 2 else 0 :=
        fun F h1 h2 => by simp [reg, h1, h2]
      -- Helper: lifting strict witness F' to F ∉ {FL, FR} with qFi F = F'!
      have hlift_face : ∀ F' : IntFace T' d₀',
          ∃ F : IntFace T d₀, F ≠ FL ∧ F ≠ FR ∧ qFi F = F' := by
        intro F'
        obtain ⟨f, hfo, hfL, hfR, hfq⟩ := hqF_surj F'.1 F'.2
        exact ⟨⟨f, hfo⟩, fun h => hfL ((congrArg Subtype.val h).trans hFL_val),
          fun h => hfR ((congrArg Subtype.val h).trans hFR_val), Subtype.ext hfq⟩
      -- Helper: lifting strict region inclusion for old vertices a, b ≠ u!
      have hlift_ssub : ∀ a b : T.Vert, a ≠ u → b ≠ u → ∀ c : Fin 3,
          regSet reg' (p a) c ⊂ regSet reg' (p b) c → regSet reg a c ⊂ regSet reg b c := by
        intro a b ha hb c hsub
        rw [Finset.ssubset_iff_of_subset]
        · obtain ⟨F', hF'b, hF'a⟩ := Finset.exists_of_ssubset hsub
          obtain ⟨F, _, _, hFq⟩ := hlift_face F'
          refine ⟨F, ?_, ?_⟩
          · rw [mem_regSet, hreg_ne b hb, hFq]; exact (mem_regSet _ _ _ _).mp hF'b
          · rw [mem_regSet, hreg_ne a ha, hFq]; exact mt (mem_regSet _ _ _ _).mpr hF'a
        · intro F hF
          rw [mem_regSet, hreg_ne b hb]
          rw [mem_regSet, hreg_ne a ha] at hF
          exact (mem_regSet _ _ _ _).mp (hsub.1 ((mem_regSet _ _ _ _).mpr hF))
      -- Helper (U1): regSet reg (w (i+1)) 1 ⊂ regSet reg u 1
      have hU1 : regSet reg (w (i + 1)) 1 ⊂ regSet reg u 1 := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨FR, (mem_regSet _ _ _ _).mpr hreg_u_FR, ?_⟩
          rw [mem_regSet, hreg_ne _ hwR_ne_u, ← hwR'_eq, hqFi_FR]
          have h2 := (hI_nbr' (i + m) (by omega) (i - 1 + m) (by omega)).1 (by omega)
          rw [h2]; decide
        · intro F hF
          rw [mem_regSet, hreg_ne _ hwR_ne_u, ← hwR'_eq] at hF
          rw [mem_regSet]
          have hneL : F ≠ FL := by
            rintro rfl; rw [hqFi_FL] at hF
            have h2 := (hI_nbr' (i + m) (by omega) (i - 1) (by omega)).1 (by omega)
            rw [h2] at hF; cases hF
          have hneR : F ≠ FR := by
            rintro rfl; rw [hqFi_FR] at hF
            have h2 := (hI_nbr' (i + m) (by omega) (i - 1 + m) (by omega)).1 (by omega)
            rw [h2] at hF; cases hF
          rw [hreg_u_other F hneL hneR, if_pos hF]
      -- Helper (U2): regSet reg (w (i-1)) 2 ⊂ regSet reg u 2
      have hU2 : regSet reg (w (i - 1)) 2 ⊂ regSet reg u 2 := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨FL, (mem_regSet _ _ _ _).mpr hreg_u_FL, ?_⟩
          rw [mem_regSet, hreg_ne _ hwL_ne_u, ← hwL'_eq, hqFi_FL]
          have h1 := (hI_nbr' (i - 1) (by omega) (i - 1) (by omega)).2 le_rfl
          rw [h1]; decide
        · intro F hF
          rw [mem_regSet, hreg_ne _ hwL_ne_u, ← hwL'_eq] at hF
          rw [mem_regSet]
          have hneL : F ≠ FL := by
            rintro rfl; rw [hqFi_FL] at hF
            have h1 := (hI_nbr' (i - 1) (by omega) (i - 1) (by omega)).2 le_rfl
            rw [h1] at hF; cases hF
          have hneR : F ≠ FR := by
            rintro rfl; rw [hqFi_FR] at hF
            have h1 := (hI_nbr' (i - 1) (by omega) (i - 1 + m) (by omega)).2 (by omega)
            rw [h1] at hF; cases hF
          have hne1 : reg' wR' (qFi F) ≠ 1 := fun h1 => hdisj (qFi F) ⟨h1, hF⟩
          rw [hreg_u_other F hneL hneR, if_neg hne1, if_pos hF]
      -- Verify Invariant 1: I_out
      have hI_out : ∀ F : IntFace T d₀,
          reg v₀ F = 0 ∧ reg (w 0) F = 1 ∧ reg (w k) F = 2 := by
        intro F
        have hv0_ne_u : v₀ ≠ u := (hw_ne_v0 i).symm
        have hv1_ne_u : w 0 ≠ u := fun h => by
          have := T.star_w_inj hT d₀ (r := 0) (s := i) (by omega) (by omega) h; omega
        have hv2_ne_u : w k ≠ u := fun h => by
          have := T.star_w_inj hT d₀ (r := k) (s := i) (by omega) (by omega) h; omega
        have hp_v1 : p (w 0) = T'.dst d₀' := (hw'_left 0 (by omega)).symm
        have hp_v2 : p (w k) = w' k' := by
          have h := hw'_right k' (by omega) (by omega)
          simpa [w', w, show k' + 1 - m = k by omega] using h.symm
        rw [hreg_ne _ hv0_ne_u, hreg_ne _ hv1_ne_u, hreg_ne _ hv2_ne_u, hp_v0, hp_v1, hp_v2]
        exact hI_out' (qFi F)
      -- Verify Invariant 2: I_nbr
      have hI_nbr : ∀ r, r ≤ k → ∀ j (hj : j < k),
          (j < r → reg (w r) (G j hj) = 2) ∧ (r ≤ j → reg (w r) (G j hj) = 1) := by
        intro r hrk j hjk
        by_cases hri : r = i
        · rw [hri]
          constructor
          · intro hjr
            by_cases hjL : j = i - 1
            · subst hjL; exact hreg_u_FL
            · have hneL : G j hjk ≠ FL := fun h => hjL (by
                have h1 := congrArg Subtype.val h
                have := T.star_face_inj hT d₀ (r := j + 1) (s := i - 1 + 1) (by omega) (by omega) h1
                omega)
              have hneR : G j hjk ≠ FR := fun h => by
                have h1 := congrArg Subtype.val h
                have := T.star_face_inj hT d₀ (r := j + 1) (s := i + 1) (by omega) (by omega) h1
                omega
              rw [hreg_u_other _ hneL hneR, hqFi_G j hjk, dif_pos (by omega)]
              have hR2 : reg' wR' (G' j (by omega)) = 2 :=
                (hI_nbr' (i + m) (by omega) j (by omega)).1 (by omega)
              have hL2 : reg' wL' (G' j (by omega)) = 2 :=
                (hI_nbr' (i - 1) (by omega) j (by omega)).1 (by omega)
              rw [hR2, if_neg (by decide), if_pos hL2]
          · intro hrj
            by_cases hjR : j = i
            · subst hjR; exact hreg_u_FR
            · have hneL : G j hjk ≠ FL := fun h => by
                have h1 := congrArg Subtype.val h
                have := T.star_face_inj hT d₀ (r := j + 1) (s := i - 1 + 1) (by omega) (by omega) h1
                omega
              have hneR : G j hjk ≠ FR := fun h => hjR (by
                have h1 := congrArg Subtype.val h
                have := T.star_face_inj hT d₀ (r := j + 1) (s := i + 1) (by omega) (by omega) h1
                omega)
              rw [hreg_u_other _ hneL hneR, hqFi_G j hjk, dif_neg (by omega)]
              have hR1 : reg' wR' (G' (j - 1 + m) (by omega)) = 1 :=
                (hI_nbr' (i + m) (by omega) (j - 1 + m) (by omega)).2 (by omega)
              rw [if_pos hR1]
        · have hwr_ne : w r ≠ u := fun h => hri (T.star_w_inj hT d₀ (by omega) (by omega) h)
          rw [hreg_ne _ hwr_ne, hqFi_G j hjk]
          by_cases hlt : r < i
          · have hpr : p (w r) = w' r := (hw'_left r (by omega)).symm
            rw [hpr]
            split_ifs with hj1
            · exact hI_nbr' r (by omega) j (by omega)
            · constructor
              · intro hjr; omega
              · intro _; exact (hI_nbr' r (by omega) (j - 1 + m) (by omega)).2 (by omega)
          · have hpr : p (w r) = w' (r - 1 + m) := by
              have h := hw'_right (r - 1 + m) (by omega) (by omega)
              simpa [w', w, show r - 1 + m + 1 - m = r by omega] using h.symm
            rw [hpr]
            split_ifs with hj1
            · constructor
              · intro _; exact (hI_nbr' (r - 1 + m) (by omega) j (by omega)).1 (by omega)
              · intro hrj; omega
            · constructor
              · intro hjr; exact (hI_nbr' (r - 1 + m) (by omega) (j - 1 + m) (by omega)).1 (by omega)
              · intro hrj; exact (hI_nbr' (r - 1 + m) (by omega) (j - 1 + m) (by omega)).2 (by omega)
      -- Verify Invariant 3: I_star
      have hI_star : ∀ z : T.Vert, z ≠ v₀ →
          (∀ j (hj : j < k), reg z (G j hj) ≠ 0) ∧
          (∀ r s (hr : r < k) (hs : s < k), r ≤ s → reg z (G r hr) = 1 → reg z (G s hs) = 1) := by
        intro z hzv0
        by_cases hzu : z = u
        · subst hzu
          constructor
          · intro j hj
            by_cases hji : j < i
            · rw [(hI_nbr i (by omega) j hj).1 hji]; decide
            · rw [(hI_nbr i (by omega) j hj).2 (by omega)]; decide
          · intro r s hr hs hrs h1
            have hri : i ≤ r := by
              by_contra hlt
              rw [(hI_nbr i (by omega) r hr).1 (by omega)] at h1; cases h1
            exact (hI_nbr i (by omega) s hs).2 (by omega)
        · have hpz_ne : p z ≠ v₀' := fun h => hzv0 (hp_inj_ne z v₀ hzu (hw_ne_v0 i).symm (h.trans hp_v0.symm))
          constructor
          · intro j hj
            rw [hreg_ne z hzu, hqFi_G j hj]
            split_ifs with hj1
            · exact (hI_star' (p z) hpz_ne).1 j (by omega)
            · exact (hI_star' (p z) hpz_ne).1 (j - 1 + m) (by omega)
          · intro r s hr hs hrs h1
            rw [hreg_ne z hzu, hqFi_G s hs]
            rw [hreg_ne z hzu, hqFi_G r hr] at h1
            by_cases hrc : r ≤ i - 1
            · rw [dif_pos hrc] at h1
              by_cases hsc : s ≤ i - 1
              · rw [dif_pos hsc]
                exact (hI_star' (p z) hpz_ne).2 r s (by omega) (by omega) hrs h1
              · rw [dif_neg hsc]
                exact (hI_star' (p z) hpz_ne).2 r (s - 1 + m) (by omega) (by omega) (by omega) h1
            · rw [dif_neg hrc] at h1
              rw [dif_neg (by omega)]
              exact (hI_star' (p z) hpz_ne).2 (r - 1 + m) (s - 1 + m) (by omega) (by omega) (by omega) h1
      -- Verify Invariant 4: I_face!
      have hI_face : ∀ (F : IntFace T d₀) (a z : T.Vert),
          T.incident a F.1 → z ≠ a → regSet reg a (reg z F) ⊂ regSet reg z (reg z F) := by
        intro F a z hinc hza
        by_cases ha_u : a = u
        · -- Case 2: a = u, z ≠ u
          subst ha_u
          have hzu : z ≠ u := hza
          by_cases hzv0 : z = v₀
          · subst hzv0
            rw [(hI_out F).1]
            rw [Finset.ssubset_iff_of_subset]
            · refine ⟨FL, (mem_regSet _ _ _ _).mpr (hI_out FL).1, ?_⟩
              rw [mem_regSet, hreg_u_FL]; decide
            · intro K _; exact (mem_regSet _ _ _ _).mpr (hI_out K).1
          · have hpz_ne : p z ≠ v₀' := fun h => hzv0 (hp_inj_ne z v₀ hzu (hw_ne_v0 i).symm (h.trans hp_v0.symm))
            obtain ⟨_, r, hr1, hr2, hrq⟩ := hinc_u F.1 hinc
            have hqFi_r : qFi F = G' r (by omega) := Subtype.ext hrq
            have hreg_z : reg z F = reg' (p z) (G' r (by omega)) := by rw [hreg_ne z hzu, hqFi_r]
            have hne0 : reg z F ≠ 0 := by
              rw [hreg_z]; exact (hI_star' (p z) hpz_ne).1 r (by omega)
            have h12 : reg z F = 1 ∨ reg z F = 2 := by
              generalize hc : reg z F = c at hne0 ⊢
              fin_cases c
              · exact (hne0 rfl).elim
              · exact Or.inl rfl
              · exact Or.inr rfl
            rcases h12 with hc1 | hc2
            · -- c = 1: monotonicity gives reg' (p z) G'(i - 1 + m) = 1 -> R' wR' 1 ⊂ R' (p z) 1 -> R u 1 ⊂ R z 1!
              rw [hc1]
              have hreg_R : reg' (p z) (G' (i - 1 + m) (by omega)) = 1 :=
                (hI_star' (p z) hpz_ne).2 r (i - 1 + m) (by omega) (by omega) hr2 (hreg_z.symm.trans hc1)
              have hinc_wR' : T'.incident wR' (G' (i - 1 + m) (by omega)).1 :=
                (T'.star_face_incident_iff hT' d₀' (i - 1 + m) wR').mpr
                  (Or.inr (Or.inr (by simp [wR', w', show i - 1 + m + 1 = i + m by omega])))
              have hpz_ne_wR' : p z ≠ wR' := by
                intro h; rw [h] at hreg_R
                have h2 := (hI_nbr' (i + m) (by omega) (i - 1 + m) (by omega)).1 (by omega)
                rw [h2] at hreg_R; cases hreg_R
              have hsub' := hI_face' (G' (i - 1 + m) (by omega)) wR' (p z) hinc_wR' hpz_ne_wR'
              rw [hreg_R] at hsub'
              rw [Finset.ssubset_iff_of_subset]
              · obtain ⟨K', hK'z, hK'R⟩ := Finset.exists_of_ssubset hsub'
                obtain ⟨K, hKneL, hKneR, hKq⟩ := hlift_face K'
                refine ⟨K, ?_, ?_⟩
                · rw [mem_regSet, hreg_ne z hzu, hKq]; exact (mem_regSet _ _ _ _).mp hK'z
                · rw [mem_regSet, hreg_u_other K hKneL hKneR]
                  have hne1 : reg' wR' (qFi K) ≠ 1 := by
                    rw [hKq]; exact mt (mem_regSet _ _ _ _).mpr hK'R
                  rw [if_neg hne1]
                  split_ifs <;> decide
              · intro K hK
                rw [mem_regSet] at hK ⊢
                rw [hreg_ne z hzu]
                by_cases hKL : K = FL
                · subst hKL; rw [hreg_u_FL] at hK; cases hK
                · by_cases hKR : K = FR
                  · subst hKR; rw [hqFi_FR]; exact hreg_R
                  · rw [hreg_u_other K hKL hKR] at hK
                    have hR1 : reg' wR' (qFi K) = 1 := by
                      by_contra hne1
                      rw [if_neg hne1] at hK
                      split_ifs at hK <;> cases hK
                    exact (mem_regSet _ _ _ _).mp (hsub'.1 ((mem_regSet _ _ _ _).mpr hR1))
            · -- c = 2: monotonicity gives reg' (p z) G'(i - 1) = 2 -> R' wL' 2 ⊂ R' (p z) 2 -> R u 2 ⊂ R z 2!
              rw [hc2]
              have hreg_L : reg' (p z) (G' (i - 1) (by omega)) = 2 := by
                have hne0' : reg' (p z) (G' (i - 1) (by omega)) ≠ 0 :=
                  (hI_star' (p z) hpz_ne).1 (i - 1) (by omega)
                have hne1' : reg' (p z) (G' (i - 1) (by omega)) ≠ 1 := fun h1 => by
                  have := (hI_star' (p z) hpz_ne).2 (i - 1) r (by omega) (by omega) hr1 h1
                  rw [← hreg_z, hc2] at this; cases this
                have hfin : ∀ c : Fin 3, c ≠ 0 → c ≠ 1 → c = 2 := by decide
                exact hfin _ hne0' hne1'
              have hinc_wL' : T'.incident wL' (G' (i - 1) (by omega)).1 :=
                (T'.star_face_incident_iff hT' d₀' (i - 1) wL').mpr (Or.inr (Or.inl rfl))
              have hpz_ne_wL' : p z ≠ wL' := by
                intro h; rw [h] at hreg_L
                have h1 := (hI_nbr' (i - 1) (by omega) (i - 1) (by omega)).2 le_rfl
                rw [h1] at hreg_L; cases hreg_L
              have hsub' := hI_face' (G' (i - 1) (by omega)) wL' (p z) hinc_wL' hpz_ne_wL'
              rw [hreg_L] at hsub'
              rw [Finset.ssubset_iff_of_subset]
              · obtain ⟨K', hK'z, hK'L⟩ := Finset.exists_of_ssubset hsub'
                obtain ⟨K, hKneL, hKneR, hKq⟩ := hlift_face K'
                refine ⟨K, ?_, ?_⟩
                · rw [mem_regSet, hreg_ne z hzu, hKq]; exact (mem_regSet _ _ _ _).mp hK'z
                · rw [mem_regSet, hreg_u_other K hKneL hKneR]
                  have hne2 : reg' wL' (qFi K) ≠ 2 := by
                    rw [hKq]; exact mt (mem_regSet _ _ _ _).mpr hK'L
                  rw [if_neg hne2]
                  split_ifs <;> decide
              · intro K hK
                rw [mem_regSet] at hK ⊢
                rw [hreg_ne z hzu]
                by_cases hKL : K = FL
                · subst hKL; rw [hqFi_FL]; exact hreg_L
                · by_cases hKR : K = FR
                  · subst hKR; rw [hreg_u_FR] at hK; cases hK
                  · rw [hreg_u_other K hKL hKR] at hK
                    have hL2 : reg' wL' (qFi K) = 2 := by
                      by_cases h1 : reg' wR' (qFi K) = 1
                      · rw [if_pos h1] at hK; cases hK
                      · rw [if_neg h1] at hK
                        by_cases h2 : reg' wL' (qFi K) = 2
                        · exact h2
                        · rw [if_neg h2] at hK; cases hK
                    exact (mem_regSet _ _ _ _).mp (hsub'.1 ((mem_regSet _ _ _ _).mpr hL2))
        · by_cases hz_u : z = u
          · -- Case 3: z = u, a ≠ u!
            subst hz_u
            have hau : a ≠ u := Ne.symm hza
            have hinc' : T'.incident (p a) (qFi F).1 := hinc_pres a F.1 hinc
            by_cases hFL : F = FL
            · subst hFL
              rw [hreg_u_FL]
              have ha_case : a = v₀ ∨ a = w (i - 1) := by
                have h1 := (T.star_face_incident_iff hT d₀ (i - 1) a).mp hinc
                rcases h1 with h | h | h
                · exact Or.inl h
                · exact Or.inr h
                · exfalso; apply hau; simpa [u, w, show i - 1 + 1 = i by omega] using h
              rcases ha_case with rfl | rfl
              · rw [Finset.ssubset_iff_of_subset]
                · exact ⟨FL, (mem_regSet _ _ _ _).mpr hreg_u_FL, by rw [mem_regSet, (hI_out FL).1]; decide⟩
                · intro K hK; rw [mem_regSet, (hI_out K).1] at hK; cases hK
              · exact hU2
            · by_cases hFR : F = FR
              · subst hFR
                rw [hreg_u_FR]
                have ha_case : a = v₀ ∨ a = w (i + 1) := by
                  have h1 := (T.star_face_incident_iff hT d₀ i a).mp hinc
                  rcases h1 with h | h | h
                  · exact Or.inl h
                  · exact (hau h).elim
                  · exact Or.inr h
                rcases ha_case with rfl | rfl
                · rw [Finset.ssubset_iff_of_subset]
                  · exact ⟨FR, (mem_regSet _ _ _ _).mpr hreg_u_FR, by rw [mem_regSet, (hI_out FR).1]; decide⟩
                  · intro K hK; rw [mem_regSet, (hI_out K).1] at hK; cases hK
                · exact hU1
              · rw [hreg_u_other F hFL hFR]
                by_cases hR1 : reg' wR' (qFi F) = 1
                · -- Subcase 3a: c = 1
                  rw [if_pos hR1]
                  by_cases hpa : p a = wR'
                  · have ha_eq : a = w (i + 1) := hp_inj_ne a (w (i + 1)) hau hwR_ne_u (hpa.trans hwR'_eq)
                    rw [ha_eq]; exact hU1
                  · have hsub' := hI_face' (qFi F) (p a) wR' hinc' (Ne.symm hpa)
                    rw [hR1] at hsub'
                    have hsub1 : regSet reg a 1 ⊂ regSet reg (w (i + 1)) 1 :=
                      hlift_ssub a (w (i + 1)) hau hwR_ne_u 1 (by rw [← hwR'_eq]; exact hsub')
                    exact hsub1.trans hU1
                · rw [if_neg hR1]
                  by_cases hL2 : reg' wL' (qFi F) = 2
                  · -- Subcase 3b: c = 2
                    rw [if_pos hL2]
                    by_cases hpa : p a = wL'
                    · have ha_eq : a = w (i - 1) := hp_inj_ne a (w (i - 1)) hau hwL_ne_u (hpa.trans hwL'_eq)
                      rw [ha_eq]; exact hU2
                    · have hsub' := hI_face' (qFi F) (p a) wL' hinc' (Ne.symm hpa)
                      rw [hL2] at hsub'
                      have hsub2 : regSet reg a 2 ⊂ regSet reg (w (i - 1)) 2 :=
                        hlift_ssub a (w (i - 1)) hau hwL_ne_u 2 (by rw [← hwL'_eq]; exact hsub')
                      exact hsub2.trans hU2
                  · -- Subcase 3c: c = 0!
                    rw [if_neg hL2]
                    -- First show a ≠ v₀ (since F ∉ {FL, FR} and qFi F ≠ G'_r for r < i-1 or r >= i+m).
                    have ha_ne_v0 : a ≠ v₀ := by
                      rintro rfl
                      obtain ⟨r, hrdeg, hfr⟩ := (T.star_v0_incident_iff d₀ F.1).mp hinc
                      have hr0 : r ≠ 0 := fun h => F.2 (hfr.trans (by simp [h]))
                      have hri : r ≠ i := fun h => hFL (Subtype.ext (hfr.trans (by rw [h, hFL_val])))
                      have hri1 : r ≠ i + 1 := fun h => hFR (Subtype.ext (hfr.trans (by rw [h, hFR_val])))
                      have hFq : F = G (r - 1) (by omega) := Subtype.ext (by
                        rw [hfr]; change _ = T.face ((T.σ ^ (r - 1 + 1)) d₀); rw [show r - 1 + 1 = r by omega])
                      rw [hFq, hqFi_G (r - 1) (by omega)] at hR1 hL2
                      by_cases hlt : r - 1 ≤ i - 1
                      · rw [dif_pos hlt] at hL2
                        exact hL2 ((hI_nbr' (i - 1) (by omega) (r - 1) (by omega)).1 (by omega))
                      · rw [dif_neg hlt] at hR1
                        exact hR1 ((hI_nbr' (i + m) (by omega) (r - 1 - 1 + m) (by omega)).2 (by omega))
                    have hpa_ne_v0' : p a ≠ v₀' :=
                      fun h => ha_ne_v0 (hp_inj_ne a v₀ hau (hw_ne_v0 i).symm (h.trans hp_v0.symm))
                    -- Show R' (p a) 0 is disjoint from R' wR' 1 and from R' wL' 2!
                    have hdisj_R : ∀ K' : IntFace T' d₀', reg' (p a) K' = 0 → reg' wR' K' ≠ 1 := by
                      intro K' hK'0
                      by_cases hpa : p a = wR'
                      · rw [← hpa, hK'0]; decide
                      · have hsub' := hI_face' (qFi F) (p a) wR' hinc' (Ne.symm hpa)
                        generalize hc1 : reg' wR' (qFi F) = c1 at hR1 hsub'
                        fin_cases c1
                        · -- c1 = 0: R' (p a) 0 ⊂ R' wR' 0!
                          have hmem : K' ∈ regSet reg' wR' 0 := hsub'.1 ((mem_regSet _ _ _ _).mpr hK'0)
                          rw [(mem_regSet _ _ _ _).mp hmem]; decide
                        · exact (hR1 rfl).elim
                        · -- c1 = 2: R' (p a) 2 ⊂ R' wR' 2!
                          by_cases htop : i + m = k'
                          · have hw2 : wR' = w' k' := by simp [wR', htop]
                            rw [hw2, (hI_out' K').2.2]; decide
                          · have hpa_R1 : reg' (p a) (G' (i - 1 + m) (by omega)) = 1 := by
                              have hne0 : reg' (p a) (G' (i - 1 + m) (by omega)) ≠ 0 :=
                                (hI_star' (p a) hpa_ne_v0').1 (i - 1 + m) (by omega)
                              have hne2 : reg' (p a) (G' (i - 1 + m) (by omega)) ≠ 2 := fun h2 => by
                                have hinc_wR' : T'.incident wR' (G' (i - 1 + m) (by omega)).1 :=
                                  (T'.star_face_incident_iff hT' d₀' (i - 1 + m) wR').mpr
                                    (Or.inr (Or.inr (by simp [wR', w', show i - 1 + m + 1 = i + m by omega])))
                                have hrev := hI_face' (G' (i - 1 + m) (by omega)) wR' (p a) hinc_wR' hpa
                                rw [h2] at hrev
                                exact (hsub'.trans hrev).ne rfl
                              have hfin : ∀ c : Fin 3, c ≠ 0 → c ≠ 2 → c = 1 := by decide
                              exact hfin _ hne0 hne2
                            have hpa_next : reg' (p a) (G' (i + m) (by omega)) = 1 :=
                              (hI_star' (p a) hpa_ne_v0').2 (i - 1 + m) (i + m) (by omega) (by omega) (by omega) hpa_R1
                            have hinc_wR'2 : T'.incident wR' (G' (i + m) (by omega)).1 :=
                              (T'.star_face_incident_iff hT' d₀' (i + m) wR').mpr (Or.inr (Or.inl rfl))
                            have hsub2 := hI_face' (G' (i + m) (by omega)) wR' (p a) hinc_wR'2 hpa
                            rw [hpa_next] at hsub2
                            intro h1
                            have hmem : K' ∈ regSet reg' (p a) 1 := hsub2.1 ((mem_regSet _ _ _ _).mpr h1)
                            rw [(mem_regSet _ _ _ _).mp hmem] at hK'0; cases hK'0
                    have hdisj_L : ∀ K' : IntFace T' d₀', reg' (p a) K' = 0 → reg' wL' K' ≠ 2 := by
                      intro K' hK'0
                      by_cases hpa : p a = wL'
                      · rw [← hpa, hK'0]; decide
                      · have hsub' := hI_face' (qFi F) (p a) wL' hinc' (Ne.symm hpa)
                        generalize hc2 : reg' wL' (qFi F) = c2 at hL2 hsub'
                        fin_cases c2
                        · have hmem : K' ∈ regSet reg' wL' 0 := hsub'.1 ((mem_regSet _ _ _ _).mpr hK'0)
                          rw [(mem_regSet _ _ _ _).mp hmem]; decide
                        · -- c2 = 1: R' (p a) 1 ⊂ R' wL' 1!
                          by_cases hbot : i - 1 = 0
                          · have hw1 : wL' = T'.dst d₀' := by simp [wL', w', hbot]
                            rw [hw1, (hI_out' K').2.1]; decide
                          · have hpa_L2 : reg' (p a) (G' (i - 1) (by omega)) = 2 := by
                              have hne0 : reg' (p a) (G' (i - 1) (by omega)) ≠ 0 :=
                                (hI_star' (p a) hpa_ne_v0').1 (i - 1) (by omega)
                              have hne1 : reg' (p a) (G' (i - 1) (by omega)) ≠ 1 := fun h1 => by
                                have hinc_wL' : T'.incident wL' (G' (i - 1) (by omega)).1 :=
                                  (T'.star_face_incident_iff hT' d₀' (i - 1) wL').mpr (Or.inr (Or.inl rfl))
                                have hrev := hI_face' (G' (i - 1) (by omega)) wL' (p a) hinc_wL' hpa
                                rw [h1] at hrev
                                exact (hsub'.trans hrev).ne rfl
                              have hfin : ∀ c : Fin 3, c ≠ 0 → c ≠ 1 → c = 2 := by decide
                              exact hfin _ hne0 hne1
                            have hpa_prev : reg' (p a) (G' (i - 2) (by omega)) = 2 := by
                              have hne0 : reg' (p a) (G' (i - 2) (by omega)) ≠ 0 :=
                                (hI_star' (p a) hpa_ne_v0').1 (i - 2) (by omega)
                              have hne1 : reg' (p a) (G' (i - 2) (by omega)) ≠ 1 := fun h1 => by
                                have := (hI_star' (p a) hpa_ne_v0').2 (i - 2) (i - 1) (by omega) (by omega) (by omega) h1
                                rw [hpa_L2] at this; cases this
                              have hfin : ∀ c : Fin 3, c ≠ 0 → c ≠ 1 → c = 2 := by decide
                              exact hfin _ hne0 hne1
                            have hinc_wL'2 : T'.incident wL' (G' (i - 2) (by omega)).1 :=
                              (T'.star_face_incident_iff hT' d₀' (i - 2) wL').mpr
                                (Or.inr (Or.inr (by simp [wL', w', show i - 2 + 1 = i - 1 by omega])))
                            have hsub2 := hI_face' (G' (i - 2) (by omega)) wL' (p a) hinc_wL'2 hpa
                            rw [hpa_prev] at hsub2
                            intro h2
                            have hmem : K' ∈ regSet reg' (p a) 2 := hsub2.1 ((mem_regSet _ _ _ _).mpr h2)
                            rw [(mem_regSet _ _ _ _).mp hmem] at hK'0; cases hK'0
                        · exact (hL2 rfl).elim
                    rw [Finset.ssubset_iff_of_subset]
                    · -- Strict witness: lift G'(i - 1) to K₀ ∉ {FL, FR}!
                      obtain ⟨K₀, hK0L, hK0R, hK0q⟩ := hlift_face (G' (i - 1) (by omega))
                      refine ⟨K₀, ?_, ?_⟩
                      · rw [mem_regSet, hreg_u_other K₀ hK0L hK0R, hK0q]
                        have hR2 := (hI_nbr' (i + m) (by omega) (i - 1) (by omega)).1 (by omega)
                        have hL1 := (hI_nbr' (i - 1) (by omega) (i - 1) (by omega)).2 le_rfl
                        rw [hR2, hL1]; decide
                      · rw [mem_regSet, hreg_ne a hau, hK0q]
                        exact (hI_star' (p a) hpa_ne_v0').1 (i - 1) (by omega)
                    · intro K hK
                      rw [mem_regSet, hreg_ne a hau] at hK
                      have hKL : K ≠ FL := by
                        rintro rfl; rw [hqFi_FL] at hK
                        exact (hI_star' (p a) hpa_ne_v0').1 (i - 1) (by omega) hK
                      have hKR : K ≠ FR := by
                        rintro rfl; rw [hqFi_FR] at hK
                        exact (hI_star' (p a) hpa_ne_v0').1 (i - 1 + m) (by omega) hK
                      rw [mem_regSet, hreg_u_other K hKL hKR,
                        if_neg (hdisj_R (qFi K) hK), if_neg (hdisj_L (qFi K) hK)]
          · -- Case 1: a ≠ u and z ≠ u!
            have hpa_ne_pz : p z ≠ p a := fun h => hza (hp_inj_ne z a hz_u ha_u h)
            have hinc' : T'.incident (p a) (qFi F).1 := hinc_pres a F.1 hinc
            have hsub' := hI_face' (qFi F) (p a) (p z) hinc' hpa_ne_pz
            rw [hreg_ne z hz_u]
            exact hlift_ssub a z ha_u hz_u _ hsub'
      exact ⟨reg, hI_out, hI_nbr, hI_star, hI_face⟩
    · -- Base case: T.V = 3 -> deg = 2, k = 1, V = {v₀, w 0, w 1}!
      have hV3_eq : T.V = 3 := by omega
      have hdeg_le2 : deg ≤ 2 := by
        by_contra hgt
        have h3 : 3 ≤ deg := by omega
        have h01 : w 0 ≠ w 1 := fun h => by
          have := T.star_w_inj hT d₀ (r := 0) (s := 1) (by omega) (by omega) h; omega
        have h02 : w 0 ≠ w 2 := fun h => by
          have := T.star_w_inj hT d₀ (r := 0) (s := 2) (by omega) (by omega) h; omega
        have h12 : w 1 ≠ w 2 := fun h => by
          have := T.star_w_inj hT d₀ (r := 1) (s := 2) (by omega) (by omega) h; omega
        have hcard4 : ({v₀, w 0, w 1, w 2} : Finset T.Vert).card = 4 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
            Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [h12]
          · simp [h01, h02]
          · simp [(hw_ne_v0 0).symm, (hw_ne_v0 1).symm, (hw_ne_v0 2).symm]
        have hle := Finset.card_le_univ ({v₀, w 0, w 1, w 2} : Finset T.Vert)
        rw [DartMap.V, numCycles_eq_card] at hV3_eq
        change Fintype.card T.Vert = 3 at hV3_eq
        omega
      have hdeg_eq : deg = 2 := by omega
      have hk_eq : k = 1 := by omega
      have hw01 : w 0 ≠ w 1 := fun h => by
        have := T.star_w_inj hT d₀ (r := 0) (s := 1) (by omega) (by omega) h; omega
      have hallV : ∀ z : T.Vert, z = v₀ ∨ z = w 0 ∨ z = w 1 := by
        have hcard3 : ({v₀, w 0, w 1} : Finset T.Vert).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [hw01]
          · simp [(hw_ne_v0 0).symm, (hw_ne_v0 1).symm]
        have huniv : ({v₀, w 0, w 1} : Finset T.Vert) = Finset.univ := by
          apply Finset.eq_univ_of_card
          rw [hcard3]
          rw [DartMap.V, numCycles_eq_card] at hV3_eq
          exact hV3_eq.symm
        intro z
        have hz : z ∈ ({v₀, w 0, w 1} : Finset T.Vert) := by rw [huniv]; exact Finset.mem_univ z
        simpa using hz
      let reg : T.Vert → IntFace T d₀ → Fin 3 := fun z _ =>
        if z = v₀ then 0 else if z = w 0 then 1 else 2
      refine ⟨reg, ?_, ?_, ?_, ?_⟩
      · intro F
        refine ⟨?_, ?_, ?_⟩
        · dsimp only [reg]; change (if v₀ = v₀ then 0 else if v₀ = w 0 then 1 else 2) = 0; simp
        · dsimp only [reg]; change (if w 0 = v₀ then 0 else if w 0 = w 0 then 1 else 2) = 1
          rw [if_neg (hw_ne_v0 0), if_pos rfl]
        · dsimp only [reg]
          change (if w k = v₀ then 0 else if w k = w 0 then 1 else 2) = 2
          rw [hk_eq, if_neg (hw_ne_v0 1), if_neg hw01.symm]
      · intro r hr j hj
        have hj0 : j = 0 := by omega
        subst hj0
        constructor
        · intro hlt
          have hr1 : r = 1 := by omega
          subst hr1
          dsimp only [reg]; change (if w 1 = v₀ then 0 else if w 1 = w 0 then 1 else 2) = 2
          rw [if_neg (hw_ne_v0 1), if_neg hw01.symm]
        · intro hle
          have hr0 : r = 0 := by omega
          subst hr0
          dsimp only [reg]; change (if w 0 = v₀ then 0 else if w 0 = w 0 then 1 else 2) = 1
          rw [if_neg (hw_ne_v0 0), if_pos rfl]
      · intro z hzv0
        refine ⟨fun j hj => ?_, fun r s hr hs _ h1 => ?_⟩
        · dsimp only [reg]; rw [if_neg hzv0]; split_ifs <;> decide
        · exact h1
      · intro F a z _ hza
        have hreg_ne : reg a F ≠ reg z F := by
          rcases hallV a with rfl | rfl | rfl <;> rcases hallV z with rfl | rfl | rfl
          · exact (hza rfl).elim
          · simp [reg, hw_ne_v0 0]
          · simp [reg, hw_ne_v0 1, hw01.symm]
          · simp [reg, hw_ne_v0 0]
          · exact (hza rfl).elim
          · simp [reg, hw_ne_v0 0, hw_ne_v0 1, hw01.symm]
          · simp [reg, hw_ne_v0 1, hw01.symm]
          · simp [reg, hw_ne_v0 0, hw_ne_v0 1, hw01.symm]
          · exact (hza rfl).elim
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨F, (mem_regSet _ _ _ _).mpr rfl, by rw [mem_regSet]; exact hreg_ne⟩
        · intro K _; exact (mem_regSet _ _ _ _).mpr rfl

-- Every simple triangulation with V >= 3 has a plane straight-line drawing!
theorem triangulation_straight_line_drawing {D : Type} [Fintype D] (T : DartMap D)
    (hT : T.IsTriangulation) (hV3 : 3 ≤ T.V) :
    ∃ pos : T.Vert → Plane, IsPlaneStraightLineDrawing T.graph pos := by
  obtain ⟨d₀⟩ := hT.1.1.1
  obtain ⟨reg, _, _, _, hI_face⟩ := exists_face_region T hT hV3 d₀
  -- Derive (I_edge) from (I_face):
  have hI_edge : ∀ a b z : T.Vert, T.graph.Adj a b → z ≠ a → z ≠ b →
      ∃ c : Fin 3, regSet reg a c ⊂ regSet reg z c ∧ regSet reg b c ⊂ regSet reg z c := by
    rintro a b z ⟨_, e, rfl, rfl⟩ hza hzb
    have hne_f := T.tri_face_ne_α hT e
    by_cases hf : T.face e ≠ T.face d₀
    · let F : IntFace T d₀ := ⟨T.face e, hf⟩
      refine ⟨reg z F, hI_face F (T.src e) z ⟨e, rfl, rfl⟩ hza,
        hI_face F (T.dst e) z ⟨T.φ e, T.src_φ e, T.face_φ e⟩ hzb⟩
    · push Not at hf
      have hf' : T.face (T.α e) ≠ T.face d₀ := fun h => hne_f (hf.trans h.symm)
      let F : IntFace T d₀ := ⟨T.face (T.α e), hf'⟩
      have hinc_a : T.incident (T.src e) F.1 :=
        ⟨T.φ (T.α e), by rw [T.src_φ]; simp [DartMap.dst, T.α_sq], T.face_φ (T.α e)⟩
      refine ⟨reg z F, hI_face F (T.src e) z hinc_a hza,
        hI_face F (T.dst e) z ⟨T.α e, rfl, rfl⟩ hzb⟩
  let f : T.Vert → Fin 3 → ℝ := fun v c => ((regSet reg v c).card : ℝ)
  let C : ℝ := (Fintype.card (IntFace T d₀) : ℝ)
  have hf_sum : ∀ v : T.Vert, f v 0 + f v 1 + f v 2 = C := by
    intro v
    have hnat : Fintype.card (IntFace T d₀) = ∑ c : Fin 3, (regSet reg v c).card := by
      simpa [regSet] using (Finset.card_eq_sum_card_fiberwise (f := reg v)
        (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _))
    rw [Fin.sum_univ_three] at hnat
    dsimp only [f, C]
    exact_mod_cast hnat.symm
  have hedge : ∀ a b z : T.Vert, T.graph.Adj a b → z ≠ a → z ≠ b →
      ∃ c : Fin 3, f a c < f z c ∧ f b c < f z c := by
    intro a b z hab hza hzb
    obtain ⟨c, hca, hcb⟩ := hI_edge a b z hab hza hzb
    exact ⟨c, Nat.cast_lt.mpr (Finset.card_lt_card hca), Nat.cast_lt.mpr (Finset.card_lt_card hcb)⟩
  let pos : T.Vert → Plane := fun v => WithLp.toLp 2 ![f v 0, f v 1]
  have hpos_0 : ∀ v : T.Vert, pos v 0 = f v 0 := fun _ => rfl
  have hpos_1 : ∀ v : T.Vert, pos v 1 = f v 1 := fun _ => rfl
  have hconv_eq : ∀ (s t s' t' : ℝ) (u v x y : T.Vert),
      s + t = 1 → s' + t' = 1 →
      s • pos u + t • pos v = s' • pos x + t' • pos y →
      ∀ c : Fin 3, s * f u c + t * f v c = s' * f x c + t' * f y c := by
    intro s t s' t' u v x y hst hst' heq c
    have h0 : s * f u 0 + t * f v 0 = s' * f x 0 + t' * f y 0 := by
      have := congrArg (fun p : Plane => p 0) heq; simpa [hpos_0] using this
    have h1 : s * f u 1 + t * f v 1 = s' * f x 1 + t' * f y 1 := by
      have := congrArg (fun p : Plane => p 1) heq; simpa [hpos_1] using this
    fin_cases c
    · exact h0
    · exact h1
    · have huC : s * (f u 0 + f u 1 + f u 2) = s * C := by rw [hf_sum u]
      have hvC : t * (f v 0 + f v 1 + f v 2) = t * C := by rw [hf_sum v]
      have hxC : s' * (f x 0 + f x 1 + f x 2) = s' * C := by rw [hf_sum x]
      have hyC : t' * (f y 0 + f y 1 + f y 2) = t' * C := by rw [hf_sum y]
      have hC1 : (s + t) * C = (s' + t') * C := by rw [hst, hst']
      change s * f u 2 + t * f v 2 = s' * f x 2 + t' * f y 2
      linarith
  have hinj : Function.Injective pos := by
    intro u v hpos_eq
    by_contra huv
    -- Every vertex in T has degree >= 2, so u has a neighbor a ≠ v!
    have hex_nbr : ∃ a : T.Vert, T.graph.Adj u a ∧ a ≠ v := by
      induction u using Quotient.ind with
      | _ du =>
        change ∃ a : T.Vert, T.graph.Adj (T.src du) a ∧ a ≠ v
        have hdeg2 := T.tri_vertDeg_ge_two hT (T.src du)
        have h01 : T.dst ((T.σ ^ 0) du) ≠ T.dst ((T.σ ^ 1) du) := fun h => by
          have := T.star_w_inj hT du (r := 0) (s := 1) (by omega) (by omega) h; omega
        by_cases h0 : T.dst ((T.σ ^ 0) du) ≠ v
        · exact ⟨T.dst ((T.σ ^ 0) du), (T.star_adj_iff hT du _).mpr ⟨0, by omega, rfl⟩, h0⟩
        · push Not at h0
          exact ⟨T.dst ((T.σ ^ 1) du), (T.star_adj_iff hT du _).mpr ⟨1, by omega, rfl⟩,
            fun h1 => h01 (h0.trans h1.symm)⟩
    obtain ⟨a, hua, hav⟩ := hex_nbr
    obtain ⟨c, hcu, _⟩ := hedge u a v hua (Ne.symm huv) (Ne.symm hav)
    have hfc : f u c = f v c := by
      have := hconv_eq 1 0 1 0 u u v v (by ring) (by ring) (by simpa using hpos_eq) c
      linarith
    linarith
  refine ⟨pos, hinj, ?_, ?_⟩
  · -- No vertex lies in an open edge segment:
    rintro u v huv w ⟨s, t, hs, ht, hst, heq⟩
    have hwu : w ≠ u := by
      intro hwu_eq; rw [hwu_eq] at heq
      have hvu : pos v = pos u := by
        have h1 : t • (pos v - pos u) = 0 := by
          have : s • pos u + t • pos v - (s + t) • pos u = 0 := by rw [hst, one_smul, heq, sub_self]
          rw [add_smul] at this
          simpa [smul_sub] using this
        have h2 : pos v - pos u = 0 := (smul_eq_zero.mp h1).resolve_left (ne_of_gt ht)
        exact sub_eq_zero.mp h2
      exact huv.ne (hinj hvu.symm)
    have hwv : w ≠ v := by
      intro hwv_eq; rw [hwv_eq] at heq
      have huv' : pos u = pos v := by
        have h1 : s • (pos u - pos v) = 0 := by
          have : s • pos u + t • pos v - (s + t) • pos v = 0 := by rw [hst, one_smul, heq, sub_self]
          rw [add_smul] at this
          simpa [smul_sub] using this
        have h2 : pos u - pos v = 0 := (smul_eq_zero.mp h1).resolve_left (ne_of_gt hs)
        exact sub_eq_zero.mp h2
      exact huv.ne (hinj huv')
    obtain ⟨c, hcu, hcv⟩ := hedge u v w huv hwu hwv
    have hfc : s * f u c + t * f v c = f w c := by
      have := hconv_eq s t 1 0 u v w w hst (by ring) (by simpa using heq) c
      linarith
    have h1 : s * f u c < s * f w c := mul_lt_mul_of_pos_left hcu hs
    have h2 : t * f v c < t * f w c := mul_lt_mul_of_pos_left hcv ht
    have h3 : (s + t) * f w c = f w c := by rw [hst, one_mul]
    linarith
  · -- Distinct edges have disjoint open segments:
    intro u v x y huv hxy hne
    rw [Set.disjoint_left]
    rintro p ⟨s, t, hs, ht, hst, hp1⟩ ⟨s', t', hs', ht', hst', hp2⟩
    have heq : s • pos u + t • pos v = s' • pos x + t' • pos y := hp1.trans hp2.symm
    have hshared : ∀ (a b c : T.Vert) (s₁ t₁ s₂ t₂ : ℝ),
        T.graph.Adj a b → T.graph.Adj a c → b ≠ c →
        0 < s₁ → 0 < t₁ → s₁ + t₁ = 1 →
        0 < s₂ → 0 < t₂ → s₂ + t₂ = 1 →
        s₁ • pos a + t₁ • pos b = s₂ • pos a + t₂ • pos c → False := by
      intro a b c s₁ t₁ s₂ t₂ hab hac hbc hs1 ht1 hst1 hs2 ht2 hst2 heq'
      obtain ⟨c1, h1a, h1b⟩ := hedge a b c hab hac.ne.symm hbc.symm
      obtain ⟨c2, h2a, h2c⟩ := hedge a c b hac hab.ne.symm hbc
      have he1 := hconv_eq s₁ t₁ s₂ t₂ a b a c hst1 hst2 heq' c1
      have he2 := hconv_eq s₁ t₁ s₂ t₂ a b a c hst1 hst2 heq' c2
      have hlt1 : t₂ < t₁ := by
        have h1 : t₁ * (f b c1 - f a c1) = t₂ * (f c c1 - f a c1) := by
          have hs1' : s₁ = 1 - t₁ := by linarith
          have hs2' : s₂ = 1 - t₂ := by linarith
          rw [hs1', hs2'] at he1; linarith
        have h2 : t₁ * (f b c1 - f a c1) < t₁ * (f c c1 - f a c1) :=
          mul_lt_mul_of_pos_left (by linarith) ht1
        have h3 : t₂ * (f c c1 - f a c1) < t₁ * (f c c1 - f a c1) := by linarith
        exact lt_of_mul_lt_mul_right h3 (by linarith)
      have hlt2 : t₁ < t₂ := by
        have h1 : t₂ * (f c c2 - f a c2) = t₁ * (f b c2 - f a c2) := by
          have hs1' : s₁ = 1 - t₁ := by linarith
          have hs2' : s₂ = 1 - t₂ := by linarith
          rw [hs1', hs2'] at he2; linarith
        have h2 : t₂ * (f c c2 - f a c2) < t₂ * (f b c2 - f a c2) :=
          mul_lt_mul_of_pos_left (by linarith) ht2
        have h3 : t₁ * (f b c2 - f a c2) < t₂ * (f b c2 - f a c2) := by linarith
        exact lt_of_mul_lt_mul_right h3 (by linarith)
      linarith
    by_cases hux : u = x
    · subst hux
      have hvy : v ≠ y := fun h => hne (by rw [h])
      exact hshared u v y s t s' t' huv hxy hvy hs ht hst hs' ht' hst' heq
    · by_cases huy : u = y
      · subst huy
        have hvx : v ≠ x := fun h => hne (by rw [h, Sym2.eq_swap])
        exact hshared u v x s t t' s' huv hxy.symm hvx hs ht hst ht' hs' (by linarith)
          (by rw [add_comm (t' • pos u)]; exact heq)
      · by_cases hvx : v = x
        · subst hvx
          have huy' : u ≠ y := fun h => hne (by rw [h, Sym2.eq_swap])
          exact hshared v u y t s s' t' huv.symm hxy huy' ht hs (by linarith) hs' ht' hst'
            (by rw [add_comm (t • pos v)]; exact heq)
        · by_cases hvy : v = y
          · subst hvy
            have hux' : u ≠ x := fun h => hne (by rw [h])
            exact hshared v u x t s t' s' huv.symm hxy.symm hux' ht hs (by linarith) ht' hs'
              (by linarith) (by rw [add_comm (t • pos v), add_comm (t' • pos v)]; exact heq)
          · -- All 4 vertices u, v, x, y are pairwise distinct -> Fin 3 pigeonhole!
            obtain ⟨cx, hxu, hxv⟩ := hedge u v x huv (Ne.symm hux) (Ne.symm hvx)
            obtain ⟨cy, hyu, hyv⟩ := hedge u v y huv (Ne.symm huy) (Ne.symm hvy)
            obtain ⟨cu, hux', huy'⟩ := hedge x y u hxy hux huy
            obtain ⟨cv, hvx', hvy'⟩ := hedge x y v hxy hvx hvy
            have hcxy : cx ≠ cy := by
              rintro rfl
              have h := hconv_eq s t s' t' u v x y hst hst' heq cx
              have h1 : s * f u cx < s * f x cx := mul_lt_mul_of_pos_left hxu hs
              have h2 : t * f v cx < t * f x cx := mul_lt_mul_of_pos_left hxv ht
              have h3 : s * f u cx < s * f y cx := mul_lt_mul_of_pos_left hyu hs
              have h4 : t * f v cx < t * f y cx := mul_lt_mul_of_pos_left hyv ht
              have hx1 : (s + t) * f x cx = f x cx := by rw [hst, one_mul]
              have hy1 : (s + t) * f y cx = f y cx := by rw [hst, one_mul]
              have hlt_x : s * f u cx + t * f v cx < f x cx := by linarith
              have hlt_y : s * f u cx + t * f v cx < f y cx := by linarith
              have h5 : s' * (s * f u cx + t * f v cx) < s' * f x cx :=
                mul_lt_mul_of_pos_left hlt_x hs'
              have h6 : t' * (s * f u cx + t * f v cx) < t' * f y cx :=
                mul_lt_mul_of_pos_left hlt_y ht'
              have h7 : (s' + t') * (s * f u cx + t * f v cx) = s * f u cx + t * f v cx := by
                rw [hst', one_mul]
              linarith
            have hcuv : cu ≠ cv := by
              rintro rfl
              have h := hconv_eq s t s' t' u v x y hst hst' heq cu
              have h1 : s' * f x cu < s' * f u cu := mul_lt_mul_of_pos_left hux' hs'
              have h2 : t' * f y cu < t' * f u cu := mul_lt_mul_of_pos_left huy' ht'
              have h3 : s' * f x cu < s' * f v cu := mul_lt_mul_of_pos_left hvx' hs'
              have h4 : t' * f y cu < t' * f v cu := mul_lt_mul_of_pos_left hvy' ht'
              have hu1 : (s' + t') * f u cu = f u cu := by rw [hst', one_mul]
              have hv1 : (s' + t') * f v cu = f v cu := by rw [hst', one_mul]
              have hlt_u : s' * f x cu + t' * f y cu < f u cu := by linarith
              have hlt_v : s' * f x cu + t' * f y cu < f v cu := by linarith
              have h5 : s * (s' * f x cu + t' * f y cu) < s * f u cu :=
                mul_lt_mul_of_pos_left hlt_u hs
              have h6 : t * (s' * f x cu + t' * f y cu) < t * f v cu :=
                mul_lt_mul_of_pos_left hlt_v ht
              have h7 : (s + t) * (s' * f x cu + t' * f y cu) = s' * f x cu + t' * f y cu := by
                rw [hst, one_mul]
              linarith
            have hcxu : cx ≠ cu := by rintro rfl; linarith
            have hcxv : cx ≠ cv := by rintro rfl; linarith
            have hcyu : cy ≠ cu := by rintro rfl; linarith
            have hcyv : cy ≠ cv := by rintro rfl; linarith
            fin_cases cx <;> fin_cases cy <;> fin_cases cu <;> fin_cases cv <;>
              first | exact hcxy rfl | exact hcuv rfl | exact hcxu rfl |
                      exact hcxv rfl | exact hcyu rfl | exact hcyv rfl

end
end StraightLine

end FaryProof

-- ============================================================================
-- Final Theorem: Fáry's Theorem (OMA.R_wp_harborth_s_conjecture_R1.H1)
-- ============================================================================

theorem OMA.solution : OMA.R_wp_harborth_s_conjecture_R1.H1 := by
  classical
  intro V _ G hG
  have : Fintype V := Fintype.ofFinite V
  by_cases hV2 : Fintype.card V ≤ 2
  · exact FaryProof.drawing_of_le_two G hV2
  · have hV3 : 3 ≤ Fintype.card V := by omega
    obtain ⟨r, ⟨MM⟩⟩ := FaryProof.exists_grid_minor hG
    obtain ⟨D₁, _, M₁, hg0₁, e₁, he₁⟩ :=
      FaryProof.Triangulate.exists_genusZero_of_minorModel hV3 MM
    have hM₁V : 3 ≤ M₁.V := by
      rw [FaryProof.DartMap.V, FaryProof.PermCycles.numCycles_eq_card, ← Fintype.card_congr e₁]
      exact hV3
    obtain ⟨D₂, _, M₂, hg0₂, hsimp₂, e₂, he₂⟩ :=
      FaryProof.Triangulate.exists_simple_genusZero M₁ hg0₁ hM₁V
    have hM₂V : 3 ≤ M₂.V := by
      rw [FaryProof.DartMap.V, FaryProof.PermCycles.numCycles_eq_card, ← Fintype.card_congr e₂]
      rw [FaryProof.DartMap.V, FaryProof.PermCycles.numCycles_eq_card] at hM₁V
      exact hM₁V
    obtain ⟨D₃, _, T, hT, ι, hι⟩ :=
      FaryProof.Triangulate.exists_triangulation_containing M₂ hg0₂ hsimp₂ hM₂V
    have hTV : 3 ≤ T.V := by
      rw [FaryProof.DartMap.V, FaryProof.PermCycles.numCycles_eq_card]
      rw [FaryProof.DartMap.V, FaryProof.PermCycles.numCycles_eq_card] at hM₂V
      exact hM₂V.trans (Fintype.card_le_of_injective ι ι.injective)
    obtain ⟨pos, hpos⟩ := FaryProof.StraightLine.triangulation_straight_line_drawing T hT hTV
    let f : V → T.Vert := fun v => ι (e₂ (e₁ v))
    have hf_inj : Function.Injective f := ι.injective.comp (e₂.injective.comp e₁.injective)
    have hf_adj : ∀ u v : V, G.Adj u v → T.graph.Adj (f u) (f v) := fun u v huv =>
      hι _ _ ((he₂ _ _).mp (he₁ u v huv))
    exact ⟨pos ∘ f, FaryProof.drawing_of_hom_inj f hf_inj hf_adj hpos⟩
