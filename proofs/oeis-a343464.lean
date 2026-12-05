import OMAStatements.S_oeis_a343464
import Mathlib

/-!
# A343464: a nonplanar minimal non-Hamming-embeddable graph

Disproof of Knuth's planarity conjecture. The graph `G` on `Fin 10` with edges
0-1 0-2 0-3 1-4 2-5 2-7 2-9 3-7 4-6 4-8 5-7 5-8 5-9 6-8 6-9 7-9
(a `K4` on `{2,5,7,9}`, a triangle `{4,6,8}`, induced 4-cycles 5-8-6-9 and 2-0-3-7, and the
path 0-1-4) has no induced embedding in any Hamming graph. Every vertex-deleted subgraph
embeds in `K5 × K5 × K5`, but `G` has no straight-line plane drawing: contracting the
connected set `{0,1,3,4,6,8}` gives `K5`. It was found by an exhaustive search that reproduces
the OEIS terms of A343463 and A343464 for n ≤ 9 and finds exactly one nonplanar minimal
obstruction on 10 vertices.

* `not_emb`: the coordinates where adjacent images differ are forced (triangles, induced
  4-cycles, induced 2-paths) until the images of 4 and 2 differ in exactly one coordinate.
* `minus_emb`: explicit embeddings, checked by `decide`.
* `not_planar`: in a straight-line drawing the `K4` has one vertex inside the triangle of the
  other three; the drawing of the connected set lies in one of the four faces, and the
  face misses one `K4` vertex, which the set still reaches by a segment.
-/


namespace OMA.A343464Geom

/-! ## Orientation calculus in the plane -/

abbrev P := ℝ × ℝ

/-- Twice the signed area of the triangle `a b c`. -/
def orient (a b c : P) : ℝ := (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- `z` lies in the open triangle `u v w` (meant for `0 < orient u v w`). -/
def InTri (u v w z : P) : Prop := 0 < orient u v z ∧ 0 < orient v w z ∧ 0 < orient w u z

theorem orient_cyc (a b c : P) : orient b c a = orient a b c := by unfold orient; ring

theorem continuous_orient (a b : P) : Continuous (fun z : P => orient a b z) := by
  unfold orient; fun_prop

theorem isOpen_inTri (u v w : P) : IsOpen {z : P | InTri u v w z} :=
  (isOpen_lt continuous_const (continuous_orient u v)).inter
    ((isOpen_lt continuous_const (continuous_orient v w)).inter
      (isOpen_lt continuous_const (continuous_orient w u)))

theorem orient_of_mem_segment {u v z : P} (hz : z ∈ segment ℝ u v) :
    ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ s + t = 1 ∧
      ∀ p q : P, orient p q z = s * orient p q u + t * orient p q v := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hz
  refine ⟨s, t, hs, ht, hst, fun p q => ?_⟩
  simp only [orient, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination ((q.1 - p.1) * p.2 - (q.2 - p.2) * p.1) * hst

theorem orient_seg_zero {u v z : P} (hz : z ∈ segment ℝ u v) : orient u v z = 0 := by
  obtain ⟨s, t, hs, ht, hst, h⟩ := orient_of_mem_segment hz
  rw [h u v]
  have h1 : orient u v u = 0 := by unfold orient; ring
  have h2 : orient u v v = 0 := by unfold orient; ring
  rw [h1, h2]
  ring

theorem seg_nonneg {u v w z : P} (h : 0 < orient u v w) (hz : z ∈ segment ℝ u v) :
    0 ≤ orient v w z ∧ 0 ≤ orient w u z := by
  obtain ⟨s, t, hs, ht, hst, hz'⟩ := orient_of_mem_segment hz
  have e2 := hz' v w
  have e3 := hz' w u
  have z1 : orient v w v = 0 := by unfold orient; ring
  have z2 : orient w u u = 0 := by unfold orient; ring
  have c1 : orient v w u = orient u v w := by unfold orient; ring
  have c2 : orient w u v = orient u v w := by unfold orient; ring
  rw [z1, c1] at e2
  rw [z2, c2] at e3
  constructor <;> nlinarith [mul_nonneg hs h.le, mul_nonneg ht h.le]

/-- A point on the line `u v` that is on the inner side of the other two edges lies on `[u, v]`. -/
theorem on_edge (u v w z : P) (h : 0 < orient u v w) (h1 : orient u v z = 0)
    (h2 : 0 ≤ orient v w z) (h3 : 0 ≤ orient w u z) : z ∈ segment ℝ u v := by
  have hsum : orient u v w = orient v w z + orient w u z + orient u v z := by unfold orient; ring
  have hx : orient u v w * z.1 = orient v w z * u.1 + orient w u z * v.1 + orient u v z * w.1 := by
    unfold orient; ring
  have hy : orient u v w * z.2 = orient v w z * u.2 + orient w u z * v.2 + orient u v z * w.2 := by
    unfold orient; ring
  rw [h1] at hsum hx hy
  rw [hsum] at hx hy
  have hpos : 0 < orient v w z + orient w u z := by linarith
  refine ⟨orient v w z / (orient v w z + orient w u z), orient w u z / (orient v w z + orient w u z),
    div_nonneg h2 hpos.le, div_nonneg h3 hpos.le, by field_simp, ?_⟩
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    field_simp
    linarith
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    field_simp
    linarith

/-- Leaving an open triangle along a segment meets its boundary. -/
theorem exit_tri (u v w : P) (h : 0 < orient u v w) {x y : P} (hx : InTri u v w x)
    (hy : ¬ InTri u v w y) :
    ∃ z ∈ segment ℝ x y, z ∈ segment ℝ u v ∨ z ∈ segment ℝ v w ∨ z ∈ segment ℝ w u := by
  by_contra hne
  have hne' : ∀ z ∈ segment ℝ x y,
      z ∉ segment ℝ u v ∧ z ∉ segment ℝ v w ∧ z ∉ segment ℝ w u := fun z hz =>
    ⟨fun h1 => hne ⟨z, hz, Or.inl h1⟩, fun h2 => hne ⟨z, hz, Or.inr (Or.inl h2)⟩,
      fun h3 => hne ⟨z, hz, Or.inr (Or.inr h3)⟩⟩
  let T : Set P := {z | InTri u v w z}
  let U : Set P := {z | orient u v z < 0 ∨ orient v w z < 0 ∨ orient w u z < 0}
  have hT : IsOpen T := isOpen_inTri u v w
  have hU : IsOpen U := (isOpen_lt (continuous_orient u v) continuous_const).union
    ((isOpen_lt (continuous_orient v w) continuous_const).union
      (isOpen_lt (continuous_orient w u) continuous_const))
  have hTU : Disjoint T U := by
    rw [Set.disjoint_left]
    rintro z ⟨h1, h2, h3⟩ (h4 | h4 | h4) <;> linarith
  have c1 : orient v w u = orient u v w := by unfold orient; ring
  have c2 : orient w u v = orient u v w := by unfold orient; ring
  have hsub : segment ℝ x y ⊆ T ∪ U := by
    intro z hz
    obtain ⟨n1, n2, n3⟩ := hne' z hz
    by_contra hzz
    have g1 : 0 ≤ orient u v z := le_of_not_gt fun e => hzz (Or.inr (Or.inl e))
    have g2 : 0 ≤ orient v w z := le_of_not_gt fun e => hzz (Or.inr (Or.inr (Or.inl e)))
    have g3 : 0 ≤ orient w u z := le_of_not_gt fun e => hzz (Or.inr (Or.inr (Or.inr e)))
    rcases g1.lt_or_eq with g1' | g1'
    · rcases g2.lt_or_eq with g2' | g2'
      · rcases g3.lt_or_eq with g3' | g3'
        · exact hzz (Or.inl ⟨g1', g2', g3'⟩)
        · exact n3 (on_edge w u v z (by linarith) g3'.symm g1 g2)
      · exact n2 (on_edge v w u z (by linarith) g2'.symm g3 g1)
    · exact n1 (on_edge u v w z h g1'.symm g2 g3)
  have hconn : IsPreconnected (segment ℝ x y) := (convex_segment x y).isPreconnected
  rcases hconn.subset_or_subset hT hU hTU hsub with hs | hs
  · exact hy (hs (right_mem_segment ℝ x y))
  · exact Set.disjoint_left.mp hTU hx (hs (left_mem_segment ℝ x y))

/-- A sub-triangle `a b d` of `a b c` (with `d` inside) lies inside `a b c`. -/
theorem sub_tri (a b c d : P) (h : 0 < orient a b c) (hd : InTri a b c d) {z : P}
    (hz : InTri a b d z) : InTri a b c z := by
  obtain ⟨d1, d2, d3⟩ := hd
  obtain ⟨z1, z2, z3⟩ := hz
  have i1 : orient a b d * orient b c z =
      orient b d z * orient a b c + orient a b z * orient b c d := by unfold orient; ring
  have i2 : orient a b d * orient c a z =
      orient d a z * orient a b c + orient a b z * orient c a d := by unfold orient; ring
  refine ⟨z1, ?_, ?_⟩
  · have hp : 0 < orient a b d * orient b c z := by
      rw [i1]; exact add_pos (mul_pos z2 h) (mul_pos z1 d2)
    by_contra hn
    rw [not_lt] at hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos d1.le hn]
  · have hp : 0 < orient a b d * orient c a z := by
      rw [i2]; exact add_pos (mul_pos z3 h) (mul_pos z1 d3)
    by_contra hn
    rw [not_lt] at hn
    nlinarith [mul_nonpos_of_nonneg_of_nonpos d1.le hn]

/-- The complement of the drawing of `K4` (with `d` inside `a b c`) is covered by four faces. -/
theorem partition (a b c d : P) (h : 0 < orient a b c) (hd : InTri a b c d) (z : P)
    (n1 : z ∉ segment ℝ a b) (n2 : z ∉ segment ℝ b c) (n3 : z ∉ segment ℝ c a)
    (n4 : z ∉ segment ℝ d a) (n5 : z ∉ segment ℝ d b) (n6 : z ∉ segment ℝ d c) :
    (orient a b z < 0 ∨ orient b c z < 0 ∨ orient c a z < 0) ∨ InTri a b d z ∨ InTri b c d z ∨
      InTri c a d z := by
  obtain ⟨hd1, hd2, hd3⟩ := hd
  by_cases hout : orient a b z < 0 ∨ orient b c z < 0 ∨ orient c a z < 0
  · exact Or.inl hout
  right
  have g1 : 0 ≤ orient a b z := le_of_not_gt fun e => hout (Or.inl e)
  have g2 : 0 ≤ orient b c z := le_of_not_gt fun e => hout (Or.inr (Or.inl e))
  have g3 : 0 ≤ orient c a z := le_of_not_gt fun e => hout (Or.inr (Or.inr e))
  have hbca : 0 < orient b c a := by rw [orient_cyc]; exact h
  have hcab : 0 < orient c a b := by
    have : orient c a b = orient a b c := by unfold orient; ring
    rw [this]; exact h
  have p1 : 0 < orient a b z := by
    rcases g1.lt_or_eq with g | g
    · exact g
    · exact absurd (on_edge a b c z h g.symm g2 g3) n1
  have p2 : 0 < orient b c z := by
    rcases g2.lt_or_eq with g | g
    · exact g
    · exact absurd (on_edge b c a z hbca g.symm g3 g1) n2
  have p3 : 0 < orient c a z := by
    rcases g3.lt_or_eq with g | g
    · exact g
    · exact absurd (on_edge c a b z hcab g.symm g1 g2) n3
  have key : orient b c d * orient d a z + orient c a d * orient d b z +
      orient a b d * orient d c z = 0 := by unfold orient; ring
  have e1 : orient b d z = -orient d b z := by unfold orient; ring
  have e2 : orient c d z = -orient d c z := by unfold orient; ring
  have e3 : orient a d z = -orient d a z := by unfold orient; ring
  have hdab : 0 < orient d a b := by
    have : orient d a b = orient a b d := by unfold orient; ring
    rw [this]; exact hd1
  have hdbc : 0 < orient d b c := by
    have : orient d b c = orient b c d := by unfold orient; ring
    rw [this]; exact hd2
  have hdca : 0 < orient d c a := by
    have : orient d c a = orient c a d := by unfold orient; ring
    rw [this]; exact hd3
  by_cases hA : 0 < orient d a z ∧ orient d b z < 0
  · exact Or.inl ⟨p1, by linarith [hA.2], hA.1⟩
  by_cases hB : 0 < orient d b z ∧ orient d c z < 0
  · exact Or.inr (Or.inl ⟨p2, by linarith [hB.2], hB.1⟩)
  by_cases hC : 0 < orient d c z ∧ orient d a z < 0
  · exact Or.inr (Or.inr ⟨p3, by linarith [hC.2], hC.1⟩)
  exfalso
  rcases lt_trichotomy (orient d a z) 0 with ha' | ha' | ha'
  · have hγ : orient d c z ≤ 0 := by
      by_contra hh
      exact hC ⟨lt_of_not_ge hh, ha'⟩
    rcases hγ.lt_or_eq with hγ' | hγ'
    · have hβ : 0 < orient d b z := by
        by_contra hh
        rw [not_lt] at hh
        linarith [mul_neg_of_pos_of_neg hd2 ha', mul_neg_of_pos_of_neg hd1 hγ',
          mul_nonpos_of_nonneg_of_nonpos hd3.le hh]
      exact hB ⟨hβ, hγ'⟩
    · exact n6 (on_edge d c a z hdca hγ' p3.le (by linarith))
  · rcases le_or_gt (orient d b z) 0 with hb' | hb'
    · exact n4 (on_edge d a b z hdab ha' p1.le (by linarith))
    · have hγ : 0 ≤ orient d c z := by
        by_contra hh
        exact hB ⟨hb', lt_of_not_ge hh⟩
      rw [ha', mul_zero, zero_add] at key
      linarith [mul_pos hd3 hb', mul_nonneg hd1.le hγ]
  · have hβ : 0 ≤ orient d b z := by
      by_contra hh
      exact hA ⟨ha', lt_of_not_ge hh⟩
    rcases hβ.lt_or_eq with hβ' | hβ'
    · have hγ : 0 ≤ orient d c z := by
        by_contra hh
        exact hB ⟨hβ', lt_of_not_ge hh⟩
      linarith [mul_pos hd2 ha', mul_pos hd3 hβ', mul_nonneg hd1.le hγ]
    · have hγ : orient d c z < 0 := by
        by_contra hh
        rw [not_lt] at hh
        rw [← hβ', mul_zero, add_zero] at key
        linarith [mul_pos hd2 ha', mul_nonneg hd1.le hh]
      exact n5 (on_edge d b c z hdbc hβ'.symm p2.le (by linarith))

/-- The face argument: a preconnected set avoiding a straight-line `K4` (with `d` inside
`a b c`) cannot be joined, by segments avoiding the `K4`, to all four of its vertices. -/
theorem face_contra (a b c d : P) (h : 0 < orient a b c) (hd : InTri a b c d)
    (K : Set P) (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) (hdK : d ∈ K)
    (B : Set P) (hB : IsPreconnected B)
    (hBS : ∀ z ∈ B, ∀ u ∈ K, ∀ v ∈ K, z ∉ segment ℝ u v)
    (hatt : ∀ m ∈ K, ∃ x ∈ B, ∀ z ∈ openSegment ℝ x m, ∀ u ∈ K, ∀ v ∈ K, z ∉ segment ℝ u v) :
    False := by
  obtain ⟨hd1, hd2, hd3⟩ := hd
  have hbca : 0 < orient b c a := by rw [orient_cyc]; exact h
  have hcab : 0 < orient c a b := by
    have : orient c a b = orient a b c := by unfold orient; ring
    rw [this]; exact h
  let F0 : Set P := {z | orient a b z < 0 ∨ orient b c z < 0 ∨ orient c a z < 0}
  let F1 : Set P := {z | InTri a b d z}
  let F2 : Set P := {z | InTri b c d z}
  let F3 : Set P := {z | InTri c a d z}
  have o0 : IsOpen F0 := (isOpen_lt (continuous_orient a b) continuous_const).union
    ((isOpen_lt (continuous_orient b c) continuous_const).union
      (isOpen_lt (continuous_orient c a) continuous_const))
  have o1 : IsOpen F1 := isOpen_inTri a b d
  have o2 : IsOpen F2 := isOpen_inTri b c d
  have o3 : IsOpen F3 := isOpen_inTri c a d
  have t1 : ∀ z, InTri a b d z → InTri a b c z := fun z hz => sub_tri a b c d h ⟨hd1, hd2, hd3⟩ hz
  have t2 : ∀ z, InTri b c d z → InTri a b c z := fun z hz => by
    have := sub_tri b c a d hbca ⟨hd2, hd3, hd1⟩ hz
    exact ⟨this.2.2, this.1, this.2.1⟩
  have t3 : ∀ z, InTri c a d z → InTri a b c z := fun z hz => by
    have := sub_tri c a b d hcab ⟨hd3, hd1, hd2⟩ hz
    exact ⟨this.2.1, this.2.2, this.1⟩
  have d0 : Disjoint F0 (F1 ∪ (F2 ∪ F3)) := by
    rw [Set.disjoint_left]
    intro z hz0 hz
    have hT : InTri a b c z := by
      rcases hz with hz | hz | hz
      · exact t1 z hz
      · exact t2 z hz
      · exact t3 z hz
    rcases hz0 with e | e | e <;> linarith [hT.1, hT.2.1, hT.2.2]
  have d1 : Disjoint F1 (F2 ∪ F3) := by
    rw [Set.disjoint_left]
    intro z hz1 hz
    have e1 : orient b d z = -orient d b z := by unfold orient; ring
    have e3 : orient a d z = -orient d a z := by unfold orient; ring
    rcases hz with hz | hz
    · linarith [hz1.2.1, hz.2.2]
    · linarith [hz1.2.2, hz.2.1]
  have d2 : Disjoint F2 F3 := by
    rw [Set.disjoint_left]
    intro z hz2 hz3
    have e2 : orient c d z = -orient d c z := by unfold orient; ring
    linarith [hz2.2.1, hz3.2.2]
  have hcov : B ⊆ F0 ∪ (F1 ∪ (F2 ∪ F3)) := by
    intro z hz
    have nS := fun u hu v hv => hBS z hz u hu v hv
    rcases partition a b c d h ⟨hd1, hd2, hd3⟩ z (nS a ha b hb) (nS b hb c hc) (nS c hc a ha)
      (nS d hdK a ha) (nS d hdK b hb) (nS d hdK c hc) with H | H | H | H
    · exact Or.inl H
    · exact Or.inr (Or.inl H)
    · exact Or.inr (Or.inr (Or.inl H))
    · exact Or.inr (Or.inr (Or.inr H))
  -- an inner face u v w and the vertex m it misses
  have inner : ∀ u v w m : P, u ∈ K → v ∈ K → w ∈ K → m ∈ K → 0 < orient u v w →
      ¬ InTri u v w m → m ∉ segment ℝ u v → m ∉ segment ℝ v w → m ∉ segment ℝ w u →
      (∀ x ∈ B, InTri u v w x) → False := by
    intro u v w m hu hv hw hm huvw hmT m1 m2 m3 hBT
    obtain ⟨x, hx, hxs⟩ := hatt m hm
    have hxT := hBT x hx
    obtain ⟨z, hz, hzb⟩ := exit_tri u v w huvw hxT hmT
    have hzx : z ≠ x := by
      rintro rfl
      rcases hzb with e | e | e
      · have := orient_seg_zero e; linarith [hxT.1]
      · have := orient_seg_zero e; linarith [hxT.2.1]
      · have := orient_seg_zero e; linarith [hxT.2.2]
    have hzm : z ≠ m := by
      rintro rfl
      rcases hzb with e | e | e
      · exact m1 e
      · exact m2 e
      · exact m3 e
    have hzo : z ∈ openSegment ℝ x m := mem_openSegment_of_ne_left_right hzx.symm hzm.symm hz
    rcases hzb with e | e | e
    · exact hxs z hzo u hu v hv e
    · exact hxs z hzo v hv w hw e
    · exact hxs z hzo w hw u hu e
  -- the outer face misses `d`
  have outer : (∀ x ∈ B, x ∈ F0) → False := by
    intro hBF
    obtain ⟨x, hx, hxs⟩ := hatt d hdK
    have hxF := hBF x hx
    have hxT : ¬ InTri a b c x := by
      rintro ⟨e1, e2, e3⟩
      rcases hxF with f | f | f <;> linarith
    obtain ⟨z, hz, hzb⟩ := exit_tri a b c h ⟨hd1, hd2, hd3⟩ hxT
    have hzd : z ≠ d := by
      rintro rfl
      rcases hzb with e | e | e
      · have := orient_seg_zero e; linarith
      · have := orient_seg_zero e; linarith
      · have := orient_seg_zero e; linarith
    have hzx : z ≠ x := by
      rintro rfl
      rcases hzb with e | e | e
      · have e0 := orient_seg_zero e
        have := seg_nonneg h e
        rcases hxF with f | f | f <;> linarith [this.1, this.2]
      · have e0 := orient_seg_zero e
        have := seg_nonneg hbca e
        rcases hxF with f | f | f <;> linarith [this.1, this.2]
      · have e0 := orient_seg_zero e
        have := seg_nonneg hcab e
        rcases hxF with f | f | f <;> linarith [this.1, this.2]
    have hzo : z ∈ openSegment ℝ x d := by
      rw [openSegment_symm]
      exact mem_openSegment_of_ne_left_right hzd.symm hzx.symm hz
    rcases hzb with e | e | e
    · exact hxs z hzo a ha b hb e
    · exact hxs z hzo b hb c hc e
    · exact hxs z hzo c hc a ha e
  have r1 : orient b d c = -orient b c d := by unfold orient; ring
  have r2 : orient d a c = -orient c a d := by unfold orient; ring
  have r3 : orient c d a = -orient c a d := by unfold orient; ring
  have r4 : orient d b a = -orient a b d := by unfold orient; ring
  have r5 : orient a d b = -orient a b d := by unfold orient; ring
  have r6 : orient d c b = -orient b c d := by unfold orient; ring
  have r7 : orient b c a = orient a b c := orient_cyc a b c
  rcases hB.subset_or_subset o0 (o1.union (o2.union o3)) d0 hcov with hF | hF
  · exact outer fun x hx => hF hx
  · rcases hB.subset_or_subset o1 (o2.union o3) d1 hF with hF1 | hF'
    · refine inner a b d c ha hb hdK hc hd1 ?_ ?_ ?_ ?_ fun x hx => hF1 hx
      · rintro ⟨-, e, -⟩; linarith
      · intro e; have := orient_seg_zero e; linarith
      · intro e; have := orient_seg_zero e; linarith
      · intro e; have := orient_seg_zero e; linarith
    · rcases hB.subset_or_subset o2 o3 d2 hF' with hF2 | hF3
      · refine inner b c d a hb hc hdK ha hd2 ?_ ?_ ?_ ?_ fun x hx => hF2 hx
        · rintro ⟨-, e, -⟩; linarith
        · intro e; have := orient_seg_zero e; linarith
        · intro e; have := orient_seg_zero e; linarith
        · intro e; have := orient_seg_zero e; linarith
      · refine inner c a d b hc ha hdK hb hd3 ?_ ?_ ?_ ?_ fun x hx => hF3 hx
        · rintro ⟨-, e, -⟩; linarith
        · intro e; have := orient_seg_zero e; linarith
        · intro e; have := orient_seg_zero e; linarith
        · intro e; have := orient_seg_zero e; linarith


/-- Three distinct collinear points: one lies strictly between the other two. -/
theorem between_of_collinear {a b c : P} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : orient a b c = 0) :
    a ∈ openSegment ℝ b c ∨ b ∈ openSegment ℝ a c ∨ c ∈ openSegment ℝ a b := by
  have hN : 0 < (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 := by
    by_contra hn
    rw [not_lt] at hn
    have h1 : b.1 - a.1 = 0 := by nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]
    have h2 : b.2 - a.2 = 0 := by nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]
    exact hab (Prod.ext (by linarith) (by linarith))
  unfold orient at h
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ((c.1 - a.1) * (b.1 - a.1) + (c.2 - a.2) * (b.2 - a.2)) /
      ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) := ⟨_, rfl⟩
  have k1 : (c.1 - a.1) * ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) =
      ((c.1 - a.1) * (b.1 - a.1) + (c.2 - a.2) * (b.2 - a.2)) * (b.1 - a.1) := by
    linear_combination (-(b.2 - a.2)) * h
  have k2 : (c.2 - a.2) * ((b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2) =
      ((c.1 - a.1) * (b.1 - a.1) + (c.2 - a.2) * (b.2 - a.2)) * (b.2 - a.2) := by
    linear_combination (b.1 - a.1) * h
  have hc1 : c.1 = a.1 + t * (b.1 - a.1) := by
    rw [ht]; field_simp; linarith
  have hc2 : c.2 = a.2 + t * (b.2 - a.2) := by
    rw [ht]; field_simp; linarith
  rcases lt_trichotomy t 0 with t0 | t0 | t0
  · left
    have h1t : (1 - t) ≠ 0 := by linarith
    refine ⟨-t / (1 - t), 1 / (1 - t), div_pos (by linarith) (by linarith),
      div_pos one_pos (by linarith), by field_simp; ring, ?_⟩
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      rw [hc1]; field_simp; ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      rw [hc2]; field_simp; ring
  · exfalso
    apply hac
    rw [t0] at hc1 hc2
    exact Prod.ext (by linarith) (by linarith)
  · rcases lt_trichotomy t 1 with t1 | t1 | t1
    · right; right
      refine ⟨1 - t, t, by linarith, t0, by ring, ?_⟩
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        rw [hc1]; ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        rw [hc2]; ring
    · exfalso
      apply hbc
      rw [t1] at hc1 hc2
      exact Prod.ext (by linarith) (by linarith)
    · right; left
      have ht0 : t ≠ 0 := ne_of_gt t0
      refine ⟨(t - 1) / t, 1 / t, div_pos (by linarith) t0, div_pos one_pos t0,
        by field_simp; ring, ?_⟩
      ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        rw [hc1]; field_simp; ring
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        rw [hc2]; field_simp; ring

/-- Opposite orientation signs on both sides give crossing open segments. -/
theorem cross_of_signs {a b c d : P} (h1 : orient a b c * orient a b d < 0)
    (h2 : orient c d a * orient c d b < 0) :
    ∃ z, z ∈ openSegment ℝ a b ∧ z ∈ openSegment ℝ c d := by
  have hD : orient c d a - orient c d b = orient a b d - orient a b c := by unfold orient; ring
  have hx : -orient c d b * a.1 + orient c d a * b.1 = orient a b d * c.1 - orient a b c * d.1 := by
    unfold orient; ring
  have hy : -orient c d b * a.2 + orient c d a * b.2 = orient a b d * c.2 - orient a b c * d.2 := by
    unfold orient; ring
  have hD0 : orient c d a - orient c d b ≠ 0 := by
    intro e
    have : orient c d a = orient c d b := by linarith
    rw [this] at h2
    nlinarith [sq_nonneg (orient c d b)]
  have hq1 : 0 < -orient c d b / (orient c d a - orient c d b) ∧
      0 < orient c d a / (orient c d a - orient c d b) := by
    rcases mul_neg_iff.mp h2 with ⟨p, q⟩ | ⟨p, q⟩
    · exact ⟨div_pos (by linarith) (by linarith), div_pos p (by linarith)⟩
    · exact ⟨div_pos_of_neg_of_neg (by linarith) (by linarith),
        div_pos_of_neg_of_neg p (by linarith)⟩
  have hq2 : 0 < orient a b d / (orient c d a - orient c d b) ∧
      0 < -orient a b c / (orient c d a - orient c d b) := by
    rw [hD]
    rcases mul_neg_iff.mp h1 with ⟨p, q⟩ | ⟨p, q⟩
    · exact ⟨div_pos_of_neg_of_neg q (by linarith), div_pos_of_neg_of_neg (by linarith) (by linarith)⟩
    · exact ⟨div_pos q (by linarith), div_pos (by linarith) (by linarith)⟩
  refine ⟨(-orient c d b / (orient c d a - orient c d b)) • a +
      (orient c d a / (orient c d a - orient c d b)) • b,
    ⟨_, _, hq1.1, hq1.2, by field_simp; ring, rfl⟩,
    ⟨_, _, hq2.1, hq2.2, by field_simp; linarith, ?_⟩⟩
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    field_simp
    linarith
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    field_simp
    linarith

/-- Four points in general position without crossing: one is inside the triangle of the others. -/
theorem config (w x y z : P) (o1 : orient w x y ≠ 0) (o2 : orient w x z ≠ 0)
    (o3 : orient w y z ≠ 0) (o4 : orient x y z ≠ 0)
    (n1 : ¬ (orient w x y * orient w x z < 0 ∧ orient y z w * orient y z x < 0))
    (n2 : ¬ (orient w y x * orient w y z < 0 ∧ orient x z w * orient x z y < 0))
    (n3 : ¬ (orient w z x * orient w z y < 0 ∧ orient x y w * orient x y z < 0)) :
    (0 < orient w x y ∧ InTri w x y z) ∨ (0 < orient w y x ∧ InTri w y x z) ∨
    (0 < orient w x z ∧ InTri w x z y) ∨ (0 < orient w z x ∧ InTri w z x y) ∨
    (0 < orient w y z ∧ InTri w y z x) ∨ (0 < orient w z y ∧ InTri w z y x) ∨
    (0 < orient x y z ∧ InTri x y z w) ∨ (0 < orient x z y ∧ InTri x z y w) := by
  have r1 : orient y w z = -orient w y z := by unfold orient; ring
  have r2 : orient y x z = -orient x y z := by unfold orient; ring
  have r3 : orient x w z = -orient w x z := by unfold orient; ring
  have r4 : orient x z y = -orient x y z := by unfold orient; ring
  have r5 : orient z w y = orient w y z := by unfold orient; ring
  have r6 : orient w z y = -orient w y z := by unfold orient; ring
  have r7 : orient z x y = orient x y z := by unfold orient; ring
  have r8 : orient x w y = -orient w x y := by unfold orient; ring
  have r9 : orient w y x = -orient w x y := by unfold orient; ring
  have r10 : orient y z x = orient x y z := by unfold orient; ring
  have r11 : orient z w x = orient w x z := by unfold orient; ring
  have r12 : orient w z x = -orient w x z := by unfold orient; ring
  have r13 : orient z y x = -orient x y z := by unfold orient; ring
  have r14 : orient y w x = orient w x y := by unfold orient; ring
  have r15 : orient x y w = orient w x y := by unfold orient; ring
  have r16 : orient y z w = orient w y z := by unfold orient; ring
  have r17 : orient z x w = -orient w x z := by unfold orient; ring
  have r18 : orient x z w = orient w x z := by unfold orient; ring
  have r19 : orient z y w = -orient w y z := by unfold orient; ring
  have r20 : orient y x w = -orient w x y := by unfold orient; ring
  have h4 : orient w x y - orient w x z + orient w y z - orient x y z = 0 := by
    unfold orient; ring
  rw [r16, r10] at n1
  rw [r9, r18, r4] at n2
  rw [r12, r6, r15] at n3
  rcases lt_or_gt_of_ne o1 with a1 | a1 <;> rcases lt_or_gt_of_ne o2 with a2 | a2 <;>
    rcases lt_or_gt_of_ne o3 with a3 | a3 <;> rcases lt_or_gt_of_ne o4 with a4 | a4
  · -- (-,-,-,-)
    exact absurd ⟨mul_neg_of_pos_of_neg (neg_pos.mpr a1) a3,
      mul_neg_of_neg_of_pos a2 (neg_pos.mpr a4)⟩ n2
  · -- (-,-,-,+): y inside w z x
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩)))
  · -- (-,-,+,-): z inside w y x
    exact Or.inr (Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩)
  · -- (-,-,+,+)
    exact absurd ⟨mul_neg_of_pos_of_neg (neg_pos.mpr a2) (neg_lt_zero.mpr a3),
      mul_neg_of_neg_of_pos a1 a4⟩ n3
  · -- (-,+,-,-): w inside x z y
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨by linarith, by linarith, by linarith, by linarith⟩))))))
  · -- (-,+,-,+)
    exfalso; linarith
  · -- (-,+,+,-)
    exact absurd ⟨mul_neg_of_neg_of_pos a1 a2, mul_neg_of_pos_of_neg a3 a4⟩ n1
  · -- (-,+,+,+): x inside w y z
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨by linarith, by linarith, by linarith, by linarith⟩))))
  · -- (+,-,-,-): x inside w z y
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨by linarith, by linarith, by linarith, by linarith⟩)))))
  · -- (+,-,-,+)
    exact absurd ⟨mul_neg_of_pos_of_neg a1 a2, mul_neg_of_neg_of_pos a3 a4⟩ n1
  · -- (+,-,+,-)
    exfalso; linarith
  · -- (+,-,+,+): w inside x y z
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨by linarith, by linarith, by linarith, by linarith⟩))))))
  · -- (+,+,-,-)
    exact absurd ⟨mul_neg_of_neg_of_pos (neg_lt_zero.mpr a2) (neg_pos.mpr a3),
      mul_neg_of_pos_of_neg a1 a4⟩ n3
  · -- (+,+,-,+): z inside w x y
    exact Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩
  · -- (+,+,+,-): y inside w x z
    exact Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith, by linarith, by linarith⟩))
  · -- (+,+,+,+)
    exact absurd ⟨mul_neg_of_neg_of_pos (neg_lt_zero.mpr a1) a3,
      mul_neg_of_pos_of_neg a2 (neg_lt_zero.mpr a4)⟩ n2

end OMA.A343464Geom


namespace OMA.A343464Disproof

open OMA.S_oeis_a343464

/-! ## The counterexample graph on 10 vertices -/

def edgeList : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 3), (1, 4), (2, 5), (2, 7), (2, 9), (3, 7), (4, 6), (4, 8), (5, 7),
    (5, 8), (5, 9), (6, 8), (6, 9), (7, 9)]

def adjB (i j : Fin 10) : Bool :=
  edgeList.contains (i.val, j.val) || edgeList.contains (j.val, i.val)

def G : SimpleGraph (Fin 10) where
  Adj i j := adjB i j = true
  symm := ⟨fun i j h => by
    simp only [adjB, Bool.or_eq_true] at h ⊢
    exact h.symm⟩
  loopless := ⟨by decide⟩

instance : DecidableRel G.Adj := fun i j => inferInstanceAs (Decidable (adjB i j = true))

/-! ## Every vertex-deleted subgraph is Hamming-embeddable -/

/-- Row `v`, entry `w`: the coordinates of `w` in an embedding of `G - v` (entry `v` unused). -/
def tbl : List (List (List ℕ)) :=
  [ [[0,0,0],[0,0,0],[4,4,0],[3,3,0],[2,0,0],[4,2,0],[2,1,0],[4,3,0],[2,2,0],[4,1,0]],
    [[0,0,0],[0,0,0],[4,0,0],[0,4,0],[3,3,0],[4,2,0],[3,1,0],[4,4,0],[3,2,0],[4,1,0]],
    [[0,0,0],[0,0,1],[0,0,0],[0,2,0],[3,0,1],[3,1,0],[3,3,1],[3,2,0],[3,1,1],[3,3,0]],
    [[0,0,0],[0,1,0],[1,0,0],[0,0,0],[2,1,0],[1,2,0],[2,3,0],[1,4,0],[2,2,0],[1,3,0]],
    [[0,0,0],[1,0,0],[0,0,3],[0,2,0],[0,0,0],[0,1,3],[0,3,1],[0,2,3],[0,1,1],[0,3,3]],
    [[0,0,0],[0,1,0],[0,0,2],[2,0,0],[1,1,0],[0,0,0],[1,1,2],[2,0,2],[1,1,1],[1,0,2]],
    [[0,0,0],[0,1,0],[3,0,0],[0,0,2],[0,1,3],[3,0,3],[0,0,0],[3,0,2],[3,1,3],[3,0,1]],
    [[0,0,0],[0,3,0],[0,0,1],[1,0,0],[0,3,3],[0,2,1],[0,1,3],[0,0,0],[0,2,3],[0,1,1]],
    [[0,0,0],[0,1,0],[0,0,3],[3,0,0],[1,1,0],[2,0,3],[1,1,3],[3,0,3],[0,0,0],[1,0,3]],
    [[0,0,0],[0,1,0],[2,0,0],[0,0,1],[0,1,2],[2,0,2],[1,1,2],[2,0,1],[2,1,2],[0,0,0]] ]

def emb (v w : Fin 10) : Fin 3 → Fin 5 := fun i =>
  ⟨((tbl.getD v.val []).getD w.val []).getD i.val 0 % 5, Nat.mod_lt _ (by norm_num)⟩

theorem emb_adj : ∀ v u w : Fin 10, u ≠ v → w ≠ v →
    (G.Adj u w ↔ hammingDist (emb v u) (emb v w) = 1) := by
  decide

theorem emb_inj : ∀ v u w : Fin 10, u ≠ v → w ≠ v → emb v u = emb v w → u = w := by
  decide

theorem minus_emb (v : Fin 10) : HammingEmbeddable (G.induce {w | w ≠ v}) := by
  refine ⟨3, fun _ => 5, ⟨fun w => emb v w.1, ?_⟩, ?_⟩
  · intro a b h
    exact Subtype.ext (emb_inj v a.1 b.1 a.2 b.2 h)
  · intro a b
    exact emb_adj v a.1 b.1 a.2 b.2

/-! ## The graph itself is not Hamming-embeddable -/

section Hamming


variable {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*} [∀ i, DecidableEq (β i)]

/-- `x` and `y` differ exactly at coordinate `k`. -/
def DiffAt (x y : ∀ i, β i) (k : ι) : Prop :=
  x k ≠ y k ∧ ∀ j, j ≠ k → x j = y j

omit [DecidableEq ι] in
theorem diffAt_of_dist {x y : ∀ i, β i} (h : hammingDist x y = 1) : ∃ k, DiffAt x y k := by
  unfold hammingDist at h
  obtain ⟨k, hk⟩ := Finset.card_eq_one.mp h
  refine ⟨k, ?_, ?_⟩
  · have hm : k ∈ Finset.univ.filter (fun i => x i ≠ y i) := by
      rw [hk]
      exact Finset.mem_singleton_self k
    simpa using hm
  · intro j hj
    by_contra hne
    have hm : j ∈ Finset.univ.filter (fun i => x i ≠ y i) := by simp [hne]
    rw [hk] at hm
    exact hj (Finset.mem_singleton.mp hm)

theorem dist_of_diffAt {x y : ∀ i, β i} {k : ι} (h : DiffAt x y k) : hammingDist x y = 1 := by
  unfold hammingDist
  rw [Finset.card_eq_one]
  refine ⟨k, ?_⟩
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hj
    by_contra hne
    exact hj (h.2 j hne)
  · rintro rfl
    exact h.1

omit [Fintype ι] [DecidableEq ι] [∀ i, DecidableEq (β i)] in
theorem DiffAt.symm {x y : ∀ i, β i} {k : ι} (h : DiffAt x y k) : DiffAt y x k :=
  ⟨fun e => h.1 e.symm, fun j hj => (h.2 j hj).symm⟩

omit [Fintype ι] [∀ i, DecidableEq (β i)] in
theorem diffAt_tri {x y z : ∀ i, β i} {k1 k2 k3 : ι} (h1 : DiffAt x y k1) (h2 : DiffAt y z k2)
    (h3 : DiffAt x z k3) : k1 = k2 := by
  by_contra hne
  have e1 : x k1 ≠ z k1 := by
    rw [← h2.2 k1 hne]
    exact h1.1
  have e2 : x k2 ≠ z k2 := by
    rw [h1.2 k2 (Ne.symm hne)]
    exact h2.1
  have a1 : k1 = k3 := by
    by_contra h
    exact e1 (h3.2 k1 h)
  have a2 : k2 = k3 := by
    by_contra h
    exact e2 (h3.2 k2 h)
  exact hne (a1.trans a2.symm)

theorem diffAt_p3 {x y z : ∀ i, β i} {k1 k2 : ι} (h1 : DiffAt x y k1) (h2 : DiffAt y z k2)
    (hxz : x ≠ z) (hd : hammingDist x z ≠ 1) : k1 ≠ k2 := by
  rintro rfl
  apply hd
  apply dist_of_diffAt (k := k1)
  refine ⟨?_, ?_⟩
  · intro e
    apply hxz
    funext j
    by_cases hj : j = k1
    · subst hj
      exact e
    · rw [h1.2 j hj, h2.2 j hj]
  · intro j hj
    rw [h1.2 j hj, h2.2 j hj]

theorem diffAt_c4 {a b c d : ∀ i, β i} {k1 k2 k3 k4 : ι} (h1 : DiffAt a b k1)
    (h2 : DiffAt b c k2) (h3 : DiffAt c d k3) (h4 : DiffAt d a k4) (hac : a ≠ c)
    (hac' : hammingDist a c ≠ 1) (hbd : b ≠ d) (hbd' : hammingDist b d ≠ 1) :
    k1 = k3 ∧ k2 = k4 := by
  have n12 := diffAt_p3 h1 h2 hac hac'
  have n23 := diffAt_p3 h2 h3 hbd hbd'
  have n41 := diffAt_p3 h4 h1 (Ne.symm hbd) (by rwa [hammingDist_comm])
  have ac1 : a k1 ≠ c k1 := by
    rw [← h2.2 k1 n12]
    exact h1.1
  have ac2 : a k2 ≠ c k2 := by
    rw [h1.2 k2 (Ne.symm n12)]
    exact h2.1
  have via : ∀ j, j ≠ k3 → j ≠ k4 → a j = c j := fun j h3' h4' => by
    rw [← h4.2 j h4', h3.2 j h3']
  constructor
  · by_contra h
    exact ac1 (via k1 h (Ne.symm n41))
  · by_contra h
    exact ac2 (via k2 n23 h)

end Hamming

theorem not_emb : ¬ HammingEmbeddable G := by
  rintro ⟨d, size, f, hf⟩
  have A : ∀ u v, G.Adj u v → ∃ k, DiffAt (f u) (f v) k := fun u v h =>
    diffAt_of_dist ((hf u v).mp h)
  have N : ∀ u v, ¬ G.Adj u v → hammingDist (f u) (f v) ≠ 1 := fun u v h e =>
    h ((hf u v).mpr e)
  have I : ∀ u v, u ≠ v → f u ≠ f v := fun u v h e => h (f.injective e)
  obtain ⟨k01, h01⟩ := A 0 1 (by decide)
  obtain ⟨k14, h14⟩ := A 1 4 (by decide)
  obtain ⟨k48, h48⟩ := A 4 8 (by decide)
  obtain ⟨k85, h85⟩ := A 8 5 (by decide)
  obtain ⟨k52, h52⟩ := A 5 2 (by decide)
  obtain ⟨k20, h20⟩ := A 2 0 (by decide)
  obtain ⟨k03, h03⟩ := A 0 3 (by decide)
  obtain ⟨k37, h37⟩ := A 3 7 (by decide)
  obtain ⟨k72, h72⟩ := A 7 2 (by decide)
  obtain ⟨k86, h86⟩ := A 8 6 (by decide)
  obtain ⟨k69, h69⟩ := A 6 9 (by decide)
  obtain ⟨k95, h95⟩ := A 9 5 (by decide)
  obtain ⟨k46, h46⟩ := A 4 6 (by decide)
  obtain ⟨k92, h92⟩ := A 9 2 (by decide)
  obtain ⟨k75, h75⟩ := A 7 5 (by decide)
  -- the K4 coordinate propagates to the triangle {4,6,8} and to the edge 0-3
  have e1 : k48 = k86 := diffAt_tri h48 h86 h46
  have e2 : k86 = k95 := (diffAt_c4 h85.symm h86 h69 h95 (I 5 6 (by decide)) (N 5 6 (by decide))
    (I 8 9 (by decide)) (N 8 9 (by decide))).2
  have e3 : k95 = k52 := diffAt_tri h95 h52 h92
  have e4 : k72 = k52 := diffAt_tri h72 h52.symm h75
  have e5 : k03 = k72 := (diffAt_c4 h20 h03 h37 h72 (I 2 3 (by decide)) (N 2 3 (by decide))
    (I 0 7 (by decide)) (N 0 7 (by decide))).2
  have ea : k48 = k03 := by rw [e1, e2, e3, e5, e4]
  have eb : k52 = k03 := by rw [e5, e4]
  -- induced paths of length two
  have q1 : k01 ≠ k14 := diffAt_p3 h01 h14 (I 0 4 (by decide)) (N 0 4 (by decide))
  have q2 : k20 ≠ k01 := diffAt_p3 h20 h01 (I 2 1 (by decide)) (N 2 1 (by decide))
  have q3 : k01 ≠ k03 := diffAt_p3 h01.symm h03 (I 1 3 (by decide)) (N 1 3 (by decide))
  have q4 : k14 ≠ k48 := diffAt_p3 h14 h48 (I 1 8 (by decide)) (N 1 8 (by decide))
  have q5 : k52 ≠ k20 := diffAt_p3 h52 h20 (I 5 0 (by decide)) (N 5 0 (by decide))
  have q6 : k20 ≠ k03 := diffAt_p3 h20 h03 (I 2 3 (by decide)) (N 2 3 (by decide))
  -- the 6-cycle 0-1-4-8-5-2-0: no coordinate changes exactly once
  have c1 : k01 = k85 := by
    by_contra hne
    apply h01.1
    have s1 : f 1 k01 = f 4 k01 := h14.2 k01 q1
    have s2 : f 4 k01 = f 8 k01 := h48.2 k01 (by rw [ea]; exact q3)
    have s3 : f 8 k01 = f 5 k01 := h85.2 k01 hne
    have s4 : f 5 k01 = f 2 k01 := h52.2 k01 (by rw [eb]; exact q3)
    have s5 : f 2 k01 = f 0 k01 := h20.2 k01 (Ne.symm q2)
    rw [s1, s2, s3, s4, s5]
  have c2 : k14 = k20 := by
    by_contra hne
    apply h14.1
    have s1 : f 4 k14 = f 8 k14 := h48.2 k14 q4
    have s2 : f 8 k14 = f 5 k14 := h85.2 k14 (by rw [← c1]; exact Ne.symm q1)
    have s3 : f 5 k14 = f 2 k14 := h52.2 k14 (by rw [eb, ← ea]; exact q4)
    have s4 : f 2 k14 = f 0 k14 := h20.2 k14 hne
    have s5 : f 0 k14 = f 1 k14 := h01.2 k14 (Ne.symm q1)
    rw [s1, s2, s3, s4, s5]
  -- hence f 4 and f 2 differ exactly at k01, so 4 ~ 2
  have key : DiffAt (f 4) (f 2) k01 := by
    refine ⟨?_, ?_⟩
    · intro e
      apply h01.1
      have s1 : f 0 k01 = f 2 k01 := (h20.2 k01 (Ne.symm q2)).symm
      have s2 : f 1 k01 = f 4 k01 := h14.2 k01 q1
      rw [s1, s2, e]
    · intro j hj
      by_cases hje : j = k20
      · rw [hje]
        have s1 : f 4 k20 = f 8 k20 := h48.2 k20 (by rw [ea]; exact q6)
        have s2 : f 8 k20 = f 5 k20 := h85.2 k20 (by rw [← c1]; exact q2)
        have s3 : f 5 k20 = f 2 k20 := h52.2 k20 (Ne.symm q5)
        rw [s1, s2, s3]
      · have s1 : f 1 j = f 4 j := h14.2 j (by rw [c2]; exact hje)
        have s2 : f 0 j = f 1 j := h01.2 j hj
        have s3 : f 2 j = f 0 j := h20.2 j hje
        rw [← s1, ← s2, ← s3]
  exact absurd ((hf 4 2).mpr (dist_of_diffAt key)) (by decide)


open OMA.A343464Geom in
/-- The counterexample has no straight-line plane drawing: the blob `{0,1,3,4,6,8}` is joined
to all four vertices of the `K4` on `{2,5,7,9}`. -/
theorem not_planar : ¬ HasPlaneDrawing G := by
  rintro ⟨p, hV, hE⟩
  have hne : ∀ i j : Fin 10, i ≠ j → p i ≠ p j := fun i j h e => h (p.injective e)
  have segK : ∀ x y u v : Fin 10, G.Adj x y → (u = v ∨ G.Adj u v) → x ≠ u → x ≠ v → y ≠ u →
      y ≠ v → ∀ z ∈ segment ℝ (p x) (p y), z ∉ segment ℝ (p u) (p v) := by
    intro x y u v hxy huv hxu hxv hyu hyv z hz hz'
    rw [← insert_endpoints_openSegment] at hz hz'
    rcases hz with rfl | rfl | hz
    · rcases hz' with e | e | hz'
      · exact hne x u hxu e
      · exact hne x v hxv e
      · rcases huv with rfl | huv
        · rw [openSegment_same] at hz'
          exact hne x _ hxu hz'
        · exact hV u v x huv hz'
    · rcases hz' with e | e | hz'
      · exact hne y u hyu e
      · exact hne y v hyv e
      · rcases huv with rfl | huv
        · rw [openSegment_same] at hz'
          exact hne y _ hyu hz'
        · exact hV u v y huv hz'
    · rcases hz' with e | e | hz'
      · rw [e] at hz
        exact hV x y u hxy hz
      · rw [e] at hz
        exact hV x y v hxy hz
      · rcases huv with rfl | huv
        · rw [openSegment_same] at hz'
          rw [Set.mem_singleton_iff.mp hz'] at hz
          exact hV x y _ hxy hz
        · exact Set.disjoint_left.mp
            (hE x y u v hxy huv fun h => h.elim (fun h => hxu h.1) fun h => hxv h.1) hz hz'
  have attK : ∀ x m u v : Fin 10, G.Adj x m → (u = v ∨ G.Adj u v) → x ≠ u → x ≠ v →
      ∀ z ∈ openSegment ℝ (p x) (p m), z ∉ segment ℝ (p u) (p v) := by
    intro x m u v hxm huv hxu hxv z hz hz'
    rw [← insert_endpoints_openSegment] at hz'
    rcases hz' with e | e | hz'
    · rw [e] at hz
      exact hV x m u hxm hz
    · rw [e] at hz
      exact hV x m v hxm hz
    · rcases huv with rfl | huv
      · rw [openSegment_same] at hz'
        rw [Set.mem_singleton_iff.mp hz'] at hz
        exact hV x m _ hxm hz
      · exact Set.disjoint_left.mp
          (hE x m u v hxm huv fun h => h.elim (fun h => hxu h.1) fun h => hxv h.1) hz hz'
  let K : Set P := {p 2, p 5, p 7, p 9}
  have k2 : p 2 ∈ K := Set.mem_insert _ _
  have k5 : p 5 ∈ K := Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have k7 : p 7 ∈ K := Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have k9 : p 9 ∈ K :=
    Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  have hK : ∀ u ∈ K, ∃ i : Fin 10, (i = 2 ∨ i = 5 ∨ i = 7 ∨ i = 9) ∧ u = p i := by
    intro u hu
    have hu' : u = p 2 ∨ u = p 5 ∨ u = p 7 ∨ u = p 9 := hu
    rcases hu' with rfl | rfl | rfl | rfl
    · exact ⟨2, by decide, rfl⟩
    · exact ⟨5, by decide, rfl⟩
    · exact ⟨7, by decide, rfl⟩
    · exact ⟨9, by decide, rfl⟩
  have hKadj : ∀ i j : Fin 10, (i = 2 ∨ i = 5 ∨ i = 7 ∨ i = 9) →
      (j = 2 ∨ j = 5 ∨ j = 7 ∨ j = 9) → (i = j ∨ G.Adj i j) := by decide
  have nK : ∀ i : Fin 10, (i = 2 ∨ i = 5 ∨ i = 7 ∨ i = 9) → ∀ x : Fin 10,
      (x = 0 ∨ x = 1 ∨ x = 3 ∨ x = 4 ∨ x = 6 ∨ x = 8) → x ≠ i := by decide
  let B : Set P := segment ℝ (p 0) (p 1) ∪ segment ℝ (p 0) (p 3) ∪ segment ℝ (p 1) (p 4) ∪
    segment ℝ (p 4) (p 6) ∪ segment ℝ (p 4) (p 8)
  have hB : IsPreconnected B := by
    have s := fun i j : Fin 10 => (convex_segment (p i) (p j)).isPreconnected
    have c1 := IsPreconnected.union (p 0) (left_mem_segment ℝ (p 0) (p 1))
      (left_mem_segment ℝ (p 0) (p 3)) (s 0 1) (s 0 3)
    have c2 := IsPreconnected.union (p 1) (Set.mem_union_left _ (right_mem_segment ℝ (p 0) (p 1)))
      (left_mem_segment ℝ (p 1) (p 4)) c1 (s 1 4)
    have c3 := IsPreconnected.union (p 4) (Set.mem_union_right _ (right_mem_segment ℝ (p 1) (p 4)))
      (left_mem_segment ℝ (p 4) (p 6)) c2 (s 4 6)
    exact IsPreconnected.union (p 4)
      (Set.mem_union_left _ (Set.mem_union_right _ (right_mem_segment ℝ (p 1) (p 4))))
      (left_mem_segment ℝ (p 4) (p 8)) c3 (s 4 8)
  have hBS : ∀ z ∈ B, ∀ u ∈ K, ∀ v ∈ K, z ∉ segment ℝ u v := by
    intro z hz u hu v hv
    obtain ⟨i, hi, rfl⟩ := hK u hu
    obtain ⟨j, hj, rfl⟩ := hK v hv
    have hij := hKadj i j hi hj
    have go : ∀ x y : Fin 10, G.Adj x y → (x = 0 ∨ x = 1 ∨ x = 3 ∨ x = 4 ∨ x = 6 ∨ x = 8) →
        (y = 0 ∨ y = 1 ∨ y = 3 ∨ y = 4 ∨ y = 6 ∨ y = 8) → z ∈ segment ℝ (p x) (p y) →
        z ∉ segment ℝ (p i) (p j) := fun x y hxy hx hy hzs =>
      segK x y i j hxy hij (nK i hi x hx) (nK j hj x hx) (nK i hi y hy) (nK j hj y hy) z hzs
    rcases hz with (((hz | hz) | hz) | hz) | hz
    · exact go 0 1 (by decide) (by decide) (by decide) hz
    · exact go 0 3 (by decide) (by decide) (by decide) hz
    · exact go 1 4 (by decide) (by decide) (by decide) hz
    · exact go 4 6 (by decide) (by decide) (by decide) hz
    · exact go 4 8 (by decide) (by decide) (by decide) hz
  have gen : ∀ x mm : Fin 10, G.Adj x mm → (x = 0 ∨ x = 1 ∨ x = 3 ∨ x = 4 ∨ x = 6 ∨ x = 8) →
      ∀ z ∈ openSegment ℝ (p x) (p mm), ∀ u ∈ K, ∀ v ∈ K, z ∉ segment ℝ u v := by
    intro x mm hxm hx z hz u hu v hv
    obtain ⟨i, hi, rfl⟩ := hK u hu
    obtain ⟨j, hj, rfl⟩ := hK v hv
    exact attK x mm i j hxm (hKadj i j hi hj) (nK i hi x hx) (nK j hj x hx) z hz
  have hatt : ∀ m ∈ K, ∃ x ∈ B, ∀ z ∈ openSegment ℝ x m, ∀ u ∈ K, ∀ v ∈ K,
      z ∉ segment ℝ u v := by
    intro m hm
    have hm' : m = p 2 ∨ m = p 5 ∨ m = p 7 ∨ m = p 9 := hm
    rcases hm' with rfl | rfl | rfl | rfl
    · exact ⟨p 0, Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _
        (Set.mem_union_left _ (left_mem_segment ℝ _ _)))), gen 0 2 (by decide) (by decide)⟩
    · exact ⟨p 8, Set.mem_union_right _ (right_mem_segment ℝ _ _), gen 8 5 (by decide) (by decide)⟩
    · exact ⟨p 3, Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _
        (Set.mem_union_right _ (right_mem_segment ℝ _ _)))), gen 3 7 (by decide) (by decide)⟩
    · exact ⟨p 6, Set.mem_union_left _ (Set.mem_union_right _ (right_mem_segment ℝ _ _)),
        gen 6 9 (by decide) (by decide)⟩
  have noncol : ∀ i j k : Fin 10, G.Adj i j → G.Adj i k → G.Adj j k →
      orient (p i) (p j) (p k) ≠ 0 := by
    intro i j k hij hik hjk h0
    rcases between_of_collinear (hne i j (G.ne_of_adj hij)) (hne i k (G.ne_of_adj hik))
      (hne j k (G.ne_of_adj hjk)) h0 with h | h | h
    · exact hV j k i hjk h
    · exact hV i k j hik h
    · exact hV i j k hij h
  have nocross : ∀ i j k l : Fin 10, G.Adj i j → G.Adj k l → i ≠ k → i ≠ l →
      ¬ (orient (p i) (p j) (p k) * orient (p i) (p j) (p l) < 0 ∧
        orient (p k) (p l) (p i) * orient (p k) (p l) (p j) < 0) := by
    intro i j k l hij hkl hik hil hh
    obtain ⟨z, hz1, hz2⟩ := cross_of_signs hh.1 hh.2
    exact Set.disjoint_left.mp
      (hE i j k l hij hkl fun h => h.elim (fun h => hik h.1) fun h => hil h.1) hz1 hz2
  rcases config (p 2) (p 5) (p 7) (p 9) (noncol 2 5 7 (by decide) (by decide) (by decide))
    (noncol 2 5 9 (by decide) (by decide) (by decide))
    (noncol 2 7 9 (by decide) (by decide) (by decide))
    (noncol 5 7 9 (by decide) (by decide) (by decide))
    (nocross 2 5 7 9 (by decide) (by decide) (by decide) (by decide))
    (nocross 2 7 5 9 (by decide) (by decide) (by decide) (by decide))
    (nocross 2 9 5 7 (by decide) (by decide) (by decide) (by decide)) with
    h | h | h | h | h | h | h | h
  · exact face_contra _ _ _ _ h.1 h.2 K k2 k5 k7 k9 B hB hBS hatt
  · exact face_contra _ _ _ _ h.1 h.2 K k2 k7 k5 k9 B hB hBS hatt
  · exact face_contra _ _ _ _ h.1 h.2 K k2 k5 k9 k7 B hB hBS hatt
  · exact face_contra _ _ _ _ h.1 h.2 K k2 k9 k5 k7 B hB hBS hatt
  · exact face_contra _ _ _ _ h.1 h.2 K k2 k7 k9 k5 B hB hBS hatt
  · exact face_contra _ _ _ _ h.1 h.2 K k2 k9 k7 k5 B hB hBS hatt
  · exact face_contra _ _ _ _ h.1 h.2 K k5 k7 k9 k2 B hB hBS hatt
  · exact face_contra _ _ _ _ h.1 h.2 K k5 k9 k7 k2 B hB hBS hatt

end OMA.A343464Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a343464.main) := by
  intro h
  exact OMA.A343464Disproof.not_planar
    (h 10 OMA.A343464Disproof.G OMA.A343464Disproof.not_emb OMA.A343464Disproof.minus_emb)
