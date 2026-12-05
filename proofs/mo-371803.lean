import OMAStatements.S_mo_371803

/-!
# mo-371803: a sagging rubber-band network with a node strictly inside its convex hull

The graph is the triangulation on vertices `0, …, 6` with edges 01, 02, 06, 12, 14, 15, 16, 25, 26,
34, 35, 36, 45, 46, 56, and outer triangle `0, 1, 2`. It is 3-connected: vertex 6 sees everyone,
and without 6 vertex 5 is a hub (`G_threeConnected`). The plane drawing uses integer coordinates
(scaled by 202). Its 210 edge pairs are certified crossing-free by integer orientation signs,
checked with `decide` (`qd_edge_pairs`, `qd_vertex_on_edge`, `qd_injective`). The outer face is the
triangle `(0,0), (202,0), (0,202)`, and the other vertices lie strictly inside (`isOuter_iff`,
`qd_outerFaceConvex`).

With `c = 202` (any `c` works by scaling), each internal node sits `c` below the barycentre of its
neighbours, horizontally at its Tutte position. The equilibrium is
`p3 = (107, 65, −832)`, `p4 = (126, 52, −706)`, `p5 = (105, 77, −622)`, `p6 = (90, 66, −562)`
(`pn_equilibrium`). Then
`p6 = (53/416) p0 + (73/832) p1 + (7/64) p2 + (281/416) p3`, a convex combination with all
weights positive of four affinely independent nodes. So node 6 lies in the interior of the convex
hull of the network, not on its boundary (`pn_six_interior`).
-/

namespace Sol371803

open Set OMA.S_mo_371803

noncomputable section

abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The point `(a, b)` of `ℝ²`. -/
def pt2 (a b : ℝ) : E2 := WithLp.toLp 2 ![a, b]

/-- The point `(a, b, c)` of `ℝ³`. -/
def pt3 (a b c : ℝ) : E3 := WithLp.toLp 2 ![a, b, c]

/-! ### Shared helpers (proved here; use freely) -/

@[simp] lemma pt2_apply_zero (a b : ℝ) : pt2 a b 0 = a := by simp [pt2]
@[simp] lemma pt2_apply_one (a b : ℝ) : pt2 a b 1 = b := by simp [pt2]
@[simp] lemma pt3_apply_zero (a b c : ℝ) : pt3 a b c 0 = a := by simp [pt3]
@[simp] lemma pt3_apply_one (a b c : ℝ) : pt3 a b c 1 = b := by simp [pt3]
@[simp] lemma pt3_apply_two (a b c : ℝ) : pt3 a b c 2 = c := by simp [pt3]

lemma pt2_eta (x : E2) : x = pt2 (x 0) (x 1) := by
  ext i
  fin_cases i <;> simp [pt2]

lemma pt3_eta (x : E3) : x = pt3 (x 0) (x 1) (x 2) := by
  ext i
  fin_cases i <;> simp [pt3]

/-! ### The graph: a triangulation on 7 vertices with outer triangle `0, 1, 2` -/

/-- The 15 edges. -/
def edgeList : List (Fin 7 × Fin 7) :=
  [(0, 1), (0, 2), (0, 6), (1, 2), (1, 4), (1, 5), (1, 6), (2, 5), (2, 6), (3, 4), (3, 5),
    (3, 6), (4, 5), (4, 6), (5, 6)]

/-- The graph. -/
def G : SimpleGraph (Fin 7) where
  Adj a b := (a, b) ∈ edgeList ∨ (b, a) ∈ edgeList
  symm := ⟨fun _ _ h => Or.symm h⟩
  loopless := ⟨fun a h => by fin_cases a <;> simp [edgeList] at h⟩

instance : DecidableRel G.Adj := fun a b =>
  inferInstanceAs (Decidable ((a, b) ∈ edgeList ∨ (b, a) ∈ edgeList))

/-- Integer coordinates of the plane drawing (all coordinates scaled by 202). -/
def qx : Fin 7 → ℤ := ![0, 202, 0, 107, 126, 105, 88]
def qy : Fin 7 → ℤ := ![0, 0, 202, 65, 50, 79, 66]

/-- The plane drawing. -/
def qd (v : Fin 7) : E2 := pt2 (qx v) (qy v)

/-- The equilibrium network for `c = 202` (the Tutte position of each internal node, sagged). -/
def pn : Fin 7 → E3 := ![pt3 0 0 0, pt3 202 0 0, pt3 0 202 0, pt3 107 65 (-832),
  pt3 126 52 (-706), pt3 105 77 (-622), pt3 90 66 (-562)]

/-! ### 3-connectivity (worker A) -/

/-- An induced subgraph is connected if every vertex is within distance two of a hub. -/
lemma induce_connected_of_hub {V : Type*} (H : SimpleGraph V) (s : Set V) (h : V) (hh : h ∈ s)
    (hv : ∀ v ∈ s, v = h ∨ H.Adj v h ∨ ∃ w ∈ s, H.Adj v w ∧ H.Adj w h) :
    (H.induce s).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨⟨h, hh⟩, ?_⟩
  rintro ⟨v, hvs⟩
  symm
  rcases hv v hvs with rfl | hadj | ⟨w, hws, h1, h2⟩
  · rfl
  · exact SimpleGraph.Adj.reachable (G := H.induce s) (u := ⟨v, hvs⟩) (v := ⟨h, hh⟩)
      (by simpa using hadj)
  · exact (SimpleGraph.Adj.reachable (G := H.induce s) (u := ⟨v, hvs⟩) (v := ⟨w, hws⟩)
      (by simpa using h1)).trans
      (SimpleGraph.Adj.reachable (G := H.induce s) (u := ⟨w, hws⟩) (v := ⟨h, hh⟩)
        (by simpa using h2))

/-- Every removal of at most two vertices leaves a hub within distance two of everything. -/
lemma G_hub_exists (S : Finset (Fin 7)) (hS : S.card ≤ 2) :
    ∃ h, h ∉ S ∧ ∀ v, v ∉ S → v = h ∨ G.Adj v h ∨ ∃ w, w ∉ S ∧ G.Adj v w ∧ G.Adj w h := by
  have hc : S.card = 0 ∨ S.card = 1 ∨ S.card = 2 := by omega
  rcases hc with h0 | h1 | h2
  · rw [Finset.card_eq_zero] at h0
    subst h0
    simp only [Finset.notMem_empty, not_false_eq_true, true_and, forall_const]
    decide
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    simp only [Finset.mem_singleton]
    revert a
    decide
  · obtain ⟨a, b, -, rfl⟩ := Finset.card_eq_two.mp h2
    simp only [Finset.mem_insert, Finset.mem_singleton]
    revert a b
    decide

lemma G_threeConnected : IsThreeConnected G := by
  refine ⟨by norm_num, fun S hS => ?_⟩
  obtain ⟨h, hh, hv⟩ := G_hub_exists S hS
  refine induce_connected_of_hub G _ h (by simpa using hh) (fun v hvs => ?_)
  rcases hv v (by simpa using hvs) with h1 | h1 | ⟨w, hw, h2, h3⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr ⟨w, by simpa using hw, h2, h3⟩)

/-! ### Orientation lemmas for segments (worker B1) -/

/-- Twice the signed area of the triangle `x y z`. -/
def orient (x y z : E2) : ℝ := (y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0)

/-- Segments strictly on the same side of the other segment's line are disjoint. -/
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

lemma qd_injective : Function.Injective qd := by
  intro a b h
  have h0 : (qx a : ℝ) = qx b := by simpa [qd] using congrArg (· 0) h
  have h1 : (qy a : ℝ) = qy b := by simpa [qd] using congrArg (· 1) h
  have h0' : qx a = qx b := by exact_mod_cast h0
  have h1' : qy a = qy b := by exact_mod_cast h1
  revert h0' h1'
  clear h h0 h1
  revert a b
  decide

/-- Integer version of `orient` on the drawn points. -/
def zorient (a b w : Fin 7) : ℤ :=
  (qx b - qx a) * (qy w - qy a) - (qy b - qy a) * (qx w - qx a)

lemma orient_qd (a b w : Fin 7) : orient (qd a) (qd b) (qd w) = (zorient a b w : ℝ) := by
  simp [orient, qd, zorient]

lemma zorient_ne : ∀ a b w : Fin 7, G.Adj a b → w ≠ a → w ≠ b → zorient a b w ≠ 0 := by
  decide

lemma qd_vertex_on_edge : ∀ a b w, G.Adj a b → qd w ∈ segment ℝ (qd a) (qd b) → w = a ∨ w = b := by
  intro a b w hab hw
  by_contra hne
  push Not at hne
  refine not_mem_seg_of_orient_ne ?_ hw
  rw [orient_qd]
  exact_mod_cast zorient_ne a b w hab hne.1 hne.2

/-! ### Edges meet only at common endpoints (worker B2) -/

/-- Twice the signed area of three drawn vertices, computed on the integer tables. -/
def oZ (a b c : Fin 7) : ℤ :=
  (qx b - qx a) * (qy c - qy a) - (qy b - qy a) * (qx c - qx a)

lemma orient_qd_B2 (a b c : Fin 7) : orient (qd a) (qd b) (qd c) = (oZ a b c : ℝ) := by
  simp [orient, qd, oZ]

/-- Every pair of distinct edges is separated by a line or shares a vertex with the other
ends not on one line through it (checked on the integer tables). -/
lemma edge_cert : ∀ e ∈ edgeList, ∀ e' ∈ edgeList, e ≠ e' → e ≠ e'.swap →
    (0 < oZ e.1 e.2 e'.1 * oZ e.1 e.2 e'.2 ∨ 0 < oZ e'.1 e'.2 e.1 * oZ e'.1 e'.2 e.2 ∨
      (e.1 = e'.1 ∧ oZ e.1 e.2 e'.2 ≠ 0) ∨ (e.1 = e'.2 ∧ oZ e.1 e.2 e'.1 ≠ 0) ∨
      (e.2 = e'.1 ∧ oZ e.2 e.1 e'.2 ≠ 0) ∨ (e.2 = e'.2 ∧ oZ e.2 e.1 e'.1 ≠ 0)) := by
  decide

lemma pair_of_cert {p q r t : Fin 7}
    (h : 0 < oZ p q r * oZ p q t ∨ 0 < oZ r t p * oZ r t q ∨
      (p = r ∧ oZ p q t ≠ 0) ∨ (p = t ∧ oZ p q r ≠ 0) ∨
      (q = r ∧ oZ q p t ≠ 0) ∨ (q = t ∧ oZ q p r ≠ 0)) :
    ∀ x ∈ segment ℝ (qd p) (qd q), x ∈ segment ℝ (qd r) (qd t) →
      ∃ v, (v = p ∨ v = q) ∧ (v = r ∨ v = t) ∧ x = qd v := by
  intro x h1 h2
  rcases h with h | h | ⟨he, h⟩ | ⟨he, h⟩ | ⟨he, h⟩ | ⟨he, h⟩
  · exact (seg_disjoint_of_orient (by rw [orient_qd_B2, orient_qd_B2]; exact_mod_cast h) h1 h2).elim
  · exact (seg_disjoint_of_orient (by rw [orient_qd_B2, orient_qd_B2]; exact_mod_cast h) h2 h1).elim
  · rw [← he] at h2
    exact ⟨p, Or.inl rfl, Or.inl he,
      seg_meet_of_orient_ne (by rw [orient_qd_B2]; exact_mod_cast h) h1 h2⟩
  · rw [← he, segment_symm] at h2
    exact ⟨p, Or.inl rfl, Or.inr he,
      seg_meet_of_orient_ne (by rw [orient_qd_B2]; exact_mod_cast h) h1 h2⟩
  · rw [← he] at h2
    rw [segment_symm] at h1
    exact ⟨q, Or.inr rfl, Or.inl he,
      seg_meet_of_orient_ne (by rw [orient_qd_B2]; exact_mod_cast h) h1 h2⟩
  · rw [← he, segment_symm] at h2
    rw [segment_symm] at h1
    exact ⟨q, Or.inr rfl, Or.inr he,
      seg_meet_of_orient_ne (by rw [orient_qd_B2]; exact_mod_cast h) h1 h2⟩

lemma pair_ok {p q r t : Fin 7} (h1 : (p, q) ∈ edgeList) (h2 : (r, t) ∈ edgeList)
    (hne : s(p, q) ≠ s(r, t)) :
    ∀ x ∈ segment ℝ (qd p) (qd q), x ∈ segment ℝ (qd r) (qd t) →
      ∃ v, (v = p ∨ v = q) ∧ (v = r ∨ v = t) ∧ x = qd v := by
  apply pair_of_cert
  refine edge_cert (p, q) h1 (r, t) h2 ?_ ?_
  · intro h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact hne rfl
  · intro h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact hne (Sym2.eq_swap)

lemma qd_edge_pairs : ∀ a b c d, G.Adj a b → G.Adj c d → s(a, b) ≠ s(c, d) →
    ∀ x ∈ segment ℝ (qd a) (qd b), x ∈ segment ℝ (qd c) (qd d) →
      ∃ v, (v = a ∨ v = b) ∧ (v = c ∨ v = d) ∧ x = qd v := by
  intro a b c d hab hcd hne x hx1 hx2
  have hdc : s(a, b) ≠ s(d, c) := by rwa [Sym2.eq_swap (a := d)]
  have hba : s(b, a) ≠ s(c, d) := by rwa [Sym2.eq_swap (a := b)]
  have hbadc : s(b, a) ≠ s(d, c) := by rwa [Sym2.eq_swap (a := b), Sym2.eq_swap (a := d)]
  have hx1' : x ∈ segment ℝ (qd b) (qd a) := by rwa [segment_symm]
  have hx2' : x ∈ segment ℝ (qd d) (qd c) := by rwa [segment_symm]
  rcases hab with hab | hab <;> rcases hcd with hcd | hcd
  · exact pair_ok hab hcd hne x hx1 hx2
  · obtain ⟨v, h1, h2, h3⟩ := pair_ok hab hcd hdc x hx1 hx2'
    exact ⟨v, h1, h2.symm, h3⟩
  · obtain ⟨v, h1, h2, h3⟩ := pair_ok hab hcd hba x hx1' hx2
    exact ⟨v, h1.symm, h2, h3⟩
  · obtain ⟨v, h1, h2, h3⟩ := pair_ok hab hcd hbadc x hx1' hx2'
    exact ⟨v, h1.symm, h2.symm, h3⟩

lemma qd_plane : IsPlaneDrawing G qd := ⟨qd_injective, qd_vertex_on_edge, qd_edge_pairs⟩

/-! ### The outer face (worker C) -/

/-- The closed triangle with corners `qd 0`, `qd 1`, `qd 2`. -/
def triT : Set E2 := {p | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ 202}

/-- The open triangle with corners `qd 0`, `qd 1`, `qd 2`. -/
def triU : Set E2 := {p | 0 < p 0 ∧ 0 < p 1 ∧ p 0 + p 1 < 202}

lemma triT_convex : Convex ℝ triT := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx0, hx1, hx2⟩ := hx
  obtain ⟨hy0, hy1, hy2⟩ := hy
  refine ⟨?_, ?_, ?_⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  · exact add_nonneg (mul_nonneg ha hx0) (mul_nonneg hb hy0)
  · exact add_nonneg (mul_nonneg ha hx1) (mul_nonneg hb hy1)
  · nlinarith [mul_le_mul_of_nonneg_left hx2 ha, mul_le_mul_of_nonneg_left hy2 hb]

lemma hull_qd_eq : convexHull ℝ (range qd) = triT := by
  apply Subset.antisymm
  · refine convexHull_min ?_ triT_convex
    rintro _ ⟨v, rfl⟩
    fin_cases v <;> norm_num [triT, qd, qx, qy]
  · intro p hp
    obtain ⟨h0, h1, h2⟩ := hp
    have hmem : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
        (![qd 0, qd 1, qd 2] : Fin 3 → E2) i ∈ convexHull ℝ (range qd) := by
      intro i _
      fin_cases i <;> exact subset_convexHull ℝ _ (mem_range_self _)
    have hw : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
        0 ≤ (![1 - p 0 / 202 - p 1 / 202, p 0 / 202, p 1 / 202] : Fin 3 → ℝ) i := by
      intro i _
      fin_cases i <;> simp <;> linarith
    have hs : ∑ i ∈ (Finset.univ : Finset (Fin 3)),
        (![1 - p 0 / 202 - p 1 / 202, p 0 / 202, p 1 / 202] : Fin 3 → ℝ) i = 1 := by
      simp [Fin.sum_univ_three]
      ring
    have key := (convex_convexHull ℝ (range qd)).sum_mem hw hs hmem
    convert key using 1
    ext i
    fin_cases i <;> simp [Fin.sum_univ_three, qd, qx, qy]

lemma triT_closed : IsClosed triT := by
  have c0 : Continuous (fun p : E2 => p 0) := PiLp.continuous_apply 2 _ 0
  have c1 : Continuous (fun p : E2 => p 1) := PiLp.continuous_apply 2 _ 1
  exact (isClosed_le continuous_const c0).inter
    ((isClosed_le continuous_const c1).inter (isClosed_le (c0.add c1) continuous_const))

lemma triU_open : IsOpen triU := by
  have c0 : Continuous (fun p : E2 => p 0) := PiLp.continuous_apply 2 _ 0
  have c1 : Continuous (fun p : E2 => p 1) := PiLp.continuous_apply 2 _ 1
  exact (isOpen_lt continuous_const c0).inter
    ((isOpen_lt continuous_const c1).inter (isOpen_lt (c0.add c1) continuous_const))

lemma triU_sub : triU ⊆ triT := fun _ ⟨h0, h1, h2⟩ => ⟨h0.le, h1.le, h2.le⟩

/-- From an interior point one can move a little in any direction and stay in the triangle. -/
lemma triT_step (p d : E2) (hp : p ∈ interior triT) : ∃ t : ℝ, 0 < t ∧ p + t • d ∈ triT := by
  have hc : Continuous (fun t : ℝ => p + t • d) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have ht : Filter.Tendsto (fun t : ℝ => p + t • d) (nhdsWithin 0 (Ioi 0)) (nhds p) := by
    have h := hc.tendsto 0
    simp only [zero_smul, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hT : triT ∈ nhds p := mem_interior_iff_mem_nhds.mp hp
  obtain ⟨t, ht1, ht2⟩ := ((ht.eventually_mem hT).and self_mem_nhdsWithin).exists
  exact ⟨t, ht2, ht1⟩

lemma interior_triT : interior triT = triU := by
  apply Subset.antisymm
  · intro p hp
    obtain ⟨t0, ht0, h0, -, -⟩ := triT_step p (pt2 (-1) 0) hp
    obtain ⟨t1, ht1, -, h1, -⟩ := triT_step p (pt2 0 (-1)) hp
    obtain ⟨t2, ht2, -, -, h2⟩ := triT_step p (pt2 1 1) hp
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pt2_apply_zero,
      pt2_apply_one] at h0 h1 h2
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · exact interior_maximal triU_sub triU_open

lemma frontier_hull_qd : frontier (convexHull ℝ (range qd)) = triT \ triU := by
  rw [hull_qd_eq, triT_closed.frontier_eq, interior_triT]

lemma isOuter_iff (v : Fin 7) : IsOuter qd v ↔ v = 0 ∨ v = 1 ∨ v = 2 := by
  unfold IsOuter
  rw [frontier_hull_qd]
  fin_cases v <;> norm_num [triT, triU, qd, qx, qy] <;> decide

lemma qd_outerFaceConvex : OuterFaceConvex G qd := by
  intro x hx
  rw [frontier_hull_qd] at hx
  obtain ⟨⟨h0, h1, h2⟩, hU⟩ := hx
  have hcase : x 1 = 0 ∨ x 0 = 0 ∨ x 0 + x 1 = 202 := by
    by_contra hne
    push Not at hne
    exact hU ⟨lt_of_le_of_ne h0 (Ne.symm hne.2.1), lt_of_le_of_ne h1 (Ne.symm hne.1),
      lt_of_le_of_ne h2 hne.2.2⟩
  rcases hcase with hc | hc | hc
  · refine mem_iUnion.2 ⟨0, mem_iUnion.2 ⟨1, mem_iUnion.2 ⟨by simp [G, edgeList], ?_⟩⟩⟩
    refine ⟨1 - x 0 / 202, x 0 / 202, by linarith, by positivity, by ring, ?_⟩
    ext i
    fin_cases i <;> simp [qd, qx, qy, hc]
  · refine mem_iUnion.2 ⟨0, mem_iUnion.2 ⟨2, mem_iUnion.2 ⟨by simp [G, edgeList], ?_⟩⟩⟩
    refine ⟨1 - x 1 / 202, x 1 / 202, by linarith, by positivity, by ring, ?_⟩
    ext i
    fin_cases i <;> simp [qd, qx, qy, hc]
  · refine mem_iUnion.2 ⟨1, mem_iUnion.2 ⟨2, mem_iUnion.2 ⟨by simp [G, edgeList], ?_⟩⟩⟩
    refine ⟨x 0 / 202, x 1 / 202, by positivity, by positivity, by linarith, ?_⟩
    ext i
    fin_cases i <;> simp [qd, qx, qy]

/-! ### The equilibrium (worker D) -/

lemma pn_pinned (v : Fin 7) (hv : IsOuter qd v) : pn v = lift (qd v) := by
  rcases (isOuter_iff v).1 hv with rfl | rfl | rfl <;>
  · ext i; fin_cases i <;> simp [pn, lift, qd, qx, qy, pt3, pt2]

lemma G_nbr3 : G.neighborFinset 3 = {4, 5, 6} := by decide
lemma G_nbr4 : G.neighborFinset 4 = {1, 3, 5, 6} := by decide
lemma G_nbr5 : G.neighborFinset 5 = {1, 2, 3, 4, 6} := by decide
lemma G_nbr6 : G.neighborFinset 6 = {0, 1, 2, 3, 4, 5} := by decide

lemma pn_equilibrium (v : Fin 7) (hv : ¬ IsOuter qd v) :
    ∑ w ∈ G.neighborFinset v, (pn w - pn v) = ((202 : ℝ) * G.degree v) • up := by
  rw [isOuter_iff] at hv
  have hv' : v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 := by
    fin_cases v <;> simp_all
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  rcases hv' with rfl | rfl | rfl | rfl
  · rw [G_nbr3]
    ext i
    fin_cases i <;> simp [Finset.sum_insert, pn, pt3, up] <;> norm_num
  · rw [G_nbr4]
    ext i
    fin_cases i <;> simp [Finset.sum_insert, pn, pt3, up] <;> norm_num
  · rw [G_nbr5]
    ext i
    fin_cases i <;> simp [Finset.sum_insert, pn, pt3, up] <;> norm_num
  · rw [G_nbr6]
    ext i
    fin_cases i <;> simp [Finset.sum_insert, pn, pt3, up] <;> norm_num

/-! ### Node 6 is inside the hull (worker E) -/

lemma pn_simplex_affInd : AffineIndependent ℝ ![pn 0, pn 1, pn 2, pn 3] := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw h
  rw [Finset.weightedVSub_eq_linear_combination _ hw, Fin.sum_univ_four] at h
  rw [Fin.sum_univ_four] at hw
  have h0 := congrArg (fun v : E3 => v 0) h
  have h1 := congrArg (fun v : E3 => v 1) h
  have h2 := congrArg (fun v : E3 => v 2) h
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul] at h0 h1 h2
  simp [pn] at h0 h1 h2
  intro i
  fin_cases i <;> simp <;> linarith

lemma pn_simplex_span : affineSpan ℝ (range ![pn 0, pn 1, pn 2, pn 3]) = ⊤ := by
  rw [pn_simplex_affInd.affineSpan_eq_top_iff_card_eq_finrank_add_one]
  simp

lemma pn_six_interior : pn 6 ∈ interior (convexHull ℝ (range pn)) := by
  let b : AffineBasis (Fin 4) ℝ E3 := ⟨![pn 0, pn 1, pn 2, pn 3], pn_simplex_affInd,
    pn_simplex_span⟩
  have hb : ⇑b = ![pn 0, pn 1, pn 2, pn 3] := rfl
  have hsub : range b ⊆ range pn := by
    rintro _ ⟨i, rfl⟩
    rw [hb]
    fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  refine interior_mono (convexHull_mono hsub) ?_
  rw [b.interior_convexHull]
  let w : Fin 4 → ℝ := ![53/416, 73/832, 7/64, 281/416]
  have hw : ∑ i, w i = 1 := by
    rw [Fin.sum_univ_four]
    show (53/416 : ℝ) + 73/832 + 7/64 + 281/416 = 1
    norm_num
  have hcomb : pn 6 = Finset.univ.affineCombination ℝ b w := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw, Fin.sum_univ_four, hb]
    ext i
    fin_cases i <;> simp [w, pn] <;> norm_num
  rw [Set.mem_ofPred_eq]
  intro i
  rw [hcomb, b.coord_apply_combination_of_mem (Finset.mem_univ i) hw]
  fin_cases i <;> simp [w]

end

end Sol371803

open Sol371803 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_371803.main) := by
  intro h
  have h6 := h 7 G qd 202 pn G_threeConnected qd_plane qd_outerFaceConvex (by norm_num)
    pn_pinned pn_equilibrium 6
  exact h6.2 pn_six_interior
