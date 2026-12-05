import OMAStatements.S_mo_500316

/-!
Proof. Let `S` be a point set with no four points on a circle, and let `t`, `s` be Delaunay
triangles of `S` with circles `(c₁, r₁)` and `(c₂, r₂)`. The function
`L y = (‖y - c₁‖² - r₁²) - (‖y - c₂‖² - r₂²)` is affine; it is `≤ 0` at the vertices of `t` and
`≥ 0` at the vertices of `s`. If a strictly positive convex combination of the vertices of `t`
lies in the hull of `s`, then `L` vanishes at every vertex of `t`, so all six vertices lie on the
second circle and `t = s`.

Part 1: a triangle of `DT(P)` avoiding `p` is Delaunay for `P \ {p}`; its centroid lies in some
triangle of `DT(P \ {p})`, which must be the same triangle. So triangles of `DT(P)` that disappear
have `p` as a vertex and lie in the star of `p`.

Part 2: for a new triangle `t` of `DT(P \ {p})`, every strictly interior point lies in a triangle
`s` of `DT(P)`; if `p ∉ s` then `s` is Delaunay for `P \ {p}` and the lemma gives `t = s ∈ DT(P)`.
Hence interior points of `t` lie in the closed star, and by closedness all of `t` does.
-/

namespace OMA.MO500316Proof

open OMA.S_mo_500316

theorem key (S t s : Finset Pt) (hgen : NoFourConcyclic S) (ht : t ⊆ S) (htc : t.card = 3)
    (hs : s ⊆ S) (hsc : s.card = 3) (c1 : Pt) (r1 : ℝ) (h1 : ∀ v ∈ t, dist v c1 = r1)
    (e1 : ∀ q ∈ S, r1 ≤ dist q c1) (c2 : Pt) (r2 : ℝ) (h2 : ∀ v ∈ s, dist v c2 = r2)
    (e2 : ∀ q ∈ S, r2 ≤ dist q c2) (w : Pt → ℝ) (hw : ∀ v ∈ t, 0 < w v)
    (hw1 : ∑ v ∈ t, w v = 1) (hx : ∑ v ∈ t, w v • v ∈ convexHull ℝ (s : Set Pt)) : t = s := by
  obtain ⟨v0, hv0⟩ : t.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨w0, hw0⟩ : s.Nonempty := Finset.card_pos.mp (by omega)
  have hr1 : 0 ≤ r1 := (h1 v0 hv0) ▸ dist_nonneg
  have hr2 : 0 ≤ r2 := (h2 w0 hw0) ▸ dist_nonneg
  set K : ℝ := ‖c1‖ ^ 2 - r1 ^ 2 - ‖c2‖ ^ 2 + r2 ^ 2 with hK
  let L : Pt → ℝ := fun y => 2 * inner ℝ y (c2 - c1) + K
  have hL : ∀ y, L y = (dist y c1 ^ 2 - r1 ^ 2) - (dist y c2 ^ 2 - r2 ^ 2) := by
    intro y
    simp only [L, dist_eq_norm, norm_sub_sq_real, inner_sub_right, hK]
    ring
  have hLt : ∀ v ∈ t, L v ≤ 0 := by
    intro v hv
    rw [hL, h1 v hv]
    have := e2 v (ht hv)
    nlinarith
  have hLs : ∀ v ∈ s, 0 ≤ L v := by
    intro v hv
    rw [hL, h2 v hv]
    have := e1 v (hs hv)
    nlinarith
  have hconv : Convex ℝ {y : Pt | 0 ≤ L y} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_ofPred_eq, L, inner_add_left, inner_smul_left] at hx hy ⊢
    simp only [RCLike.conj_to_real]
    have : K = a * K + b * K := by rw [← add_mul, hab, one_mul]
    nlinarith [mul_nonneg ha hx, mul_nonneg hb hy]
  have hxL : 0 ≤ L (∑ v ∈ t, w v • v) :=
    convexHull_min (fun v hv => hLs v hv) hconv hx
  have hsum : L (∑ v ∈ t, w v • v) = ∑ v ∈ t, w v * L v := by
    simp only [L, sum_inner, inner_smul_left, RCLike.conj_to_real, mul_add, Finset.sum_add_distrib,
      ← Finset.sum_mul, hw1, one_mul, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro v _
    ring
  have hzero : ∀ v ∈ t, w v * L v = 0 := by
    have hle : ∀ v ∈ t, w v * L v ≤ 0 := fun v hv =>
      mul_nonpos_of_nonneg_of_nonpos (hw v hv).le (hLt v hv)
    have h0 : ∑ v ∈ t, w v * L v = 0 := le_antisymm (Finset.sum_nonpos hle) (hsum ▸ hxL)
    exact (Finset.sum_eq_zero_iff_of_nonpos hle).mp h0
  have hon : ∀ v ∈ t, dist v c2 = r2 := by
    intro v hv
    have hLv : L v = 0 := by
      rcases mul_eq_zero.mp (hzero v hv) with h | h
      · exact absurd h (hw v hv).ne'
      · exact h
    rw [hL, h1 v hv] at hLv
    have hsq : dist v c2 ^ 2 = r2 ^ 2 := by linarith
    exact (pow_left_inj₀ dist_nonneg hr2 (by norm_num)).mp hsq
  have hsub : t ∪ s ⊆ S.filter (fun q => dist q c2 = r2) := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · exact Finset.mem_filter.mpr ⟨ht hv, hon v hv⟩
    · exact Finset.mem_filter.mpr ⟨hs hv, h2 v hv⟩
  have hcard : (t ∪ s).card ≤ 3 := (Finset.card_le_card hsub).trans (hgen c2 r2)
  have e_t : t = t ∪ s :=
    Finset.eq_of_subset_of_card_le Finset.subset_union_left (by omega)
  have e_s : s = t ∪ s :=
    Finset.eq_of_subset_of_card_le Finset.subset_union_right (by omega)
  rw [e_t, ← e_s]

theorem gen_erase (P : Finset Pt) (p : Pt) (h : NoFourConcyclic P) :
    NoFourConcyclic (P.erase p) := fun c r =>
  (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset p P))).trans (h c r)

theorem starRegion_closed (T : Finset (Finset Pt)) (p : Pt) : IsClosed (starRegion T p) := by
  unfold starRegion
  refine isClosed_biUnion_finset fun t _ => ?_
  exact isClosed_iUnion_of_finite fun _ => (Set.Finite.isCompact_convexHull (𝕜 := ℝ) t.finite_toSet).isClosed

theorem mem_star {T : Finset (Finset Pt)} {p : Pt} {t : Finset Pt} (ht : t ∈ T) (hp : p ∈ t)
    {x : Pt} (hx : x ∈ convexHull ℝ (t : Set Pt)) : x ∈ starRegion T p := by
  unfold starRegion
  exact Set.mem_iUnion₂.mpr ⟨t, ht, Set.mem_iUnion.mpr ⟨hp, hx⟩⟩

theorem sum_mem_hull (t : Finset Pt) (w : Pt → ℝ) (hw : ∀ v ∈ t, 0 < w v)
    (hw1 : ∑ v ∈ t, w v = 1) : ∑ v ∈ t, w v • v ∈ convexHull ℝ (t : Set Pt) :=
  (convex_convexHull ℝ _).sum_mem (fun v hv => (hw v hv).le) hw1
    (fun v hv => subset_convexHull ℝ _ (Finset.mem_coe.mpr hv))

end OMA.MO500316Proof

open OMA.S_mo_500316 OMA.MO500316Proof in
theorem OMA.solution : type_of% @OMA.S_mo_500316.main := by
  intro P p hp _ hgen T T' hT hT'
  obtain ⟨hTd, hTcov, -, -⟩ := hT
  obtain ⟨hT'd, hT'cov, -, -⟩ := hT'
  have hgen' := gen_erase P p hgen
  -- a Delaunay triangle of `P` avoiding `p` is Delaunay for `P.erase p`
  have transfer : ∀ t ∈ T, p ∉ t → t ⊆ P.erase p ∧ ∃ (c : Pt) (r : ℝ),
      (∀ v ∈ t, dist v c = r) ∧ ∀ q ∈ P.erase p, r ≤ dist q c := by
    intro t ht hpt
    obtain ⟨hsub, -, -, c, r, hc, he⟩ := hTd t ht
    refine ⟨fun v hv => Finset.mem_erase.mpr ⟨fun h => hpt (h ▸ hv), hsub hv⟩, c, r, hc,
      fun q hq => he q (Finset.mem_of_mem_erase hq)⟩
  constructor
  · intro t ht htn x hx
    by_cases hpt : p ∈ t
    · exact mem_star ht hpt hx
    exfalso
    obtain ⟨hsub, c1, r1, h1, e1⟩ := transfer t ht hpt
    have htc := (hTd t ht).2.1
    have hw1 : ∑ v ∈ t, (fun _ => (1 / 3 : ℝ)) v = 1 := by
      simp [Finset.sum_const, htc]
    have hy := sum_mem_hull t (fun _ => (1 / 3 : ℝ)) (fun _ _ => by norm_num) hw1
    have hy' := convexHull_mono (Finset.coe_subset.mpr hsub) hy
    rw [← hT'cov] at hy'
    obtain ⟨s, hs, hys⟩ := Set.mem_iUnion₂.mp hy'
    obtain ⟨hssub, hsc, -, c2, r2, h2, e2⟩ := hT'd s hs
    have := key (P.erase p) t s hgen' hsub htc hssub hsc c1 r1 h1 e1 c2 r2 h2 e2 _
      (fun _ _ => by norm_num) hw1 hys
    exact htn (this ▸ hs)
  · intro t ht htn
    obtain ⟨hsub, htc, -, c1, r1, h1, e1⟩ := hT'd t ht
    have strict : ∀ w : Pt → ℝ, (∀ v ∈ t, 0 < w v) → ∑ v ∈ t, w v = 1 →
        ∑ v ∈ t, w v • v ∈ starRegion T p := by
      intro w hw hw1
      have hy := sum_mem_hull t w hw hw1
      have hy' := convexHull_mono
        (Finset.coe_subset.mpr ((Finset.erase_subset p P).trans' hsub)) hy
      rw [← hTcov] at hy'
      obtain ⟨s, hs, hys⟩ := Set.mem_iUnion₂.mp hy'
      by_cases hps : p ∈ s
      · exact mem_star hs hps hys
      exfalso
      obtain ⟨hssub, c2, r2, h2, e2⟩ := transfer s hs hps
      have hsc := (hTd s hs).2.1
      have := key (P.erase p) t s hgen' hsub htc hssub hsc c1 r1 h1 e1 c2 r2 h2 e2 w hw hw1 hys
      exact htn (this ▸ hs)
    intro x hx
    obtain ⟨w, hw0, hw1, hwx⟩ := (Finset.mem_convexHull' (R := ℝ)).mp hx
    let f : ℝ → Pt := fun ε => ∑ v ∈ t, ((1 - ε) * w v + ε / 3) • v
    have hf : Continuous f := by
      apply continuous_finsetSum
      intro _ _
      fun_prop
    have hf0 : f 0 = x := by simp [f, hwx]
    have hlim : Filter.Tendsto f (nhdsWithin 0 (Set.Ioi 0)) (nhds x) :=
      hf0 ▸ (hf.tendsto 0).mono_left nhdsWithin_le_nhds
    refine (starRegion_closed T p).mem_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with ε hε
    obtain ⟨hε0, hε1⟩ := hε
    apply strict
    · intro v hv
      have := hw0 v hv
      have : 0 ≤ (1 - ε) * w v := mul_nonneg (by linarith) this
      linarith
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, hw1, Finset.sum_const, htc]
      simp
      ring
