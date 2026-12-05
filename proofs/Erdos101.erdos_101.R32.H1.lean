import OMAReductions.R_Erdos101_erdos_101_R32
import Mathlib
open EuclideanGeometry
open scoped Classical
lemma r2_ext {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i; fin_cases i <;> [exact h0; exact h1]
lemma l4_four {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (h : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) : (S.filter (fun p => p ∈ L)).card = 4 := by
  have h2 : ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard = 4 := h.2
  have e : ((L : Set ℝ²) ∩ (S : Set ℝ²)) = ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) := by
    ext x
    simp [and_comm]
  rw [e, Set.ncard_coe_finset] at h2
  exact h2

lemma line_eq_of_two {L : AffineSubspace ℝ ℝ²} {S : Finset ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²} (hp : p ∈ L) (hq : q ∈ L)
    (hpq : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, -, b, -, -, he⟩, -⟩ := hL
  rw [← he]
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne (by rw [he]; exact hp) (by rw [he]; exact hq) hpq

lemma lm_apply (p q : ℝ²) (t : ℝ) (i : Fin 2) :
    (AffineMap.lineMap p q t : ℝ²) i = p i + t * (q i - p i) := by
  rw [AffineMap.lineMap_apply_module]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R32.H1 := by
  intro S B hB
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam ∉ ((S ×ˢ S).filter (fun pq => pq.1 1 ≠ pq.2 1)).image
      (fun pq => (pq.2 0 - pq.1 0) / (pq.1 1 - pq.2 1)) := Infinite.exists_notMem_finset _
  let f : ℝ² → ℝ := fun p => p 0 + lam * p 1
  have hfinj : Set.InjOn f (S : Set ℝ²) := by
    intro p hp q hq h
    simp only [f] at h
    by_cases h1 : p 1 = q 1
    · have h0 : p 0 = q 0 := by rw [h1] at h; linarith
      exact r2_ext h0 h1
    · exfalso
      apply hlam
      refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨hp, hq⟩, h1⟩, ?_⟩
      simp only
      have hd : p 1 - q 1 ≠ 0 := sub_ne_zero.mpr h1
      field_simp
      linarith
  have hflm : ∀ (a b : ℝ²) (r : ℝ), f (AffineMap.lineMap a b r) = f a + r * (f b - f a) := by
    intro a b r; simp only [f, lm_apply]; ring
  let PL : AffineSubspace ℝ ℝ² → Finset ℝ² := fun L => S.filter (fun p => p ∈ L)
  have hPL4 : ∀ L ∈ B, ((PL L).image f).card = 4 := by
    intro L hL
    rw [Finset.card_image_of_injOn (fun a ha b hb h => hfinj (Finset.mem_filter.mp ha).1
      (Finset.mem_filter.mp hb).1 h)]
    exact l4_four (hB L hL)
  let xs : Fin 4 → AffineSubspace ℝ ℝ² → ℝ := fun i L =>
    if h : ((PL L).image f).card = 4 then ((PL L).image f).orderEmbOfFin h i else 0
  have hx : ∀ L (hL : L ∈ B), ∀ i, xs i L = ((PL L).image f).orderEmbOfFin (hPL4 L hL) i := by
    intro L hL i; simp only [xs, dif_pos (hPL4 L hL)]
  have hxlt : ∀ L ∈ B, ∀ i j : Fin 4, i < j → xs i L < xs j L := by
    intro L hL i j hij; rw [hx L hL, hx L hL]
    exact (Finset.orderEmbOfFin _ _).strictMono hij
  let pt : Fin 4 → AffineSubspace ℝ ℝ² → ℝ² := fun i L =>
    if h : ∃ z ∈ PL L, f z = xs i L then h.choose else 0
  have hpt : ∀ L ∈ B, ∀ i, pt i L ∈ S ∧ pt i L ∈ L ∧ f (pt i L) = xs i L := by
    intro L hL i
    have hm : xs i L ∈ (PL L).image f := by
      rw [hx L hL i]; exact Finset.orderEmbOfFin_mem _ _ _
    have h : ∃ z ∈ PL L, f z = xs i L := Finset.mem_image.mp hm
    simp only [pt, dif_pos h]
    obtain ⟨h1, h2⟩ := h.choose_spec
    exact ⟨(Finset.mem_filter.mp h1).1, (Finset.mem_filter.mp h1).2, h2⟩
  have hflt : ∀ L ∈ B, ∀ i j : Fin 4, i < j → f (pt i L) < f (pt j L) := by
    intro L hL i j hij
    rw [(hpt L hL i).2.2, (hpt L hL j).2.2]; exact hxlt L hL i j hij
  have hbetw : ∀ L ∈ B, ∀ i : Fin 4, ∃ r : ℝ,
      AffineMap.lineMap (pt 0 L) (pt 3 L) r = pt i L ∧
      r = (f (pt i L) - f (pt 0 L)) / (f (pt 3 L) - f (pt 0 L)) := by
    intro L hL i
    have h03 := hflt L hL 0 3 (by decide)
    have hne : pt 0 L ≠ pt 3 L := fun h => by rw [h] at h03; exact lt_irrefl _ h03
    have hLeq := line_eq_of_two (hB L hL) (hpt L hL 0).2.1 (hpt L hL 3).2.1 hne
    have hmem : pt i L ∈ line[ℝ, pt 0 L, pt 3 L] := by rw [hLeq]; exact (hpt L hL i).2.1
    obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hmem
    refine ⟨r, hr, ?_⟩
    have := hflm (pt 0 L) (pt 3 L) r
    rw [hr] at this
    have hd : f (pt 3 L) - f (pt 0 L) ≠ 0 := by linarith
    field_simp
    linarith
  refine ⟨fun L => {pt 0 L, pt 3 L}, fun L => {pt 1 L, pt 2 L}, fun L hL => ?_⟩
  have hne : ∀ i j : Fin 4, i < j → pt i L ≠ pt j L := fun i j hij h => by
    have := hflt L hL i j hij; rw [h] at this; exact lt_irrefl _ this
  have hfilt : S.filter (fun p => p ∈ L) = {pt 0 L, pt 1 L, pt 2 L, pt 3 L} := by
    apply Finset.Subset.antisymm
    · intro p hp
      have hm : f p ∈ (PL L).image f := Finset.mem_image_of_mem _ hp
      rw [← Finset.image_orderEmbOfFin_univ _ (hPL4 L hL)] at hm
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hm
      have hpi : p = pt i L := hfinj (Finset.mem_filter.mp hp).1 (hpt L hL i).1
        (by rw [(hpt L hL i).2.2, hx L hL i]; exact hi.symm)
      rw [hpi]
      fin_cases i <;> simp
    · intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl <;>
        exact Finset.mem_filter.mpr ⟨(hpt L hL _).1, (hpt L hL _).2.1⟩
  have hd : 0 < f (pt 3 L) - f (pt 0 L) := by have := hflt L hL 0 3 (by decide); linarith
  have hint : ∀ q ∈ ({pt 1 L, pt 2 L} : Finset ℝ²), ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      AffineMap.lineMap (pt 0 L) (pt 3 L) t = q := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> [obtain ⟨r, hr, e⟩ := hbetw L hL 1; obtain ⟨r, hr, e⟩ := hbetw L hL 2] <;>
    · have a01 := hflt L hL 0 1 (by decide)
      have a13 := hflt L hL 1 3 (by decide)
      have a02 := hflt L hL 0 2 (by decide)
      have a23 := hflt L hL 2 3 (by decide)
      refine ⟨r, ?_, ?_, hr⟩
      · rw [e]; apply div_pos <;> linarith
      · rw [e, div_lt_one hd]; linarith
  refine ⟨Finset.card_pair (hne 0 3 (by decide)), Finset.card_pair (hne 1 2 (by decide)), ?_, ?_,
    pt 0 L, pt 3 L, hne 0 3 (by decide), rfl, hint, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx'
    rcases hx with rfl | rfl <;> rcases hx' with h | h
    · exact hne 0 1 (by decide) h
    · exact hne 0 2 (by decide) h
    · exact hne 1 3 (by decide) h.symm
    · exact hne 2 3 (by decide) h.symm
  · rw [hfilt]
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  · intro c q hq
    obtain ⟨t, ht0, ht1, hqt⟩ := hint q hq
    have h03 := hne 0 3 (by decide)
    set e0 := pt 0 L
    set e1 := pt 3 L
    have hD : 0 < (e1 0 - e0 0) ^ 2 + (e1 1 - e0 1) ^ 2 := by
      by_contra hc
      exact h03 (r2_ext (by nlinarith [sq_nonneg (e1 1 - e0 1)]) (by nlinarith [sq_nonneg (e1 0 - e0 0)]))
    rw [← hqt, lm_apply, lm_apply]
    set A := (e0 0 - c 0) ^ 2 + (e0 1 - c 1) ^ 2
    set B' := (e1 0 - c 0) ^ 2 + (e1 1 - c 1) ^ 2
    have key : (e0 0 + t * (e1 0 - e0 0) - c 0) ^ 2 + (e0 1 + t * (e1 1 - e0 1) - c 1) ^ 2 =
        (1 - t) * A + t * B' - t * (1 - t) * ((e1 0 - e0 0) ^ 2 + (e1 1 - e0 1) ^ 2) := by
      simp only [A, B']; ring
    rw [key]
    have hpos : 0 < t * (1 - t) * ((e1 0 - e0 0) ^ 2 + (e1 1 - e0 1) ^ 2) :=
      mul_pos (mul_pos ht0 (by linarith)) hD
    have hA := le_max_left A B'
    have hB := le_max_right A B'
    nlinarith

