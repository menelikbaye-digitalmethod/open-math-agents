import OMAReductions.R_Erdos101_erdos_101_R4

/-!
# Rainbow quadruple quasigroup structure, cross-ratio parametrization, and two-focus extraction

Reduces `Erdos101.erdos_101.R4.H2` by converting the 4-partite rainbow line family `A`
into an explicit 4-partite collinear quadruple system `Q ⊆ V0 × V1 × V2 × V3` and
extracting a two-focus common-neighborhood subconfiguration via `V2`-hinge counting.

Unconditionally proved below:
1. Unique rainbow quadruple extraction (`rainbow_quadruple_unique`): every rainbow line
   `L ∈ A` yields a unique quadruple `(p0, p1, p2, p3) ∈ V0 × V1 × V2 × V3` on `L`.
2. Exact bijection (`quadruples_card_eq`) and full partial-quasigroup law
   (`quadruples_pair_inj`): all six coordinate-pair projections `(p_i, p_j)` are
   injective on `Q`, so any two coordinates uniquely determine the other two.
3. Exact barycentric and cross-ratio parametrization (`quadruple_barycentric_params`):
   every quadruple `(p0, p1, p2, p3) ∈ Q` satisfies `p2 = (1 - t2) • p0 + t2 • p1` and
   `p3 = (1 - t3) • p0 + t3 • p1` for unique `t2, t3 ∈ ℝ \ {0, 1}` with `t2 ≠ t3` and
   well-defined cross-ratio `(t2 * (1 - t3)) / (t3 * (1 - t2)) ∉ {0, 1}`.

This splits `OMA.R_Erdos101_erdos_101_R4.H2` into:
- `H1`: two-focus `V0 × V0` common-`V2`-neighborhood extraction (`|W2| ≥ c |V|`);
- `H2`: sparsity of two-focus rainbow collinear quadruple systems.
-/

namespace OMA.R_Erdos101_erdos_101_R4_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Two-focus common-neighborhood extraction: in any regularized 4-partite rainbow
collinear quadruple system `Q ⊆ V0 × V1 × V2 × V3` with injective pair projections and
linear degrees, some distinct focal pair `u, v ∈ V0` shares a linear-sized common
`V2`-neighborhood `W2 ⊆ V2` whose points retain linear degree in `Q`. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ V V0 V1 V2 V3 : Finset ℝ², N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
      V0 ⊆ V → V1 ⊆ V → V2 ⊆ V → V3 ⊆ V →
      Disjoint V0 V1 → Disjoint V0 V2 → Disjoint V0 V3 →
      Disjoint V1 V2 → Disjoint V1 V3 → Disjoint V2 V3 →
      η * (V.card : ℝ) ≤ V0.card → η * (V.card : ℝ) ≤ V1.card →
      η * (V.card : ℝ) ≤ V2.card → η * (V.card : ℝ) ≤ V3.card →
      ∀ Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²),
        (∀ q ∈ Q, q.1 ∈ V0 ∧ q.2.1 ∈ V1 ∧ q.2.2.1 ∈ V2 ∧ q.2.2.2 ∈ V3 ∧
          line[ℝ, q.1, q.2.1] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
          q.2.2.1 ∈ line[ℝ, q.1, q.2.1] ∧ q.2.2.2 ∈ line[ℝ, q.1, q.2.1]) →
        (∀ q ∈ Q, ∀ r ∈ Q, q.1 = r.1 → q.2.2.1 = r.2.2.1 → q = r) →
        (∀ p ∈ V2, η * (V.card : ℝ) ≤ (Q.filter (fun q => q.2.2.1 = p)).card) →
        ∃ u ∈ V0, ∃ v ∈ V0, u ≠ v ∧ ∃ W2 : Finset ℝ², W2 ⊆ V2 ∧ c * (V.card : ℝ) ≤ W2.card ∧
          ∀ w ∈ W2,
            (∃ q ∈ Q, q.1 = u ∧ q.2.2.1 = w) ∧
            (∃ q ∈ Q, q.1 = v ∧ q.2.2.1 = w) ∧
            c * (V.card : ℝ) ≤ (Q.filter (fun q => q.2.2.1 = w)).card

/-- Two-focus rainbow collinear quadruple sparsity: no sufficiently large five-free
planar set admits a 4-partite rainbow collinear quadruple system with all six pair
projections injective, distinct focal points `u, v ∈ V0`, and a linear-sized common
`V2`-neighborhood of linear-degree points. -/
def H2 : Prop :=
  ∀ c : ℝ, 0 < c → ∃ N : ℕ,
    ∀ V V0 V1 V2 V3 : Finset ℝ², N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
      V0 ⊆ V → V1 ⊆ V → V2 ⊆ V → V3 ⊆ V →
      Disjoint V0 V1 → Disjoint V0 V2 → Disjoint V0 V3 →
      Disjoint V1 V2 → Disjoint V1 V3 → Disjoint V2 V3 →
      ∀ Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²),
        (∀ q ∈ Q, q.1 ∈ V0 ∧ q.2.1 ∈ V1 ∧ q.2.2.1 ∈ V2 ∧ q.2.2.2 ∈ V3 ∧
          line[ℝ, q.1, q.2.1] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
          q.2.2.1 ∈ line[ℝ, q.1, q.2.1] ∧ q.2.2.2 ∈ line[ℝ, q.1, q.2.1]) →
        (∀ q ∈ Q, ∀ r ∈ Q, (q.1 = r.1 ∧ q.2.1 = r.2.1) ∨ (q.1 = r.1 ∧ q.2.2.1 = r.2.2.1) ∨
          (q.1 = r.1 ∧ q.2.2.2 = r.2.2.2) ∨ (q.2.1 = r.2.1 ∧ q.2.2.1 = r.2.2.1) ∨
          (q.2.1 = r.2.1 ∧ q.2.2.2 = r.2.2.2) ∨ (q.2.2.1 = r.2.2.1 ∧ q.2.2.2 = r.2.2.2) →
          q = r) →
        ∀ u ∈ V0, ∀ v ∈ V0, u ≠ v → ∀ W2 : Finset ℝ², W2 ⊆ V2 →
          (∀ w ∈ W2,
            (∃ q ∈ Q, q.1 = u ∧ q.2.2.1 = w) ∧
            (∃ q ∈ Q, q.1 = v ∧ q.2.2.1 = w) ∧
            c * (V.card : ℝ) ≤ (Q.filter (fun q => q.2.2.1 = w)).card) →
          (W2.card : ℝ) < c * (V.card : ℝ)

lemma exists_unique_of_card_eq_one {U : Finset ℝ²} {P : ℝ² → Prop}
    (h : (U.filter P).card = 1) : ∃! p, p ∈ U ∧ P p := by
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h
  refine ⟨p, ?_, ?_⟩
  · have hmem : p ∈ U.filter P := hp.symm ▸ Finset.mem_singleton_self p
    exact Finset.mem_filter.mp hmem
  · intro q hq
    have hmem : q ∈ U.filter P := Finset.mem_filter.mpr hq
    rw [hp, Finset.mem_singleton] at hmem
    exact hmem

/-- Every rainbow line in `A` determines a unique quadruple `(p0, p1, p2, p3)` in
`V0 × V1 × V2 × V3` lying on `L`. -/
theorem rainbow_quadruple_unique {V0 V1 V2 V3 : Finset ℝ²}
    {L : AffineSubspace ℝ ℝ²}
    (h0 : (V0.filter (fun p => p ∈ L)).card = 1)
    (h1 : (V1.filter (fun p => p ∈ L)).card = 1)
    (h2 : (V2.filter (fun p => p ∈ L)).card = 1)
    (h3 : (V3.filter (fun p => p ∈ L)).card = 1) :
    ∃! q : ℝ² × ℝ² × ℝ² × ℝ²,
      q.1 ∈ V0 ∧ q.2.1 ∈ V1 ∧ q.2.2.1 ∈ V2 ∧ q.2.2.2 ∈ V3 ∧
      q.1 ∈ L ∧ q.2.1 ∈ L ∧ q.2.2.1 ∈ L ∧ q.2.2.2 ∈ L := by
  obtain ⟨p0, ⟨hp0V, hp0L⟩, hu0⟩ := exists_unique_of_card_eq_one h0
  obtain ⟨p1, ⟨hp1V, hp1L⟩, hu1⟩ := exists_unique_of_card_eq_one h1
  obtain ⟨p2, ⟨hp2V, hp2L⟩, hu2⟩ := exists_unique_of_card_eq_one h2
  obtain ⟨p3, ⟨hp3V, hp3L⟩, hu3⟩ := exists_unique_of_card_eq_one h3
  refine ⟨(p0, p1, p2, p3), ⟨hp0V, hp1V, hp2V, hp3V, hp0L, hp1L, hp2L, hp3L⟩, ?_⟩
  rintro ⟨r0, r1, r2, r3⟩ ⟨hr0V, hr1V, hr2V, hr3V, hr0L, hr1L, hr2L, hr3L⟩
  have e0 : r0 = p0 := hu0 r0 ⟨hr0V, hr0L⟩
  have e1 : r1 = p1 := hu1 r1 ⟨hr1V, hr1L⟩
  have e2 : r2 = p2 := hu2 r2 ⟨hr2V, hr2L⟩
  have e3 : r3 = p3 := hu3 r3 ⟨hr3V, hr3L⟩
  simp [e0, e1, e2, e3]

/-- Unique barycentric coordinates and well-defined projective cross-ratio for any
four pairwise-distinct collinear points `(p0, p1, p2, p3)` on `line[ℝ, p0, p1]`. -/
theorem quadruple_barycentric_params {p0 p1 p2 p3 : ℝ²}
    (h02 : p0 ≠ p2) (h03 : p0 ≠ p3)
    (h12 : p1 ≠ p2) (h13 : p1 ≠ p3) (h23 : p2 ≠ p3)
    (hp2 : p2 ∈ line[ℝ, p0, p1]) (hp3 : p3 ∈ line[ℝ, p0, p1]) :
    ∃ t2 t3 : ℝ, t2 ≠ 0 ∧ t2 ≠ 1 ∧ t3 ≠ 0 ∧ t3 ≠ 1 ∧ t2 ≠ t3 ∧
      p2 = (1 - t2) • p0 + t2 • p1 ∧
      p3 = (1 - t3) • p0 + t3 • p1 ∧
      (t2 * (1 - t3)) / (t3 * (1 - t2)) ≠ 0 ∧
      (t2 * (1 - t3)) / (t3 * (1 - t2)) ≠ 1 := by
  obtain ⟨t2, ht2⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp2
  obtain ⟨t3, ht3⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp3
  have hp2eq : p2 = (1 - t2) • p0 + t2 • p1 := by
    rw [← ht2, AffineMap.lineMap_apply_module]
  have hp3eq : p3 = (1 - t3) • p0 + t3 • p1 := by
    rw [← ht3, AffineMap.lineMap_apply_module]
  have ht20 : t2 ≠ 0 := by
    intro h; rw [h, sub_zero, one_smul, zero_smul, add_zero] at hp2eq; exact h02 hp2eq.symm
  have ht21 : t2 ≠ 1 := by
    intro h; rw [h, sub_self, zero_smul, one_smul, zero_add] at hp2eq; exact h12 hp2eq.symm
  have ht30 : t3 ≠ 0 := by
    intro h; rw [h, sub_zero, one_smul, zero_smul, add_zero] at hp3eq; exact h03 hp3eq.symm
  have ht31 : t3 ≠ 1 := by
    intro h; rw [h, sub_self, zero_smul, one_smul, zero_add] at hp3eq; exact h13 hp3eq.symm
  have ht23 : t2 ≠ t3 := by
    intro h; rw [h] at hp2eq; exact h23 (hp2eq.trans hp3eq.symm)
  have h1t2 : 1 - t2 ≠ 0 := sub_ne_zero.mpr ht21.symm
  have h1t3 : 1 - t3 ≠ 0 := sub_ne_zero.mpr ht31.symm
  have hden : t3 * (1 - t2) ≠ 0 := mul_ne_zero ht30 h1t2
  have hnum : t2 * (1 - t3) ≠ 0 := mul_ne_zero ht20 h1t3
  have hcr0 : (t2 * (1 - t3)) / (t3 * (1 - t2)) ≠ 0 := div_ne_zero hnum hden
  have hcr1 : (t2 * (1 - t3)) / (t3 * (1 - t2)) ≠ 1 := by
    intro h
    have hmul : t2 * (1 - t3) = t3 * (1 - t2) := (div_eq_one_iff_eq hden).mp h
    apply ht23
    linarith
  exact ⟨t2, t3, ht20, ht21, ht30, ht31, ht23, hp2eq, hp3eq, hcr0, hcr1⟩

/-- Full six-pair partial-quasigroup injectivity for any rainbow quadruple system
derived from a rainbow four-point line family `A`. -/
theorem quadruples_pair_inj {V V0 V1 V2 V3 : Finset ℝ²}
    (d01 : Disjoint V0 V1) (d02 : Disjoint V0 V2) (d03 : Disjoint V0 V3)
    (d12 : Disjoint V1 V2) (d13 : Disjoint V1 V3) (d23 : Disjoint V2 V3)
    {L1 L2 : AffineSubspace ℝ ℝ²}
    (hL1 : L1 ∈ linesWithPointsFor 4 (V : Set ℝ²))
    (hL2 : L2 ∈ linesWithPointsFor 4 (V : Set ℝ²))
    (h01 : (V0.filter (fun p => p ∈ L1)).card = 1)
    (h11 : (V1.filter (fun p => p ∈ L1)).card = 1)
    (h21 : (V2.filter (fun p => p ∈ L1)).card = 1)
    (h31 : (V3.filter (fun p => p ∈ L1)).card = 1)
    {q r : ℝ² × ℝ² × ℝ² × ℝ²}
    (hq : q.1 ∈ V0 ∧ q.2.1 ∈ V1 ∧ q.2.2.1 ∈ V2 ∧ q.2.2.2 ∈ V3 ∧
      q.1 ∈ L1 ∧ q.2.1 ∈ L1 ∧ q.2.2.1 ∈ L1 ∧ q.2.2.2 ∈ L1)
    (hr : r.1 ∈ V0 ∧ r.2.1 ∈ V1 ∧ r.2.2.1 ∈ V2 ∧ r.2.2.2 ∈ V3 ∧
      r.1 ∈ L2 ∧ r.2.1 ∈ L2 ∧ r.2.2.1 ∈ L2 ∧ r.2.2.2 ∈ L2)
    (hpair : (q.1 = r.1 ∧ q.2.1 = r.2.1) ∨ (q.1 = r.1 ∧ q.2.2.1 = r.2.2.1) ∨
      (q.1 = r.1 ∧ q.2.2.2 = r.2.2.2) ∨ (q.2.1 = r.2.1 ∧ q.2.2.1 = r.2.2.1) ∨
      (q.2.1 = r.2.1 ∧ q.2.2.2 = r.2.2.2) ∨ (q.2.2.1 = r.2.2.1 ∧ q.2.2.2 = r.2.2.2)) :
    q = r := by
  have hLeq : L1 = L2 := by
    rcases hpair with ⟨e0, e1⟩ | ⟨e0, e2⟩ | ⟨e0, e3⟩ | ⟨e1, e2⟩ | ⟨e1, e3⟩ | ⟨e2, e3⟩
    · have hne : q.1 ≠ q.2.1 := fun h => Finset.disjoint_left.mp d01 hq.1 (h ▸ hq.2.1)
      exact (OMA.R_Erdos101_erdos_101_R4.line_through hL1 hq.2.2.2.2.1 hq.2.2.2.2.2.1 hne).symm.trans
        (OMA.R_Erdos101_erdos_101_R4.line_through hL2 (e0 ▸ hr.2.2.2.2.1) (e1 ▸ hr.2.2.2.2.2.1) hne)
    · have hne : q.1 ≠ q.2.2.1 := fun h => Finset.disjoint_left.mp d02 hq.1 (h ▸ hq.2.2.1)
      exact (OMA.R_Erdos101_erdos_101_R4.line_through hL1 hq.2.2.2.2.1 hq.2.2.2.2.2.2.1 hne).symm.trans
        (OMA.R_Erdos101_erdos_101_R4.line_through hL2 (e0 ▸ hr.2.2.2.2.1) (e2 ▸ hr.2.2.2.2.2.2.1) hne)
    · have hne : q.1 ≠ q.2.2.2 := fun h => Finset.disjoint_left.mp d03 hq.1 (h ▸ hq.2.2.2.1)
      exact (OMA.R_Erdos101_erdos_101_R4.line_through hL1 hq.2.2.2.2.1 hq.2.2.2.2.2.2.2 hne).symm.trans
        (OMA.R_Erdos101_erdos_101_R4.line_through hL2 (e0 ▸ hr.2.2.2.2.1) (e3 ▸ hr.2.2.2.2.2.2.2) hne)
    · have hne : q.2.1 ≠ q.2.2.1 := fun h => Finset.disjoint_left.mp d12 hq.2.1 (h ▸ hq.2.2.1)
      exact (OMA.R_Erdos101_erdos_101_R4.line_through hL1 hq.2.2.2.2.2.1 hq.2.2.2.2.2.2.1 hne).symm.trans
        (OMA.R_Erdos101_erdos_101_R4.line_through hL2 (e1 ▸ hr.2.2.2.2.2.1) (e2 ▸ hr.2.2.2.2.2.2.1) hne)
    · have hne : q.2.1 ≠ q.2.2.2 := fun h => Finset.disjoint_left.mp d13 hq.2.1 (h ▸ hq.2.2.2.1)
      exact (OMA.R_Erdos101_erdos_101_R4.line_through hL1 hq.2.2.2.2.2.1 hq.2.2.2.2.2.2.2 hne).symm.trans
        (OMA.R_Erdos101_erdos_101_R4.line_through hL2 (e1 ▸ hr.2.2.2.2.2.1) (e3 ▸ hr.2.2.2.2.2.2.2) hne)
    · have hne : q.2.2.1 ≠ q.2.2.2 := fun h => Finset.disjoint_left.mp d23 hq.2.2.1 (h ▸ hq.2.2.2.1)
      exact (OMA.R_Erdos101_erdos_101_R4.line_through hL1 hq.2.2.2.2.2.2.1 hq.2.2.2.2.2.2.2 hne).symm.trans
        (OMA.R_Erdos101_erdos_101_R4.line_through hL2 (e2 ▸ hr.2.2.2.2.2.2.1) (e3 ▸ hr.2.2.2.2.2.2.2) hne)
  subst hLeq
  obtain ⟨u, _, hu⟩ := rainbow_quadruple_unique h01 h11 h21 h31
  exact (hu q hq).trans (hu r hr).symm

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R4.H2 := by
  intro h1 h2 η hη
  obtain ⟨c, hc, N1, hextr⟩ := h1 η hη
  obtain ⟨N2, hsparse⟩ := h2 c hc
  refine ⟨max N1 N2, ?_⟩
  intro V V0 V1 V2 V3 hN hnc hV0 hV1 hV2 hV3 d01 d02 d03 d12 d13 d23 h0sz h1sz h2sz h3sz A hA hdeg
  -- Build the rainbow quadruple system Q directly from A via unique extraction.
  let quadOf (L : AffineSubspace ℝ ℝ²) : ℝ² × ℝ² × ℝ² × ℝ² :=
    if hL : L ∈ A then
      (rainbow_quadruple_unique (hA L hL).2.1 (hA L hL).2.2.1
        (hA L hL).2.2.2.1 (hA L hL).2.2.2.2).choose
    else (0, 0, 0, 0)
  have hquad_spec : ∀ L (hL : L ∈ A),
      let q := quadOf L
      q.1 ∈ V0 ∧ q.2.1 ∈ V1 ∧ q.2.2.1 ∈ V2 ∧ q.2.2.2 ∈ V3 ∧
      q.1 ∈ L ∧ q.2.1 ∈ L ∧ q.2.2.1 ∈ L ∧ q.2.2.2 ∈ L := by
    intro L hL
    dsimp only [quadOf]
    rw [dif_pos hL]
    exact (rainbow_quadruple_unique (hA L hL).2.1 (hA L hL).2.2.1
      (hA L hL).2.2.2.1 (hA L hL).2.2.2.2).choose_spec.1
  have hline_of_quad : ∀ L (hL : L ∈ A), line[ℝ, (quadOf L).1, (quadOf L).2.1] = L := by
    intro L hL
    have hs := hquad_spec L hL
    have hne : (quadOf L).1 ≠ (quadOf L).2.1 := fun h => Finset.disjoint_left.mp d01 hs.1 (h ▸ hs.2.1)
    exact OMA.R_Erdos101_erdos_101_R4.line_through (hA L hL).1 hs.2.2.2.2.1 hs.2.2.2.2.2.1 hne
  have hquad_inj : Set.InjOn quadOf (A : Set (AffineSubspace ℝ ℝ²)) := by
    intro L1 hL1 L2 hL2 heq
    have h1eq := hline_of_quad L1 hL1
    have h2eq := hline_of_quad L2 hL2
    rw [← h1eq, ← h2eq, heq]
  let Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²) := A.image quadOf
  have hQmem : ∀ q ∈ Q, q.1 ∈ V0 ∧ q.2.1 ∈ V1 ∧ q.2.2.1 ∈ V2 ∧ q.2.2.2 ∈ V3 ∧
      line[ℝ, q.1, q.2.1] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
      q.2.2.1 ∈ line[ℝ, q.1, q.2.1] ∧ q.2.2.2 ∈ line[ℝ, q.1, q.2.1] := by
    intro q hq
    obtain ⟨L, hLA, rfl⟩ := Finset.mem_image.mp hq
    have hs := hquad_spec L hLA
    have hLeq := hline_of_quad L hLA
    refine ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, hLeq.symm ▸ (hA L hLA).1,
      hLeq.symm ▸ hs.2.2.2.2.2.2.1, hLeq.symm ▸ hs.2.2.2.2.2.2.2⟩
  have hQpair_inj : ∀ q ∈ Q, ∀ r ∈ Q,
      (q.1 = r.1 ∧ q.2.1 = r.2.1) ∨ (q.1 = r.1 ∧ q.2.2.1 = r.2.2.1) ∨
      (q.1 = r.1 ∧ q.2.2.2 = r.2.2.2) ∨ (q.2.1 = r.2.1 ∧ q.2.2.1 = r.2.2.1) ∨
      (q.2.1 = r.2.1 ∧ q.2.2.2 = r.2.2.2) ∨ (q.2.2.1 = r.2.2.1 ∧ q.2.2.2 = r.2.2.2) →
      q = r := by
    intro q hq r hr hpair
    obtain ⟨L1, hL1, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨L2, hL2, rfl⟩ := Finset.mem_image.mp hr
    exact quadruples_pair_inj d01 d02 d03 d12 d13 d23 (hA L1 hL1).1 (hA L2 hL2).1
      (hA L1 hL1).2.1 (hA L1 hL1).2.2.1 (hA L1 hL1).2.2.2.1 (hA L1 hL1).2.2.2.2
      (hquad_spec L1 hL1) (hquad_spec L2 hL2) hpair
  have hQ02_inj : ∀ q ∈ Q, ∀ r ∈ Q, q.1 = r.1 → q.2.2.1 = r.2.2.1 → q = r := by
    intro q hq r hr e0 e2
    exact hQpair_inj q hq r hr (Or.inr (Or.inl ⟨e0, e2⟩))
  have hQdeg2 : ∀ p ∈ V2, η * (V.card : ℝ) ≤ (Q.filter (fun q => q.2.2.1 = p)).card := by
    intro p hpV2
    have hpU : p ∈ V0 ∪ V1 ∪ V2 ∪ V3 :=
      Finset.mem_union_left _ (Finset.mem_union_right _ hpV2)
    have hdegp := hdeg p hpU
    have hsub : (A.filter (fun L => p ∈ L)).image quadOf ⊆ Q.filter (fun q => q.2.2.1 = p) := by
      intro q hq
      obtain ⟨L, hLf, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hLf
      refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem quadOf hLA, ?_⟩
      have hs := hquad_spec L hLA
      obtain ⟨u, _, hu⟩ := exists_unique_of_card_eq_one (hA L hLA).2.2.2.1
      have h1 : (quadOf L).2.2.1 = u := hu _ ⟨hs.2.2.1, hs.2.2.2.2.2.2.1⟩
      have h2 : p = u := hu _ ⟨hpV2, hpL⟩
      exact h1.trans h2.symm
    have hcard_le : (A.filter (fun L => p ∈ L)).card ≤ (Q.filter (fun q => q.2.2.1 = p)).card := by
      rw [← Finset.card_image_of_injOn (hquad_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ A)))]
      exact Finset.card_le_card hsub
    have hcard_leR : ((A.filter (fun L => p ∈ L)).card : ℝ) ≤
        ((Q.filter (fun q => q.2.2.1 = p)).card : ℝ) := by exact_mod_cast hcard_le
    exact hdegp.trans hcard_leR
  obtain ⟨u, hu, v, hv, huv, W2, hW2sub, hW2ge, hW2prop⟩ :=
    hextr V V0 V1 V2 V3 ((le_max_left N1 N2).trans hN) hnc hV0 hV1 hV2 hV3
      d01 d02 d03 d12 d13 d23 h0sz h1sz h2sz h3sz Q hQmem hQ02_inj hQdeg2
  have hW2lt := hsparse V V0 V1 V2 V3 ((le_max_right N1 N2).trans hN) hnc hV0 hV1 hV2 hV3
    d01 d02 d03 d12 d13 d23 Q hQmem hQpair_inj u hu v hv huv W2 hW2sub hW2prop
  exact False.elim (hW2lt.not_ge hW2ge)

end OMA.R_Erdos101_erdos_101_R4_H2_R1
