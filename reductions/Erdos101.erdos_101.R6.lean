import FormalConjectures.ErdosProblems.«101»

/-!
# Point-line duality and dual 4-fold concurrency core reduction for four-point lines

This reduction of Erdős Problem 101 applies algebraic point-line duality in the plane,
independent of algebraic curves, Ruzsa-Szemerédi graphs, anchor sets, 4-partite rainbow
partitions, and focal-triangle three-webs.

Under the point-line polarity sending a primal point `a = (a 0, a 1) ∈ ℝ²` to the dual
non-vertical line `q 1 = a 0 * q 0 - a 1` and a non-vertical primal line `y = m x - c` to
the dual point `q = (m, c) ∈ ℝ²`, incidence is preserved identically: `a` lies on the primal
line iff `q` lies on the dual line of `a`.

Unconditionally, any vertical four-point line is uniquely determined by its constant
`x`-coordinate, so at most `|S|` four-point lines of a finite point set `S` are vertical.
Every non-vertical four-point line maps injectively to a unique dual point `q ∈ ℝ²` lying on
exact 4 dual lines from `S`, while `NonCollinearFor 5 S` ensures that no point of `ℝ²` lies
on 5 dual lines from `S`.

The first hypothesis `H1` extracts from any dense dual 4-fold concurrency configuration
`(A, Q)` a linear-sized subconfiguration `(A', Q')` with quadratic `|Q'|` and linear minimum
dual-line degree on every `a ∈ A'`. The second hypothesis `H2` asserts that no such
minimum-degree dual 4-fold concurrency core can remain quadratically dense.
-/

namespace OMA.R_Erdos101_erdos_101_R6

open EuclideanGeometry Filter Asymptotics
open scoped Classical Finset

/-- Dual minimum-degree 4-fold concurrency core extraction: from any finite set `A ⊆ ℝ²` of
dual lines with no 5 concurrent and a set `Q ⊆ ℝ²` of at least `δ |A|²` four-fold
concurrency vertices, one can extract subsets `A' ⊆ A` and `Q' ⊆ Q` with linear `|A'|`,
quadratic `|Q'|`, exact 4-fold concurrency on `Q'`, and linear minimum degree on `A'`. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ (A Q : Finset ℝ²), N ≤ A.card →
      (∀ q : ℝ², (A.filter (fun a => q 1 = a 0 * q 0 - a 1)).card ≤ 4) →
      (∀ q ∈ Q, (A.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 4) →
      δ * (A.card : ℝ) ^ 2 ≤ Q.card →
      ∃ A' Q' : Finset ℝ², A' ⊆ A ∧ Q' ⊆ Q ∧
        η * (A.card : ℝ) ≤ A'.card ∧
        η * (A'.card : ℝ) ^ 2 ≤ Q'.card ∧
        (∀ q ∈ Q', (A'.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 4) ∧
        (∀ a ∈ A', η * (A'.card : ℝ) ≤ (Q'.filter (fun q => q 1 = a 0 * q 0 - a 1)).card)

/-- Dual minimum-degree 4-fold concurrency sparsity: no sufficiently large arrangement `A` of
dual lines with no 5 concurrent can support `η |A|²` four-fold concurrency vertices `Q` while
every dual line `a ∈ A` passes through at least `η |A|` vertices of `Q`. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ,
    ∀ (A Q : Finset ℝ²), N ≤ A.card →
      (∀ q : ℝ², (A.filter (fun a => q 1 = a 0 * q 0 - a 1)).card ≤ 4) →
      (∀ q ∈ Q, (A.filter (fun a => q 1 = a 0 * q 0 - a 1)).card = 4) →
      (∀ a ∈ A, η * (A.card : ℝ) ≤ (Q.filter (fun q => q 1 = a 0 * q 0 - a 1)).card) →
      (Q.card : ℝ) < η * (A.card : ℝ) ^ 2

lemma four_lines_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

lemma r2_ext {p q : ℝ²} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma lineMap_coord (a b : ℝ²) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap a b r) i = r * (b i - a i) + a i := by
  rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
  simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]

lemma vertical_line_mem_iff {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hvert : ∀ p ∈ L, ∀ q ∈ L, p 0 = q 0) {x0 : ℝ}
    (hx0 : ∃ a ∈ L, a 0 = x0) :
    ∀ p : ℝ², p ∈ L ↔ p 0 = x0 := by
  obtain ⟨⟨a, _, b, _, hab, hLab⟩, _⟩ := hL
  obtain ⟨c, hcL, hc0⟩ := hx0
  have haL : a ∈ L := hLab ▸ left_mem_affineSpan_pair ℝ a b
  have hbL : b ∈ L := hLab ▸ right_mem_affineSpan_pair ℝ a b
  have ha0 : a 0 = x0 := (hvert a haL c hcL).trans hc0
  have hb0 : b 0 = x0 := (hvert b hbL c hcL).trans hc0
  have h1ne : b 1 - a 1 ≠ 0 := by
    intro hzero
    apply hab
    apply r2_ext
    · rw [ha0, hb0]
    · linarith
  intro p
  constructor
  · intro hpL
    exact (hvert p hpL c hcL).trans hc0
  · intro hp0
    rw [← hLab, mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨(p 1 - a 1) / (b 1 - a 1), ?_⟩
    apply r2_ext
    · rw [lineMap_coord, ha0, hb0, hp0]
      ring
    · rw [lineMap_coord]
      field_simp [h1ne]
      ring

/-- Vertical four-point lines have pairwise distinct `x`-coordinates in `S.image (· 0)`,
so there are at most `S.card` vertical four-point lines. -/
lemma vertical_four_lines_card_le (S : Finset ℝ²) :
    (((four_lines_finite S).toFinset).filter
      (fun L => ∀ p ∈ L, ∀ q ∈ L, p 0 = q 0)).card ≤ S.card := by
  let LV := (four_lines_finite S).toFinset
  let Vlines := LV.filter (fun L => ∀ p ∈ L, ∀ q ∈ L, p 0 = q 0)
  have hex : ∀ L ∈ Vlines, ∃ x ∈ S.image (fun p => p 0), ∀ p ∈ L, p 0 = x := by
    intro L hL
    obtain ⟨hLV, hvert⟩ := Finset.mem_filter.mp hL
    have hL4 : L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      (four_lines_finite S).mem_toFinset.mp hLV
    obtain ⟨⟨a, haS, b, _, _, hLab⟩, _⟩ := hL4
    have haL : a ∈ L := hLab ▸ left_mem_affineSpan_pair ℝ a b
    refine ⟨a 0, Finset.mem_image_of_mem _ haS, fun p hp => hvert p hp a haL⟩
  let xcoord : AffineSubspace ℝ ℝ² → ℝ := fun L =>
    if h : L ∈ Vlines then Classical.choose (hex L h) else 0
  have hxcoord_mem : ∀ L ∈ Vlines, xcoord L ∈ S.image (fun p => p 0) := by
    intro L hL
    simp only [xcoord, dif_pos hL]
    exact (Classical.choose_spec (hex L hL)).1
  have hxcoord_eq : ∀ L ∈ Vlines, ∀ p ∈ L, p 0 = xcoord L := by
    intro L hL
    simp only [xcoord, dif_pos hL]
    exact (Classical.choose_spec (hex L hL)).2
  have hinj : Set.InjOn xcoord (Vlines : Set (AffineSubspace ℝ ℝ²)) := by
    intro L1 hL1 L2 hL2 heq
    have h1V : L1 ∈ Vlines := hL1
    have h2V : L2 ∈ Vlines := hL2
    obtain ⟨hL1V, hvert1⟩ := Finset.mem_filter.mp h1V
    obtain ⟨hL2V, hvert2⟩ := Finset.mem_filter.mp h2V
    have hL1_4 : L1 ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      (four_lines_finite S).mem_toFinset.mp hL1V
    have hL2_4 : L2 ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      (four_lines_finite S).mem_toFinset.mp hL2V
    have ⟨⟨a1, _, b1, _, _, hL1ab⟩, _⟩ := hL1_4
    have ⟨⟨a2, _, b2, _, _, hL2ab⟩, _⟩ := hL2_4
    have ha1 : a1 ∈ L1 := hL1ab ▸ left_mem_affineSpan_pair ℝ a1 b1
    have ha2 : a2 ∈ L2 := hL2ab ▸ left_mem_affineSpan_pair ℝ a2 b2
    have hiff1 := vertical_line_mem_iff hL1_4 hvert1 ⟨a1, ha1, hxcoord_eq L1 h1V a1 ha1⟩
    have hiff2 := vertical_line_mem_iff hL2_4 hvert2 ⟨a2, ha2, hxcoord_eq L2 h2V a2 ha2⟩
    ext p
    rw [hiff1, hiff2, heq]
  have hsub : Vlines.image xcoord ⊆ S.image (fun p => p 0) := by
    intro x hx
    obtain ⟨L, hLV, rfl⟩ := Finset.mem_image.mp hx
    exact hxcoord_mem L hLV
  calc
    Vlines.card = (Vlines.image xcoord).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (S.image (fun p => p 0)).card := Finset.card_le_card hsub
    _ ≤ S.card := Finset.card_image_le

/-- Every non-vertical four-point line admits a unique dual point `q = (m, c) ∈ ℝ²`
representing the line via the dual incidence equation `q 1 = p 0 * q 0 - p 1`. -/
lemma nonvertical_dual_point_exists_unique {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hnv : ¬ ∀ p ∈ L, ∀ q ∈ L, p 0 = q 0) :
    ∃! q : ℝ², ∀ p : ℝ², p ∈ L ↔ q 1 = p 0 * q 0 - p 1 := by
  push Not at hnv
  obtain ⟨a, haL, b, hbL, hab0⟩ := hnv
  have hab : a ≠ b := fun h => hab0 (congrArg (fun x : ℝ² => x 0) h)
  have hLab : line[ℝ, a, b] = L := line_through hL haL hbL hab
  have hdx : b 0 - a 0 ≠ 0 := sub_ne_zero.mpr hab0.symm
  let m : ℝ := (b 1 - a 1) / (b 0 - a 0)
  let c : ℝ := a 0 * m - a 1
  let q : ℝ² := WithLp.toLp 2 ![m, c]
  have hq0 : q 0 = m := rfl
  have hq1 : q 1 = c := rfl
  refine ⟨q, ?_, ?_⟩
  · intro p
    rw [hq0, hq1]
    constructor
    · intro hpL
      rw [← hLab, mem_affineSpan_pair_iff_exists_lineMap_eq] at hpL
      obtain ⟨r, rfl⟩ := hpL
      rw [lineMap_coord, lineMap_coord]
      dsimp only [c, m]
      field_simp [hdx]
      ring
    · intro heq
      rw [← hLab, mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨(p 0 - a 0) / (b 0 - a 0), ?_⟩
      apply r2_ext
      · rw [lineMap_coord]
        field_simp [hdx]
        ring
      · rw [lineMap_coord]
        have hp1 : p 1 = p 0 * m - c := by linarith
        rw [hp1]
        dsimp only [c, m]
        field_simp [hdx]
        ring
  · intro q' hq'
    let p0 : ℝ² := WithLp.toLp 2 ![(0 : ℝ), -q 1]
    have hp0L : p0 ∈ L := by
      rw [← hLab, mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨(0 - a 0) / (b 0 - a 0), ?_⟩
      apply r2_ext
      · rw [lineMap_coord]
        change (0 - a 0) / (b 0 - a 0) * (b 0 - a 0) + a 0 = 0
        field_simp [hdx]
        ring
      · rw [lineMap_coord]
        change (0 - a 0) / (b 0 - a 0) * (b 1 - a 1) + a 1 = -q 1
        rw [hq1]
        dsimp only [c, m]
        field_simp [hdx]
        ring
    let p1 : ℝ² := WithLp.toLp 2 ![(1 : ℝ), q 0 - q 1]
    have hp1L : p1 ∈ L := by
      rw [← hLab, mem_affineSpan_pair_iff_exists_lineMap_eq]
      refine ⟨(1 - a 0) / (b 0 - a 0), ?_⟩
      apply r2_ext
      · rw [lineMap_coord]
        change (1 - a 0) / (b 0 - a 0) * (b 0 - a 0) + a 0 = 1
        field_simp [hdx]
        ring
      · rw [lineMap_coord]
        change (1 - a 0) / (b 0 - a 0) * (b 1 - a 1) + a 1 = q 0 - q 1
        rw [hq0, hq1]
        dsimp only [c, m]
        field_simp [hdx]
        ring
    have heq0 : q' 1 = p0 0 * q' 0 - p0 1 := (hq' p0).mp hp0L
    have heq1 : q' 1 = p1 0 * q' 0 - p1 1 := (hq' p1).mp hp1L
    have hp00 : p0 0 = 0 := rfl
    have hp01 : p0 1 = -q 1 := rfl
    have hp10 : p1 0 = 1 := rfl
    have hp11 : p1 1 = q 0 - q 1 := rfl
    rw [hp00, hp01] at heq0
    rw [hp10, hp11] at heq1
    apply r2_ext <;> linarith

/-- Under `NonCollinearFor 5 S`, no point `q ∈ ℝ²` lies on five dual lines from `S`. -/
lemma dual_concurrency_le_four {S : Finset ℝ²} (hnc : NonCollinearFor 5 (S : Set ℝ²))
    (q : ℝ²) : (S.filter (fun p => q 1 = p 0 * q 0 - p 1)).card ≤ 4 := by
  let p0 : ℝ² := WithLp.toLp 2 ![(0 : ℝ), -q 1]
  let p1 : ℝ² := WithLp.toLp 2 ![(1 : ℝ), q 0 - q 1]
  have hcol : Collinear ℝ ((S.filter (fun p => q 1 = p 0 * q 0 - p 1) : Finset ℝ²) : Set ℝ²) := by
    have hLcol : Collinear ℝ (line[ℝ, p0, p1] : Set ℝ²) := by
      rw [collinear_iff_of_mem (left_mem_affineSpan_pair ℝ p0 p1)]
      refine ⟨p1 -ᵥ p0, fun x hx => ?_⟩
      obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hx
      exact ⟨r, by rw [← hr, AffineMap.lineMap_apply]⟩
    apply hLcol.subset
    intro p hp
    have hp' : q 1 = p 0 * q 0 - p 1 := (Finset.mem_filter.mp hp).2
    rw [SetLike.mem_coe, mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨p 0, ?_⟩
    apply r2_ext
    · rw [lineMap_coord]
      change p 0 * (1 - 0) + 0 = p 0
      ring
    · rw [lineMap_coord]
      change p 0 * ((q 0 - q 1) - (-q 1)) + (-q 1) = p 1
      linarith
  by_contra hgt
  push Not at hgt
  obtain ⟨W, hWsub, hW5⟩ := Finset.exists_subset_card_eq
    (by omega : 5 ≤ (S.filter (fun p => q 1 = p 0 * q 0 - p 1)).card)
  have hWS : (W : Set ℝ²) ⊆ (S : Set ℝ²) :=
    Finset.coe_subset.mpr (hWsub.trans (Finset.filter_subset _ S))
  exact hnc (W : Set ℝ²) hWS W.finite_toSet (by rw [Set.ncard_coe_finset]; exact hW5)
    (hcol.subset (Finset.coe_subset.mpr hWsub))

/-- Exact point-line duality bijection: mapping every non-vertical four-point line of `S`
to its unique dual point produces a finite set `Q` of 4-fold concurrency points with
`|linesWithPointsFor 4 S| ≤ |Q| + |S|` and no 5 dual lines of `S` concurrent. -/
lemma duality_four_fold_concurrency {S : Finset ℝ²} (hnc : NonCollinearFor 5 (S : Set ℝ²)) :
    ∃ Q : Finset ℝ²,
      (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤ Q.card + S.card ∧
      (∀ q : ℝ², (S.filter (fun p => q 1 = p 0 * q 0 - p 1)).card ≤ 4) ∧
      (∀ q ∈ Q, (S.filter (fun p => q 1 = p 0 * q 0 - p 1)).card = 4) := by
  let LV := (four_lines_finite S).toFinset
  let Vlines := LV.filter (fun L => ∀ p ∈ L, ∀ q ∈ L, p 0 = q 0)
  let NVlines := LV.filter (fun L => ¬ ∀ p ∈ L, ∀ q ∈ L, p 0 = q 0)
  have hsplit : LV.card = Vlines.card + NVlines.card := by
    have hdisj : Disjoint Vlines NVlines := by
      rw [Finset.disjoint_left]
      intro L h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion : Vlines ∪ NVlines = LV := by
      ext L
      simp only [Vlines, NVlines, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hnv_ex : ∀ L ∈ NVlines, ∃ q : ℝ², ∀ p : ℝ², p ∈ L ↔ q 1 = p 0 * q 0 - p 1 := by
    intro L hL
    obtain ⟨hLV, hnv⟩ := Finset.mem_filter.mp hL
    have hL4 : L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      (four_lines_finite S).mem_toFinset.mp hLV
    exact (nonvertical_dual_point_exists_unique hL4 hnv).exists
  let dualPt : AffineSubspace ℝ ℝ² → ℝ² := fun L =>
    if h : L ∈ NVlines then Classical.choose (hnv_ex L h) else 0
  have hdual_spec : ∀ L ∈ NVlines, ∀ p : ℝ², p ∈ L ↔ (dualPt L) 1 = p 0 * (dualPt L) 0 - p 1 := by
    intro L hL
    simp only [dualPt, dif_pos hL]
    exact Classical.choose_spec (hnv_ex L hL)
  have hinj : Set.InjOn dualPt (NVlines : Set (AffineSubspace ℝ ℝ²)) := by
    intro L1 hL1 L2 hL2 heq
    ext p
    rw [hdual_spec L1 hL1 p, hdual_spec L2 hL2 p, heq]
  let Q : Finset ℝ² := NVlines.image dualPt
  have hQcard : Q.card = NVlines.card := Finset.card_image_of_injOn hinj
  have hVcard : Vlines.card ≤ S.card := vertical_four_lines_card_le S
  have hLV_ncard : (linesWithPointsFor 4 (S : Set ℝ²)).ncard = LV.card :=
    Set.ncard_eq_toFinset_card _ (four_lines_finite S)
  refine ⟨Q, ?_, dual_concurrency_le_four hnc, ?_⟩
  · omega
  · intro q hq
    obtain ⟨L, hLNV, rfl⟩ := Finset.mem_image.mp hq
    have hL4 : L ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
      (four_lines_finite S).mem_toFinset.mp (Finset.mem_filter.mp hLNV).1
    have hflt : S.filter (fun p => (dualPt L) 1 = p 0 * (dualPt L) 0 - p 1) =
        S.filter (fun p => p ∈ L) := by
      ext p
      simp only [Finset.mem_filter]
      exact and_congr_right fun _ => (hdual_spec L hLNV p).symm
    rw [hflt]
    exact four_points hL4

lemma configuration_bound (h1 : H1) (h2 : H2) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) ≤ ε * (S.card : ℝ) ^ 2 := by
  obtain ⟨η, hη, N1, hcore⟩ := h1 (ε / 2) (half_pos hε)
  obtain ⟨N2, hsparse⟩ := h2 η hη
  obtain ⟨K1, hK1⟩ := exists_nat_gt ((N2 : ℝ) / η)
  obtain ⟨K2, hK2⟩ := exists_nat_gt (2 / ε)
  refine ⟨max N1 (max K1 K2), ?_⟩
  intro S hS_card hS_nc
  by_contra! hlarge
  obtain ⟨Q, hQsum, hQle4, hQeq4⟩ := duality_four_fold_concurrency hS_nc
  have hN1_le : N1 ≤ S.card := (le_max_left _ _).trans hS_card
  have hK1_le : K1 ≤ S.card :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hS_card
  have hK2_le : K2 ≤ S.card :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hS_card
  have hS_ge_vert : (S.card : ℝ) ≤ (ε / 2) * (S.card : ℝ) ^ 2 := by
    have h2ε : 2 / ε < (K2 : ℝ) := hK2
    have hKS : (K2 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hK2_le
    have h2S : 2 < ε * (S.card : ℝ) := by
      have hdiv : 2 / ε < (S.card : ℝ) := h2ε.trans_le hKS
      linarith [(div_lt_iff₀ hε).mp hdiv]
    have hS0 : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hQsum_real : ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) ≤
      (Q.card : ℝ) + (S.card : ℝ) := by exact_mod_cast hQsum
  have hQdense : (ε / 2) * (S.card : ℝ) ^ 2 ≤ (Q.card : ℝ) := by linarith
  obtain ⟨A', Q', hA'S, _, hA'size, hQ'dense, hQ'eq4, hA'deg⟩ :=
    hcore S Q hN1_le hQle4 hQeq4 hQdense
  have hN2_le_A' : N2 ≤ A'.card := by
    have hdiv : (N2 : ℝ) / η < (K1 : ℝ) := hK1
    have hKS : (K1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hK1_le
    have hN2_lt : (N2 : ℝ) < (S.card : ℝ) * η := (div_lt_iff₀ hη).mp (hdiv.trans_le hKS)
    have hN2_real : (N2 : ℝ) ≤ (A'.card : ℝ) := by linarith
    exact_mod_cast hN2_real
  have hA'le4 : ∀ q : ℝ², (A'.filter (fun a => q 1 = a 0 * q 0 - a 1)).card ≤ 4 := by
    intro q
    exact (Finset.card_le_card (Finset.filter_subset_filter _ hA'S)).trans (hQle4 q)
  have hlt := hsparse A' Q' hN2_le_A' hA'le4 hQ'eq4 hA'deg
  linarith

theorem main : H1 → H2 → type_of% @Erdos101.erdos_101 := by
  intro h1 h2
  apply IsLittleO.of_bound
  intro ε hε
  obtain ⟨N, hbound⟩ := configuration_bound h1 h2 ε hε
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  have hmax : Erdos101.numLinesWithFourPointMax n ≤ ⌊ε * (n : ℝ) ^ 2⌋₊ := by
    apply csSup_le'
    rintro b ⟨S, hcard, hfin, hS, rfl⟩
    let T := hfin.toFinset
    have he : (T : Set ℝ²) = S := hfin.coe_toFinset
    have hTcard : T.card = n := (Set.ncard_eq_toFinset_card S hfin).symm.trans hcard
    apply Nat.le_floor
    have h := hbound T (hTcard ▸ hn) (he ▸ hS)
    simpa only [he, hTcard] using h
  exact (Nat.cast_le.mpr hmax).trans (Nat.floor_le (mul_nonneg hε.le (sq_nonneg _)))

end OMA.R_Erdos101_erdos_101_R6
