import FormalConjectures.ErdosProblems.«101»

/-!
# Focal-triangle three-web sparsity reduction for four-point lines

This reduction of Erdős Problem 101 combines minimum-degree core extraction with planar
three-web geometry around a focal triangle, independent of algebraic curves, distance ratios,
anchor sets, and 4-partite rainbow partitions.

First, minimum-cardinality core extraction trims any dense configuration with `δ n²`
four-point lines down to a linear-sized subconfiguration `V` in which every point lies on
linearly many four-point lines of `V`.

The first hypothesis `H1` extracts a non-collinear focal triangle `(q1, q2, q3)` in `V`
together with a linear-sized subset `W ⊆ V` lying strictly off all three side lines of the
triangle, such that every point `p ∈ W` is joined to each of `q1`, `q2`, and `q3` by a
four-point line of `V`. This extraction is unconditionally accessible by triple-counting over
`V × V × V`, since each `p ∈ V` has linearly many neighbors along four-point lines and
`NonCollinearFor 5 V` caps each side line at four points of `V`.

Unconditionally, avoiding all three side lines of a non-collinear focal triangle forces
`q1, q2, q3 ∉ W`, makes the three focal pencils of four-point rays through `W` pairwise
disjoint, and yields planar three-web transversality: any two focal rays uniquely determine
`p ∈ W`. Since each focal ray holds at most three points of `W`, fiberwise counting pinches
every focal pencil from below by `|W| / 3` and from above by `(|V| - 1) / 3`. The second
hypothesis `H2` asserts that no such regularized focal-triangle three-web configuration with
linear focal pencils and linear four-point-line degree on `W` can support a linear-sized
web set `W`.
-/

namespace OMA.R_Erdos101_erdos_101_R5

open EuclideanGeometry Filter Asymptotics
open scoped Classical Finset

/-- Focal-triangle three-web extraction: in any sufficiently large point set without five
collinear points where every point lies on linearly many four-point lines, there exist three
non-collinear focal vertices `q1, q2, q3 ∈ V` and a linear-sized subset `W ⊆ V` off all three
side lines whose points are joined to each focal vertex by a four-point line of `V`. -/
def H1 : Prop :=
  ∀ τ : ℝ, 0 < τ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ V : Finset ℝ², N ≤ V.card → NonCollinearFor 5 (V : Set ℝ²) →
      (∀ p ∈ V, ∃ A : Finset (AffineSubspace ℝ ℝ²), τ * (V.card : ℝ) ≤ A.card ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
      ∃ q1 q2 q3 : ℝ², q1 ∈ V ∧ q2 ∈ V ∧ q3 ∈ V ∧
        ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²) ∧
        ∃ W : Finset ℝ², W ⊆ V ∧ η * (V.card : ℝ) ≤ W.card ∧
          ∀ p ∈ W, p ∉ line[ℝ, q1, q2] ∧ p ∉ line[ℝ, q2, q3] ∧ p ∉ line[ℝ, q3, q1] ∧
            line[ℝ, q1, p] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
            line[ℝ, q2, p] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
            line[ℝ, q3, p] ∈ linesWithPointsFor 4 (V : Set ℝ²)

/-- Regularized focal-triangle three-web sparsity: no sufficiently large point set without
five collinear points admits a non-collinear focal triangle `(q1, q2, q3)` and a linear-sized
subset `W ⊆ V` off all three sides whose three focal pencils of four-point rays are pairwise
disjoint and linear-sized while every point of `W` retains linear four-point-line degree. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ,
    ∀ V W : Finset ℝ², N ≤ V.card → W ⊆ V → NonCollinearFor 5 (V : Set ℝ²) →
      ∀ q1 q2 q3 : ℝ², q1 ∈ V → q2 ∈ V → q3 ∈ V →
        ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²) →
        (∀ p ∈ W, p ∉ line[ℝ, q1, q2] ∧ p ∉ line[ℝ, q2, q3] ∧ p ∉ line[ℝ, q3, q1] ∧
          line[ℝ, q1, p] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
          line[ℝ, q2, p] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
          line[ℝ, q3, p] ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
        Disjoint (W.image (fun p => line[ℝ, q1, p])) (W.image (fun p => line[ℝ, q2, p])) →
        Disjoint (W.image (fun p => line[ℝ, q2, p])) (W.image (fun p => line[ℝ, q3, p])) →
        Disjoint (W.image (fun p => line[ℝ, q3, p])) (W.image (fun p => line[ℝ, q1, p])) →
        η * (V.card : ℝ) ≤ (W.image (fun p => line[ℝ, q1, p])).card →
        η * (V.card : ℝ) ≤ (W.image (fun p => line[ℝ, q2, p])).card →
        η * (V.card : ℝ) ≤ (W.image (fun p => line[ℝ, q3, p])).card →
        (∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * (V.card : ℝ) ≤ A.card ∧
          ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (V : Set ℝ²)) →
        (W.card : ℝ) < η * (V.card : ℝ)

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

lemma line_mem_four_of_subset {V S : Finset ℝ²} (hVS : V ⊆ S)
    {L : AffineSubspace ℝ ℝ²} (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hsub : S.filter (fun p => p ∈ L) ⊆ V) :
    L ∈ linesWithPointsFor 4 (V : Set ℝ²) := by
  have hcardS : (S.filter (fun p => p ∈ L)).card = 4 := four_points hL
  have hflt : V.filter (fun p => p ∈ L) = S.filter (fun p => p ∈ L) := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hpV, hpL⟩
      exact ⟨hVS hpV, hpL⟩
    · rintro ⟨hpS, hpL⟩
      exact ⟨hsub (Finset.mem_filter.mpr ⟨hpS, hpL⟩), hpL⟩
  have hgt : 1 < (S.filter (fun p => p ∈ L)).card := by omega
  obtain ⟨p, hp, q, hq, hne⟩ := Finset.one_lt_card.mp hgt
  have hpV : p ∈ V := hsub hp
  have hqV : q ∈ V := hsub hq
  have hpL : p ∈ L := (Finset.mem_filter.mp hp).2
  have hqL : q ∈ L := (Finset.mem_filter.mp hq).2
  refine ⟨⟨p, hpV, q, hqV, hne, line_through hL hpL hqL hne⟩, ?_⟩
  have he : ((V.filter (fun r => r ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ V := by
    ext r
    simp [and_comm]
  rw [← he, Set.ncard_coe_finset, hflt, hcardS]

/-- Distinct four-point lines through a point `p ∈ S` partition triples among `S \ {p}`. -/
lemma pencil_bound {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    {p : ℝ²} (hp : p ∈ S) :
    3 * (A.filter (fun L => p ∈ L)).card ≤ S.card - 1 := by
  let pencil := A.filter (fun L => p ∈ L)
  let others := fun L : AffineSubspace ℝ ℝ² => (S.filter (fun q => q ∈ L)).erase p
  have hdisj : (pencil : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint others := by
    intro L hL M hM hne
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
    obtain ⟨hMA, hpM⟩ := Finset.mem_filter.mp hM
    apply Finset.disjoint_left.mpr
    intro q hqL hqM
    obtain ⟨hqp, hqL'⟩ := Finset.mem_erase.mp hqL
    have hqM' := (Finset.mem_erase.mp hqM).2
    exact hne ((line_through (hA L hLA) hpL (Finset.mem_filter.mp hqL').2 hqp.symm).symm.trans
      (line_through (hA M hMA) hpM (Finset.mem_filter.mp hqM').2 hqp.symm))
  have hcard (L) (hL : L ∈ pencil) : (others L).card = 3 := by
    obtain ⟨hLA, hpL⟩ := Finset.mem_filter.mp hL
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hp, hpL⟩), four_points (hA L hLA)]
  have hsub : pencil.biUnion others ⊆ S.erase p := by
    intro q hq
    obtain ⟨L, _, hq⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hq
    exact Finset.mem_erase.mpr ⟨hne, (Finset.mem_filter.mp hmem).1⟩
  calc
    3 * pencil.card = ∑ L ∈ pencil, (others L).card := by
      simp [Finset.sum_congr rfl hcard, mul_comm]
    _ = (pencil.biUnion others).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (S.erase p).card := Finset.card_le_card hsub
    _ = S.card - 1 := Finset.card_erase_of_mem hp

/-- Counting ordered pairs on four-point lines yields `12 |A| ≤ |S| (|S| - 1)`. -/
lemma pair_bound {S : Finset ℝ²} {A : Finset (AffineSubspace ℝ ℝ²)}
    (hA : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    12 * A.card ≤ S.card * (S.card - 1) := by
  have hcount : (∑ L ∈ A, (S.filter (fun p => p ∈ L)).card) =
      ∑ p ∈ S, (A.filter (fun L => p ∈ L)).card :=
    Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun L p => p ∈ L)
  have hs : (∑ L ∈ A, (S.filter (fun p => p ∈ L)).card) = A.card * 4 := by
    simp [Finset.sum_congr rfl (fun L hL => four_points (hA L hL))]
  calc
    12 * A.card = 3 * (A.card * 4) := by omega
    _ = 3 * ∑ p ∈ S, (A.filter (fun L => p ∈ L)).card := by rw [← hcount, hs]
    _ = ∑ p ∈ S, 3 * (A.filter (fun L => p ∈ L)).card := Finset.mul_sum ..
    _ ≤ ∑ _p ∈ S, (S.card - 1) := Finset.sum_le_sum fun p hp => pencil_bound hA hp
    _ = S.card * (S.card - 1) := by simp

/-- Minimum-cardinality core extraction: any point set `S` with at least `δ |S|²`
four-point lines contains a linear-sized core `V ⊆ S` (`6 δ |S|² ≤ |V|²`) in which
every point is incident to at least `(δ / 2) |V|` four-point lines of `V`. -/
lemma min_degree_core {S : Finset ℝ²} {δ : ℝ} (hδ : 0 < δ)
    (hdense : δ * (S.card : ℝ) ^ 2 ≤ ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ)) :
    ∃ V ⊆ S, 6 * δ * (S.card : ℝ) ^ 2 ≤ (V.card : ℝ) ^ 2 ∧
      ∀ p ∈ V, ∃ A : Finset (AffineSubspace ℝ ℝ²), (δ / 2) * (V.card : ℝ) ≤ A.card ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (V : Set ℝ²) := by
  let valid := (Finset.powerset S).filter (fun V : Finset ℝ² =>
    (δ / 2) * (S.card : ℝ) ^ 2 + (V.card : ℝ) * ((δ / 2) * (S.card : ℝ)) ≤
      ((linesWithPointsFor 4 (V : Set ℝ²)).ncard : ℝ))
  have hSmem : S ∈ valid := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, ?_⟩
    have hEq : (δ / 2) * (S.card : ℝ) ^ 2 + (S.card : ℝ) * ((δ / 2) * (S.card : ℝ)) =
        δ * (S.card : ℝ) ^ 2 := by ring
    linarith
  obtain ⟨V, hVmem, hVmin⟩ := Finset.exists_min_image valid Finset.card ⟨S, hSmem⟩
  obtain ⟨hVS_pow, hVfeas⟩ := Finset.mem_filter.mp hVmem
  have hVS : V ⊆ S := Finset.mem_powerset.mp hVS_pow
  let LV := (four_lines_finite V).toFinset
  have hLV_mem : ∀ L ∈ LV, L ∈ linesWithPointsFor 4 (V : Set ℝ²) :=
    fun _ hL => (four_lines_finite V).mem_toFinset.mp hL
  have hLV_card : ((linesWithPointsFor 4 (V : Set ℝ²)).ncard : ℝ) = (LV.card : ℝ) := by
    exact_mod_cast Set.ncard_eq_toFinset_card _ (four_lines_finite V)
  refine ⟨V, hVS, ?_, ?_⟩
  · have hpair : 12 * LV.card ≤ V.card * (V.card - 1) := pair_bound hLV_mem
    have hpair_sq : 12 * LV.card ≤ V.card * V.card :=
      hpair.trans (Nat.mul_le_mul_left V.card (Nat.sub_le V.card 1))
    have hpair_real : 12 * (LV.card : ℝ) ≤ (V.card : ℝ) ^ 2 := by
      have hcast : (12 * LV.card : ℝ) ≤ (V.card * V.card : ℝ) := by exact_mod_cast hpair_sq
      nlinarith
    have hterm_nonneg : 0 ≤ (V.card : ℝ) * ((δ / 2) * (S.card : ℝ)) := by positivity
    rw [hLV_card] at hVfeas
    nlinarith
  · intro p hp
    let W := V.erase p
    have hWV : W ⊆ V := Finset.erase_subset p V
    have hWS : W ⊆ S := hWV.trans hVS
    have hWcard : W.card + 1 = V.card := Finset.card_erase_add_one hp
    have hWnot : W ∉ valid := by
      intro hWmem
      have hle := hVmin W hWmem
      omega
    have hWlt : ((linesWithPointsFor 4 (W : Set ℝ²)).ncard : ℝ) <
        (δ / 2) * (S.card : ℝ) ^ 2 + (W.card : ℝ) * ((δ / 2) * (S.card : ℝ)) :=
      lt_of_not_ge fun hge => hWnot (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hWS, hge⟩)
    let LW := (four_lines_finite W).toFinset
    have hLW_card : ((linesWithPointsFor 4 (W : Set ℝ²)).ncard : ℝ) = (LW.card : ℝ) := by
      exact_mod_cast Set.ncard_eq_toFinset_card _ (four_lines_finite W)
    let Ap := LV.filter (fun L => p ∈ L)
    let Anp := LV.filter (fun L => p ∉ L)
    have hsub : Anp ⊆ LW := by
      intro L hL
      obtain ⟨hLV, hpL⟩ := Finset.mem_filter.mp hL
      apply (four_lines_finite W).mem_toFinset.mpr
      apply line_mem_four_of_subset hWV (hLV_mem L hLV)
      intro q hq
      obtain ⟨hqV, hqL⟩ := Finset.mem_filter.mp hq
      refine Finset.mem_erase.mpr ⟨?_, hqV⟩
      rintro rfl
      exact hpL hqL
    have hsplit : LV.card = Ap.card + Anp.card := by
      have hdisj : Disjoint Ap Anp := by
        rw [Finset.disjoint_left]
        intro L hL1 hL2
        exact (Finset.mem_filter.mp hL2).2 (Finset.mem_filter.mp hL1).2
      have hunion : Ap ∪ Anp = LV := by
        ext L
        simp only [Ap, Anp, Finset.mem_union, Finset.mem_filter]
        tauto
      rw [← hunion, Finset.card_union_of_disjoint hdisj]
    have hAnp_le : Anp.card ≤ LW.card := Finset.card_le_card hsub
    have hLV_le : (LV.card : ℝ) ≤ (Ap.card : ℝ) + (LW.card : ℝ) := by
      exact_mod_cast (show LV.card ≤ Ap.card + LW.card by omega)
    have hWcard_real : (W.card : ℝ) + 1 = (V.card : ℝ) := by exact_mod_cast hWcard
    have hV_le_S : (V.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_le_card hVS
    rw [hLV_card] at hVfeas
    rw [hLW_card] at hWlt
    refine ⟨Ap, ?_, ?_⟩
    · nlinarith
    · intro L hL
      obtain ⟨hLV, hpL⟩ := Finset.mem_filter.mp hL
      exact ⟨hpL, hLV_mem L hLV⟩

/-- Non-collinear focal vertices are pairwise distinct. -/
lemma focal_vertices_pairwise_ne {q1 q2 q3 : ℝ²}
    (hnc : ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²)) :
    q1 ≠ q2 ∧ q2 ≠ q3 ∧ q3 ≠ q1 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    apply hnc
    have hset : ({q1, q1, q3} : Set ℝ²) = {q1, q3} := by
      ext x
      simp
    rw [hset]
    exact collinear_pair ℝ q1 q3
  · rintro rfl
    apply hnc
    have hset : ({q1, q2, q2} : Set ℝ²) = {q1, q2} := by
      ext x
      simp
    rw [hset]
    exact collinear_pair ℝ q1 q2
  · rintro rfl
    apply hnc
    have hset : ({q3, q2, q3} : Set ℝ²) = {q3, q2} := by
      ext x
      simp [or_comm]
    rw [hset]
    exact collinear_pair ℝ q3 q2

/-- A point off all three side lines of a focal triangle is distinct from all
three focal vertices. -/
lemma focal_vertex_ne_of_not_mem_side {q1 q2 q3 p : ℝ²}
    (h12 : p ∉ line[ℝ, q1, q2]) (h23 : p ∉ line[ℝ, q2, q3]) (h31 : p ∉ line[ℝ, q3, q1]) :
    p ≠ q1 ∧ p ≠ q2 ∧ p ≠ q3 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    exact h12 (left_mem_affineSpan_pair ℝ p q2)
  · rintro rfl
    exact h12 (right_mem_affineSpan_pair ℝ q1 p)
  · rintro rfl
    exact h23 (right_mem_affineSpan_pair ℝ q2 p)

/-- Two focal rays from distinct vertices `q1 ≠ q2` to a point `p ∉ line[ℝ, q1, q2]`
are distinct. -/
lemma focal_ray_ne_of_not_mem_side {q1 q2 p : ℝ²} (hq : q1 ≠ q2)
    (hp : p ∉ line[ℝ, q1, q2]) :
    line[ℝ, q1, p] ≠ line[ℝ, q2, p] := by
  intro heq
  have hq1 : q1 ∈ line[ℝ, q1, p] := left_mem_affineSpan_pair ℝ q1 p
  have hq2 : q2 ∈ line[ℝ, q1, p] := heq ▸ left_mem_affineSpan_pair ℝ q2 p
  have hline : line[ℝ, q1, q2] = line[ℝ, q1, p] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hq1 hq2 hq
  exact hp (hline ▸ right_mem_affineSpan_pair ℝ q1 p)

/-- The three focal rays from a non-collinear focal triangle to any point off
all three sides are pairwise distinct. -/
lemma focal_rays_pairwise_ne {q1 q2 q3 p : ℝ²}
    (hnc : ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²))
    (h12 : p ∉ line[ℝ, q1, q2]) (h23 : p ∉ line[ℝ, q2, q3]) (h31 : p ∉ line[ℝ, q3, q1]) :
    line[ℝ, q1, p] ≠ line[ℝ, q2, p] ∧
      line[ℝ, q2, p] ≠ line[ℝ, q3, p] ∧
      line[ℝ, q3, p] ≠ line[ℝ, q1, p] := by
  obtain ⟨hne12, hne23, hne31⟩ := focal_vertices_pairwise_ne hnc
  exact ⟨focal_ray_ne_of_not_mem_side hne12 h12,
    focal_ray_ne_of_not_mem_side hne23 h23,
    focal_ray_ne_of_not_mem_side hne31 h31⟩

/-- If every point of `W` avoids the side line `line[ℝ, q1, q2]` of two distinct
focal vertices `q1 ≠ q2`, then the focal pencils from `q1` and `q2` through `W`
are disjoint. -/
lemma focal_pencils_disjoint {W : Finset ℝ²} {q1 q2 : ℝ²} (hq : q1 ≠ q2)
    (hside : ∀ p ∈ W, p ∉ line[ℝ, q1, q2]) :
    Disjoint (W.image (fun p => line[ℝ, q1, p])) (W.image (fun p => line[ℝ, q2, p])) := by
  rw [Finset.disjoint_left]
  intro L hL1 hL2
  obtain ⟨p1, hp1W, rfl⟩ := Finset.mem_image.mp hL1
  obtain ⟨p2, _, hL2eq⟩ := Finset.mem_image.mp hL2
  have hq1 : q1 ∈ line[ℝ, q1, p1] := left_mem_affineSpan_pair ℝ q1 p1
  have hq2 : q2 ∈ line[ℝ, q1, p1] := hL2eq ▸ left_mem_affineSpan_pair ℝ q2 p2
  have hline : line[ℝ, q1, q2] = line[ℝ, q1, p1] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hq1 hq2 hq
  exact hside p1 hp1W (hline ▸ right_mem_affineSpan_pair ℝ q1 p1)

/-- Planar three-web transversality: any two distinct focal vertices `q1 ≠ q2`
whose side line avoids `W` assign injective pair coordinates
`p ↦ (line[ℝ, q1, p], line[ℝ, q2, p])` on `W`. -/
lemma focal_web_coord_inj {W : Finset ℝ²} {q1 q2 : ℝ²} (hq : q1 ≠ q2)
    (hside : ∀ p ∈ W, p ∉ line[ℝ, q1, q2]) :
    Set.InjOn (fun p : ℝ² => (line[ℝ, q1, p], line[ℝ, q2, p])) (W : Set ℝ²) := by
  intro p hp p' hp' hpair
  have h1 : line[ℝ, q1, p] = line[ℝ, q1, p'] := congrArg Prod.fst hpair
  have h2 : line[ℝ, q2, p] = line[ℝ, q2, p'] := congrArg Prod.snd hpair
  by_contra hne
  have hp1 : p ∈ line[ℝ, q1, p] := right_mem_affineSpan_pair ℝ q1 p
  have hp'1 : p' ∈ line[ℝ, q1, p] := h1 ▸ right_mem_affineSpan_pair ℝ q1 p'
  have hp2 : p ∈ line[ℝ, q2, p] := right_mem_affineSpan_pair ℝ q2 p
  have hp'2 : p' ∈ line[ℝ, q2, p] := h2 ▸ right_mem_affineSpan_pair ℝ q2 p'
  have hL1 : line[ℝ, p, p'] = line[ℝ, q1, p] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hp1 hp'1 hne
  have hL2 : line[ℝ, p, p'] = line[ℝ, q2, p] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hp2 hp'2 hne
  exact focal_ray_ne_of_not_mem_side hq (hside p hp) (hL1.symm.trans hL2)

/-- Coordinate product bound from three-web transversality: the size of `W` is
bounded above by the product of any two focal pencil sizes. -/
lemma focal_web_coord_card {W : Finset ℝ²} {q1 q2 : ℝ²} (hq : q1 ≠ q2)
    (hside : ∀ p ∈ W, p ∉ line[ℝ, q1, q2]) :
    W.card ≤ (W.image (fun p => line[ℝ, q1, p])).card *
      (W.image (fun p => line[ℝ, q2, p])).card := by
  let f : ℝ² → AffineSubspace ℝ ℝ² × AffineSubspace ℝ ℝ² :=
    fun p => (line[ℝ, q1, p], line[ℝ, q2, p])
  have hinj : Set.InjOn f (W : Set ℝ²) := focal_web_coord_inj hq hside
  have hsub : W.image f ⊆ (W.image (fun p => line[ℝ, q1, p])) ×ˢ
      (W.image (fun p => line[ℝ, q2, p])) := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
  calc
    W.card = (W.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((W.image (fun p => line[ℝ, q1, p])) ×ˢ
        (W.image (fun p => line[ℝ, q2, p]))).card := Finset.card_le_card hsub
    _ = (W.image (fun p => line[ℝ, q1, p])).card *
        (W.image (fun p => line[ℝ, q2, p])).card := Finset.card_product _ _

/-- Each four-point focal ray from a vertex `q ∈ V \ W` carries at most three
points of `W`, since `q` itself already occupies one of its four slots in `V`. -/
lemma focal_ray_cap_three {V W : Finset ℝ²} {q : ℝ²}
    (hWV : W ⊆ V) (hqV : q ∈ V) (hqW : q ∉ W)
    (hfour : ∀ p ∈ W, line[ℝ, q, p] ∈ linesWithPointsFor 4 (V : Set ℝ²))
    {L : AffineSubspace ℝ ℝ²} (hL : L ∈ W.image (fun p => line[ℝ, q, p])) :
    (W.filter (fun p => line[ℝ, q, p] = L)).card ≤ 3 := by
  obtain ⟨p0, hp0W, rfl⟩ := Finset.mem_image.mp hL
  have hLfour : line[ℝ, q, p0] ∈ linesWithPointsFor 4 (V : Set ℝ²) := hfour p0 hp0W
  have hqL : q ∈ line[ℝ, q, p0] := left_mem_affineSpan_pair ℝ q p0
  have hsub : W.filter (fun p => line[ℝ, q, p] = line[ℝ, q, p0]) ⊆
      (V.filter (fun r => r ∈ line[ℝ, q, p0])).erase q := by
    intro p hp
    obtain ⟨hpW, hpeq⟩ := Finset.mem_filter.mp hp
    have hpne : p ≠ q := fun he => hqW (he ▸ hpW)
    have hpL : p ∈ line[ℝ, q, p0] := hpeq ▸ right_mem_affineSpan_pair ℝ q p
    exact Finset.mem_erase.mpr ⟨hpne, Finset.mem_filter.mpr ⟨hWV hpW, hpL⟩⟩
  have hcard : ((V.filter (fun r => r ∈ line[ℝ, q, p0])).erase q).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hqV, hqL⟩), four_points hLfour]
  exact (Finset.card_le_card hsub).trans_eq hcard

/-- Fiberwise counting along the focal rays from `q ∈ V \ W` forces the focal
pencil to contain at least `|W| / 3` distinct four-point lines. -/
lemma focal_pencil_size_bound {V W : Finset ℝ²} {q : ℝ²}
    (hWV : W ⊆ V) (hqV : q ∈ V) (hqW : q ∉ W)
    (hfour : ∀ p ∈ W, line[ℝ, q, p] ∈ linesWithPointsFor 4 (V : Set ℝ²)) :
    W.card ≤ 3 * (W.image (fun p => line[ℝ, q, p])).card := by
  let f : ℝ² → AffineSubspace ℝ ℝ² := fun p => line[ℝ, q, p]
  let P := W.image f
  have hmaps : Set.MapsTo f (W : Set ℝ²) (P : Set (AffineSubspace ℝ ℝ²)) :=
    fun p hp => Finset.mem_image_of_mem f hp
  have hfib : W.card = ∑ L ∈ P, (W.filter (fun p => f p = L)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  calc
    W.card = ∑ L ∈ P, (W.filter (fun p => f p = L)).card := hfib
    _ ≤ ∑ _L ∈ P, 3 := Finset.sum_le_sum fun L hL =>
      focal_ray_cap_three hWV hqV hqW hfour hL
    _ = 3 * P.card := by simp [mul_comm]

/-- Distinct four-point rays from a focal vertex `q ∈ V` use disjoint triples
among `V \ {q}`, pinching each focal pencil from above by `(|V| - 1) / 3`. -/
lemma focal_pencil_upper_bound {V W : Finset ℝ²} {q : ℝ²}
    (hqV : q ∈ V)
    (hfour : ∀ p ∈ W, line[ℝ, q, p] ∈ linesWithPointsFor 4 (V : Set ℝ²)) :
    3 * (W.image (fun p => line[ℝ, q, p])).card ≤ V.card - 1 := by
  let P := W.image (fun p => line[ℝ, q, p])
  have hPfour : ∀ L ∈ P, L ∈ linesWithPointsFor 4 (V : Set ℝ²) := by
    intro L hL
    obtain ⟨p, hpW, rfl⟩ := Finset.mem_image.mp hL
    exact hfour p hpW
  have hPmem : P.filter (fun L => q ∈ L) = P := by
    rw [Finset.filter_eq_self]
    intro L hL
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hL
    exact left_mem_affineSpan_pair ℝ q p
  have hpencil := pencil_bound hPfour hqV
  rw [hPmem] at hpencil
  exact hpencil

lemma configuration_bound (h1 : H1) (h2 : H2) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ S : Finset ℝ², N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
      ((linesWithPointsFor 4 (S : Set ℝ²)).ncard : ℝ) ≤ ε * (S.card : ℝ) ^ 2 := by
  obtain ⟨η, hη, N1, htri⟩ := h1 (ε / 2) (half_pos hε)
  let η' : ℝ := min (η / 3) (ε / 2)
  have hη' : 0 < η' := lt_min (by positivity) (half_pos hε)
  obtain ⟨N2, hsparse⟩ := h2 η' hη'
  let M : ℕ := max N1 N2
  obtain ⟨K, hK⟩ := exists_nat_gt ((M : ℝ) ^ 2 / (6 * ε))
  refine ⟨max K 1, ?_⟩
  intro S hS_card hS_nc
  by_contra! hlarge
  obtain ⟨V, hVS, hVsize, hVdeg⟩ := min_degree_core hε hlarge.le
  have hK_le : K ≤ S.card := (le_max_left K 1).trans hS_card
  have h1_le : 1 ≤ S.card := (le_max_right K 1).trans hS_card
  have hM_le_V : M ≤ V.card := by
    have h6ε : 0 < 6 * ε := by positivity
    have hMK : (M : ℝ) ^ 2 < (K : ℝ) * (6 * ε) := (div_lt_iff₀ h6ε).mp hK
    have hKS : (K : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hK_le
    have h1S : (1 : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast h1_le
    have hS_sq : (S.card : ℝ) ≤ (S.card : ℝ) ^ 2 := by nlinarith
    have hMV_sq : (M : ℝ) ^ 2 ≤ (V.card : ℝ) ^ 2 := by nlinarith
    have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have hV0 : (0 : ℝ) ≤ (V.card : ℝ) := Nat.cast_nonneg V.card
    have hMV_real : (M : ℝ) ≤ (V.card : ℝ) := by nlinarith
    exact_mod_cast hMV_real
  have hN1_le : N1 ≤ V.card := (le_max_left N1 N2).trans hM_le_V
  have hN2_le : N2 ≤ V.card := (le_max_right N1 N2).trans hM_le_V
  have hV_nc : NonCollinearFor 5 (V : Set ℝ²) := hS_nc.subset (Finset.coe_subset.mpr hVS)
  obtain ⟨q1, q2, q3, hq1V, hq2V, hq3V, hnc, W, hWV, hWcard, hWweb⟩ :=
    htri V hN1_le hV_nc hVdeg
  have hη'leη3 : η' ≤ η / 3 := min_le_left _ _
  have hη'leε2 : η' ≤ ε / 2 := min_le_right _ _
  have hVn : (0 : ℝ) ≤ (V.card : ℝ) := Nat.cast_nonneg _
  obtain ⟨hne12, hne23, hne31⟩ := focal_vertices_pairwise_ne hnc
  have hdisj12 : Disjoint (W.image (fun p => line[ℝ, q1, p]))
      (W.image (fun p => line[ℝ, q2, p])) :=
    focal_pencils_disjoint hne12 (fun p hpW => (hWweb p hpW).1)
  have hdisj23 : Disjoint (W.image (fun p => line[ℝ, q2, p]))
      (W.image (fun p => line[ℝ, q3, p])) :=
    focal_pencils_disjoint hne23 (fun p hpW => (hWweb p hpW).2.1)
  have hdisj31 : Disjoint (W.image (fun p => line[ℝ, q3, p]))
      (W.image (fun p => line[ℝ, q1, p])) :=
    focal_pencils_disjoint hne31 (fun p hpW => (hWweb p hpW).2.2.1)
  have hq1W : q1 ∉ W := fun h =>
    (focal_vertex_ne_of_not_mem_side (hWweb q1 h).1 (hWweb q1 h).2.1 (hWweb q1 h).2.2.1).1 rfl
  have hq2W : q2 ∉ W := fun h =>
    (focal_vertex_ne_of_not_mem_side (hWweb q2 h).1 (hWweb q2 h).2.1 (hWweb q2 h).2.2.1).2.1 rfl
  have hq3W : q3 ∉ W := fun h =>
    (focal_vertex_ne_of_not_mem_side (hWweb q3 h).1 (hWweb q3 h).2.1 (hWweb q3 h).2.2.1).2.2 rfl
  have hfour1 : ∀ p ∈ W, line[ℝ, q1, p] ∈ linesWithPointsFor 4 (V : Set ℝ²) :=
    fun p hpW => (hWweb p hpW).2.2.2.1
  have hfour2 : ∀ p ∈ W, line[ℝ, q2, p] ∈ linesWithPointsFor 4 (V : Set ℝ²) :=
    fun p hpW => (hWweb p hpW).2.2.2.2.1
  have hfour3 : ∀ p ∈ W, line[ℝ, q3, p] ∈ linesWithPointsFor 4 (V : Set ℝ²) :=
    fun p hpW => (hWweb p hpW).2.2.2.2.2
  have hP1 : η' * (V.card : ℝ) ≤ ((W.image (fun p => line[ℝ, q1, p])).card : ℝ) := by
    have hnat : (W.card : ℝ) ≤ 3 * ((W.image (fun p => line[ℝ, q1, p])).card : ℝ) := by
      exact_mod_cast focal_pencil_size_bound hWV hq1V hq1W hfour1
    nlinarith only [hη'leη3, hVn, hWcard, hnat]
  have hP2 : η' * (V.card : ℝ) ≤ ((W.image (fun p => line[ℝ, q2, p])).card : ℝ) := by
    have hnat : (W.card : ℝ) ≤ 3 * ((W.image (fun p => line[ℝ, q2, p])).card : ℝ) := by
      exact_mod_cast focal_pencil_size_bound hWV hq2V hq2W hfour2
    nlinarith only [hη'leη3, hVn, hWcard, hnat]
  have hP3 : η' * (V.card : ℝ) ≤ ((W.image (fun p => line[ℝ, q3, p])).card : ℝ) := by
    have hnat : (W.card : ℝ) ≤ 3 * ((W.image (fun p => line[ℝ, q3, p])).card : ℝ) := by
      exact_mod_cast focal_pencil_size_bound hWV hq3V hq3W hfour3
    nlinarith only [hη'leη3, hVn, hWcard, hnat]
  have hWdeg : ∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), η' * (V.card : ℝ) ≤ A.card ∧
      ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (V : Set ℝ²) := by
    intro p hpW
    obtain ⟨A, hAcard, hA⟩ := hVdeg p (hWV hpW)
    exact ⟨A, (mul_le_mul_of_nonneg_right hη'leε2 hVn).trans hAcard, hA⟩
  have hlt := hsparse V W hN2_le hWV hV_nc q1 q2 q3 hq1V hq2V hq3V hnc
    hWweb hdisj12 hdisj23 hdisj31 hP1 hP2 hP3 hWdeg
  nlinarith only [hη, hη'leη3, hVn, hWcard, hlt]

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

end OMA.R_Erdos101_erdos_101_R5
