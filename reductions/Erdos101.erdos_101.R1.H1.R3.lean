import OMAReductions.R_Erdos101_erdos_101_R1

/-!
# Focal-triangle three-web coordinate reduction for four-point lines

Instead of iterative curve peeling or four-partite rainbow regularization,
we organize a dense family of four-point lines around three non-collinear
focal vertices `q1, q2, q3 ∈ S` forming a reference triangle.

The first hypothesis extracts such a focal triangle together with a linear-size
subset `W ⊆ T` lying strictly off all three side lines of the triangle, such
that every point `p ∈ W` is joined to each of `q1`, `q2`, and `q3` by a
four-point line of `S`. This extraction is unconditionally accessible by
triple-counting over `S × S × S`, since each `p ∈ T` sees linearly many
neighbors along four-point lines and `NonCollinearFor 5 S` caps each side line
at four points of `S`.

Unconditionally, avoiding the three sides of a non-collinear focal triangle
forces `q1, q2, q3 ∉ W` and makes the three focal pencils `P1, P2, P3` of
four-point rays through `W` pairwise disjoint, with every pair of web
coordinates `(line[ℝ, q_i, p], line[ℝ, q_j, p])` uniquely determining `p ∈ W`
(the planar three-web transversality property). Moreover, each focal ray holds
at most three points of `W`, so fiberwise counting yields a two-sided linear
pinching `|W| / 3 ≤ |P_i| ≤ (|S| - 1) / 3` on all three pencils. The second
hypothesis asks for bounded-degree curve capture in this regularized
focal-triangle three-web setting.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R3

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Focal-triangle three-web extraction: from a positive-density subset `T ⊆ S`
where every point lies on linearly many four-point lines of `S`, extract three
non-collinear focal vertices `q1, q2, q3 ∈ S` and a positive-density subset
`W ⊆ T` lying off all three side lines such that every point of `W` is joined
to each focal vertex by a four-point line of `S`. -/
def H1 : Prop :=
  ∀ τ : ℝ, 0 < τ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S T : Finset ℝ², N ≤ S.card → T ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
      τ * S.card ≤ T.card →
      (∀ p ∈ T, ∃ A : Finset (AffineSubspace ℝ ℝ²), τ * S.card ≤ A.card ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      ∃ q1 q2 q3 : ℝ², q1 ∈ S ∧ q2 ∈ S ∧ q3 ∈ S ∧
        ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²) ∧
        ∃ W : Finset ℝ², W ⊆ T ∧ η * S.card ≤ W.card ∧
          ∀ p ∈ W, p ∉ line[ℝ, q1, q2] ∧ p ∉ line[ℝ, q2, q3] ∧ p ∉ line[ℝ, q3, q1] ∧
            line[ℝ, q1, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            line[ℝ, q2, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
            line[ℝ, q3, p] ∈ linesWithPointsFor 4 (S : Set ℝ²)

/-- Regularized focal-triangle three-web curve capture: given a linear-size
subset `W ⊆ S` of linear four-point-line degree lying off all three sides of a
non-collinear focal triangle `(q1, q2, q3)` in `S`, whose three focal pencils
of four-point rays through `W` are pairwise disjoint, have linear cardinality,
and carry at most three points of `W` per ray, some nonzero bounded-degree
polynomial vanishes on linearly many points of `W`. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ S W : Finset ℝ², N ≤ S.card → W ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
      η * S.card ≤ W.card →
      ∀ q1 q2 q3 : ℝ², q1 ∈ S → q2 ∈ S → q3 ∈ S →
        ¬ Collinear ℝ ({q1, q2, q3} : Set ℝ²) →
        (∀ p ∈ W, p ∉ line[ℝ, q1, q2] ∧ p ∉ line[ℝ, q2, q3] ∧ p ∉ line[ℝ, q3, q1] ∧
          line[ℝ, q1, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, q2, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          line[ℝ, q3, p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        (∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), η * S.card ≤ A.card ∧
          ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
        let P1 := W.image (fun p => line[ℝ, q1, p])
        let P2 := W.image (fun p => line[ℝ, q2, p])
        let P3 := W.image (fun p => line[ℝ, q3, p])
        Disjoint P1 P2 → Disjoint P2 P3 → Disjoint P3 P1 →
        η * S.card ≤ P1.card → η * S.card ≤ P2.card → η * S.card ≤ P3.card →
        (∀ L ∈ P1, (W.filter (fun p => line[ℝ, q1, p] = L)).card ≤ 3) →
        (∀ L ∈ P2, (W.filter (fun p => line[ℝ, q2, p] = L)).card ≤ 3) →
        (∀ L ∈ P3, (W.filter (fun p => line[ℝ, q3, p] = L)).card ≤ 3) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * S.card ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card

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

/-- Each four-point focal ray from a vertex `q ∈ S \ W` carries at most three
points of `W`, since `q` itself already occupies one of its four slots in `S`. -/
lemma focal_ray_cap_three {S W : Finset ℝ²} {q : ℝ²}
    (hWS : W ⊆ S) (hqS : q ∈ S) (hqW : q ∉ W)
    (hfour : ∀ p ∈ W, line[ℝ, q, p] ∈ linesWithPointsFor 4 (S : Set ℝ²))
    {L : AffineSubspace ℝ ℝ²} (hL : L ∈ W.image (fun p => line[ℝ, q, p])) :
    (W.filter (fun p => line[ℝ, q, p] = L)).card ≤ 3 := by
  obtain ⟨p0, hp0W, rfl⟩ := Finset.mem_image.mp hL
  have hLfour : line[ℝ, q, p0] ∈ linesWithPointsFor 4 (S : Set ℝ²) := hfour p0 hp0W
  have hqL : q ∈ line[ℝ, q, p0] := left_mem_affineSpan_pair ℝ q p0
  have hsub : W.filter (fun p => line[ℝ, q, p] = line[ℝ, q, p0]) ⊆
      (S.filter (fun r => r ∈ line[ℝ, q, p0])).erase q := by
    intro p hp
    obtain ⟨hpW, hpeq⟩ := Finset.mem_filter.mp hp
    have hpne : p ≠ q := fun he => hqW (he ▸ hpW)
    have hpL : p ∈ line[ℝ, q, p0] := hpeq ▸ right_mem_affineSpan_pair ℝ q p
    exact Finset.mem_erase.mpr ⟨hpne, Finset.mem_filter.mpr ⟨hWS hpW, hpL⟩⟩
  have hcard : ((S.filter (fun r => r ∈ line[ℝ, q, p0])).erase q).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hqS, hqL⟩),
      OMA.R_Erdos101_erdos_101_R1.four_points hLfour]
  exact (Finset.card_le_card hsub).trans_eq hcard

/-- Fiberwise counting along the focal rays from `q ∈ S \ W` forces the focal
pencil to contain at least `|W| / 3` distinct four-point lines. -/
lemma focal_pencil_size_bound {S W : Finset ℝ²} {q : ℝ²}
    (hWS : W ⊆ S) (hqS : q ∈ S) (hqW : q ∉ W)
    (hfour : ∀ p ∈ W, line[ℝ, q, p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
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
      focal_ray_cap_three hWS hqS hqW hfour hL
    _ = 3 * P.card := by simp [mul_comm]

/-- Distinct four-point rays from a focal vertex `q ∈ S` use disjoint triples
among `S \ {q}`, pinching each focal pencil from above by `(|S| - 1) / 3`. -/
lemma focal_pencil_upper_bound {S W : Finset ℝ²} {q : ℝ²}
    (hqS : q ∈ S)
    (hfour : ∀ p ∈ W, line[ℝ, q, p] ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    3 * (W.image (fun p => line[ℝ, q, p])).card ≤ S.card - 1 := by
  let P := W.image (fun p => line[ℝ, q, p])
  have hPfour : ∀ L ∈ P, L ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
    intro L hL
    obtain ⟨p, hpW, rfl⟩ := Finset.mem_image.mp hL
    exact hfour p hpW
  have hPmem : P.filter (fun L => q ∈ L) = P := by
    rw [Finset.filter_eq_self]
    intro L hL
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hL
    exact left_mem_affineSpan_pair ℝ q p
  have hpencil := OMA.R_Erdos101_erdos_101_R1.pencil_bound hPfour hqS
  rw [hPmem] at hpencil
  exact hpencil

/-- Sanity check: the regularized focal-triangle three-web curve capture
hypothesis `H2` is no stronger than the parent inverse hypothesis `R1.H1`. -/
lemma web_capture_of_parent : OMA.R_Erdos101_erdos_101_R1.H1 → H2 := by
  intro hparent η hη
  obtain ⟨d, c, hc, N, hcap⟩ := hparent η hη
  refine ⟨d, c, hc, N, ?_⟩
  intro S W hN hWS hS hW _ _ _ _ _ _ _ _ hstars _ _ _ _ _ _ _ _ _ _ _ _
  exact hcap S W hN hWS hS hW hstars

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1.H1 := by
  intro h1 h2 τ hτ
  obtain ⟨η, hη, N1, htri⟩ := h1 τ hτ
  let η' : ℝ := min (η / 3) τ
  have hη' : 0 < η' := lt_min (by positivity) hτ
  obtain ⟨d, c, hc, N2, hweb⟩ := h2 η' hη'
  refine ⟨d, c, hc, max N1 N2, ?_⟩
  intro S T hN hTS hS hT hstars
  obtain ⟨q1, q2, q3, hq1S, hq2S, hq3S, hnc, W, hWT, hWcard, hWweb⟩ :=
    htri S T ((le_max_left N1 N2).trans hN) hTS hS hT hstars
  have hWS : W ⊆ S := hWT.trans hTS
  have hη'leη3 : η' ≤ η / 3 := min_le_left _ _
  have hη'leτ : η' ≤ τ := min_le_right _ _
  have hSn : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
  have hWcard' : η' * (S.card : ℝ) ≤ (W.card : ℝ) := by
    have hη'leη : η' ≤ η := hη'leη3.trans (by linarith)
    exact (mul_le_mul_of_nonneg_right hη'leη hSn).trans hWcard
  have hWstars : ∀ p ∈ W, ∃ A : Finset (AffineSubspace ℝ ℝ²), η' * S.card ≤ A.card ∧
      ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) := by
    intro p hpW
    obtain ⟨A, hAcard, hA⟩ := hstars p (hWT hpW)
    exact ⟨A, (mul_le_mul_of_nonneg_right hη'leτ hSn).trans hAcard, hA⟩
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
  have hfour1 : ∀ p ∈ W, line[ℝ, q1, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
    fun p hpW => (hWweb p hpW).2.2.2.1
  have hfour2 : ∀ p ∈ W, line[ℝ, q2, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
    fun p hpW => (hWweb p hpW).2.2.2.2.1
  have hfour3 : ∀ p ∈ W, line[ℝ, q3, p] ∈ linesWithPointsFor 4 (S : Set ℝ²) :=
    fun p hpW => (hWweb p hpW).2.2.2.2.2
  have hP1 : η' * (S.card : ℝ) ≤ ((W.image (fun p => line[ℝ, q1, p])).card : ℝ) := by
    have hnat : (W.card : ℝ) ≤ 3 * ((W.image (fun p => line[ℝ, q1, p])).card : ℝ) := by
      exact_mod_cast focal_pencil_size_bound hWS hq1S hq1W hfour1
    nlinarith only [hη'leη3, hSn, hWcard, hnat]
  have hP2 : η' * (S.card : ℝ) ≤ ((W.image (fun p => line[ℝ, q2, p])).card : ℝ) := by
    have hnat : (W.card : ℝ) ≤ 3 * ((W.image (fun p => line[ℝ, q2, p])).card : ℝ) := by
      exact_mod_cast focal_pencil_size_bound hWS hq2S hq2W hfour2
    nlinarith only [hη'leη3, hSn, hWcard, hnat]
  have hP3 : η' * (S.card : ℝ) ≤ ((W.image (fun p => line[ℝ, q3, p])).card : ℝ) := by
    have hnat : (W.card : ℝ) ≤ 3 * ((W.image (fun p => line[ℝ, q3, p])).card : ℝ) := by
      exact_mod_cast focal_pencil_size_bound hWS hq3S hq3W hfour3
    nlinarith only [hη'leη3, hSn, hWcard, hnat]
  have hcap1 : ∀ L ∈ W.image (fun p => line[ℝ, q1, p]),
      (W.filter (fun p => line[ℝ, q1, p] = L)).card ≤ 3 :=
    fun _ hL => focal_ray_cap_three hWS hq1S hq1W hfour1 hL
  have hcap2 : ∀ L ∈ W.image (fun p => line[ℝ, q2, p]),
      (W.filter (fun p => line[ℝ, q2, p] = L)).card ≤ 3 :=
    fun _ hL => focal_ray_cap_three hWS hq2S hq2W hfour2 hL
  have hcap3 : ∀ L ∈ W.image (fun p => line[ℝ, q3, p]),
      (W.filter (fun p => line[ℝ, q3, p] = L)).card ≤ 3 :=
    fun _ hL => focal_ray_cap_three hWS hq3S hq3W hfour3 hL
  obtain ⟨F, hF, hdeg, hroots⟩ :=
    hweb S W ((le_max_right N1 N2).trans hN) hWS hS hWcard'
      q1 q2 q3 hq1S hq2S hq3S hnc hWweb hWstars
      hdisj12 hdisj23 hdisj31 hP1 hP2 hP3 hcap1 hcap2 hcap3
  have hsub : (W.filter (fun p => eval (fun i => p i) F = 0)).card ≤
      (T.filter (fun p => eval (fun i => p i) F = 0)).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ hWT)
  exact ⟨F, hF, hdeg, hroots.trans (by exact_mod_cast hsub)⟩

end OMA.R_Erdos101_erdos_101_R1_H1_R3
