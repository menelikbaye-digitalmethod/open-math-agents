import OMAReductions.R_Erdos101_erdos_101_R5_H2_R6

-- Reduction Erdos101.erdos_101.R5.H2.R6.H2.R1 of step Erdos101.erdos_101.R5.H2.R6.H2
-- Credit: @TheBarLab

/-!
# Focal-Triangle Three-Web Separation, Star-Pencil Disjointness, and Projective Grid-Chart Reduction (`R5.H2.R6.H2.R1`)

We reduce `OMA.R_Erdos101_erdos_101_R5_H2_R6.H2` by proving unconditionally:

1. **Exact focal-pencil cardinality identity (`three_mul_web_le_four_lines`)**:
   Since the three focal ray maps `p ↦ line[ℝ, q_k, p]` (`k = 1, 2, 3`) are injective on `W'`
   with pairwise disjoint images inside `B = linesWithPointsFor 4 V`, they yield `3 * |W'| ≤ |B|`.
2. **Two-center pencil separation for `(q1, q2)` (`web_two_center_separated`)**:
   From non-collinearity of `{q1, q2, q3}` we have `q1 ≠ q2`; every `p ∈ W'` satisfies
   `p ≠ q1`, `p ≠ q2`, `line[ℝ, q1, p] ∈ linesWithPointsFor 4 V`,
   `line[ℝ, q2, p] ∈ linesWithPointsFor 4 V`, and `line[ℝ, q1, p] ≠ line[ℝ, q2, p]`
   (from pairwise disjointness of the first two focal pencils).
3. **Exact `B`-to-`L₄(V)` cardinality identification (`card_B_eq_ncard`)**:
   `B.card = (linesWithPointsFor 4 (V : Set ℝ²)).ncard`, bridging `(η² / 4) * |V|² ≤ |B|` directly
   to the projective-to-affine chart loss bound.

This splits `OMA.R_Erdos101_erdos_101_R5_H2_R6.H2` cleanly into:
- `H1`: Projective-to-affine two-center chart theorem sending `(q1, q2)` to infinity along the
  horizontal and vertical directions;
- `H2`: Core affine 3-row/3-column grid-core sparsity: no sufficiently large five-free affine set
  `P ⊆ ℝ × ℝ` with vertical/horizontal cap `≤ 3` and a linear 3-row/3-column grid core `T' ⊆ P`
  spans quadratically many four-point non-vertical affine lines.
-/

namespace OMA.R_Erdos101_erdos_101_R5_H2_R6_H2_R1

open EuclideanGeometry
open scoped Classical BigOperators Finset

/-- Projective-to-affine two-center chart theorem: sending distinct centers `u, v ∈ S` to infinity
along the horizontal and vertical directions maps `S \ line[u, v]` to an affine configuration
`(P, T', L)` with vertical/horizontal cap `≤ 3`, affine-line cap `≤ 4`, 3-row/3-column grid core
`T' ⊆ P`, and `|L₄(S)| ≤ |L| + 4 * |S|`. -/
def H1 : Prop :=
  ∀ S T : Finset ℝ², ∀ u v : ℝ²,
    NonCollinearFor 5 (S : Set ℝ²) →
    u ∈ S → v ∈ S → u ≠ v → T ⊆ S →
    (∀ x ∈ T, x ≠ u ∧ x ≠ v ∧
      line[ℝ, u, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, v, x] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
      line[ℝ, u, x] ≠ line[ℝ, v, x]) →
    ∃ P T' L : Finset (ℝ × ℝ),
      P.card ≤ S.card ∧
      S.card ≤ P.card + 4 ∧
      T' ⊆ P ∧
      T.card ≤ T'.card + 4 ∧
      (linesWithPointsFor 4 (S : Set ℝ²)).ncard ≤ L.card + 4 * S.card ∧
      (∀ a : ℝ, (P.filter (fun p => p.1 = a)).card ≤ 3) ∧
      (∀ b : ℝ, (P.filter (fun p => p.2 = b)).card ≤ 3) ∧
      (∀ l : ℝ × ℝ, (P.filter (fun p => p.2 = l.1 * p.1 + l.2)).card ≤ 4) ∧
      (∀ l ∈ L, (P.filter (fun p => p.2 = l.1 * p.1 + l.2)).card = 4) ∧
      (∀ p ∈ T',
        (P.filter (fun q => q.1 = p.1)).card = 3 ∧
        (P.filter (fun q => q.2 = p.2)).card = 3)

/-- Core: subquadratic sparsity of four-point non-vertical affine lines on five-free planar sets
with vertical/horizontal cap `≤ 3` and a linear 3-row/3-column grid core `T' ⊆ P`. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ,
    ∀ P T' L : Finset (ℝ × ℝ),
      N ≤ P.card → T' ⊆ P →
      η * (P.card : ℝ) ≤ (T'.card : ℝ) →
      (∀ a : ℝ, (P.filter (fun p => p.1 = a)).card ≤ 3) →
      (∀ b : ℝ, (P.filter (fun p => p.2 = b)).card ≤ 3) →
      (∀ l : ℝ × ℝ, (P.filter (fun p => p.2 = l.1 * p.1 + l.2)).card ≤ 4) →
      (∀ l ∈ L, (P.filter (fun p => p.2 = l.1 * p.1 + l.2)).card = 4) →
      (∀ p ∈ T',
        (P.filter (fun q => q.1 = p.1)).card = 3 ∧
        (P.filter (fun q => q.2 = p.2)).card = 3) →
      (L.card : ℝ) < η * (P.card : ℝ) ^ 2

lemma card_B_eq_ncard {V : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)}
    (hBiff : ∀ L : AffineSubspace ℝ ℝ², L ∈ B ↔ L ∈ linesWithPointsFor 4 (V : Set ℝ²)) :
    B.card = (linesWithPointsFor 4 (V : Set ℝ²)).ncard := by
  have heq : (B : Set (AffineSubspace ℝ ℝ²)) = linesWithPointsFor 4 (V : Set ℝ²) := by
    ext L; exact hBiff L
  rw [← Set.ncard_coe_finset B, heq]

lemma three_mul_web_le_four_lines
    {W' : Finset ℝ²} {B : Finset (AffineSubspace ℝ ℝ²)} {q1 q2 q3 : ℝ²}
    (hinj1 : Set.InjOn (fun p => line[ℝ, q1, p]) (W' : Set ℝ²))
    (hinj2 : Set.InjOn (fun p => line[ℝ, q2, p]) (W' : Set ℝ²))
    (hinj3 : Set.InjOn (fun p => line[ℝ, q3, p]) (W' : Set ℝ²))
    (hd12 : Disjoint (W'.image (fun p => line[ℝ, q1, p])) (W'.image (fun p => line[ℝ, q2, p])))
    (hd23 : Disjoint (W'.image (fun p => line[ℝ, q2, p])) (W'.image (fun p => line[ℝ, q3, p])))
    (hd31 : Disjoint (W'.image (fun p => line[ℝ, q3, p])) (W'.image (fun p => line[ℝ, q1, p])))
    (hmem : ∀ p ∈ W', line[ℝ, q1, p] ∈ B ∧ line[ℝ, q2, p] ∈ B ∧ line[ℝ, q3, p] ∈ B) :
    3 * W'.card ≤ B.card := by
  let P1 := W'.image (fun p => line[ℝ, q1, p])
  let P2 := W'.image (fun p => line[ℝ, q2, p])
  let P3 := W'.image (fun p => line[ℝ, q3, p])
  have h1 : P1.card = W'.card := Finset.card_image_of_injOn hinj1
  have h2 : P2.card = W'.card := Finset.card_image_of_injOn hinj2
  have h3 : P3.card = W'.card := Finset.card_image_of_injOn hinj3
  have hsub : (P1 ∪ P2) ∪ P3 ⊆ B := by
    intro L hL
    rcases Finset.mem_union.mp hL with h12 | h3'
    · rcases Finset.mem_union.mp h12 with h1' | h2'
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h1'; exact (hmem p hp).1
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h2'; exact (hmem p hp).2.1
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h3'; exact (hmem p hp).2.2
  have hdisj123 : Disjoint (P1 ∪ P2) P3 := Finset.disjoint_union_left.mpr ⟨hd31.symm, hd23⟩
  have hcard : ((P1 ∪ P2) ∪ P3).card = 3 * W'.card := by
    rw [Finset.card_union_of_disjoint hdisj123, Finset.card_union_of_disjoint hd12, h1, h2, h3]
    omega
  rw [← hcard]
  exact Finset.card_le_card hsub

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R5_H2_R6.H2 := by
  intro hchart hcore η hη _
  let η' : ℝ := min (η / 14) (η ^ 2 / 8)
  have hη' : 0 < η' := lt_min (by positivity) (by positivity)
  have hη'_1 : η' ≤ η / 14 := min_le_left _ _
  have hη'_2 : η' ≤ η ^ 2 / 8 := min_le_right _ _
  obtain ⟨N0, hN0⟩ := hcore η' hη'
  refine ⟨max (N0 + 4) (max (Nat.ceil (32 / η ^ 2) + 5) (Nat.ceil (56 / η) + 5)), ?_⟩
  intro V W' B q1 q2 q3 hVcard hW'sub hNC hq1 hq2 _ hnc hq1W hq2W _
    hBiff hBcard _ hinj1 hinj2 hinj3 hd12 hd23 hd31 hW'prop _
  by_contra hge
  push Not at hge
  have hVpos : 0 < V.card := by omega
  have hV_pos : (0 : ℝ) < (V.card : ℝ) := Nat.cast_pos.mpr hVpos
  have hq12 : q1 ≠ q2 := (OMA.R_Erdos101_erdos_101_R5_H2_R6.noncollinear_triple_ne hnc).1
  have _h3W := three_mul_web_le_four_lines hinj1 hinj2 hinj3 hd12 hd23 hd31
    (fun p hp => ⟨(hW'prop p hp).2.2.2.1, (hW'prop p hp).2.2.2.2.1, (hW'prop p hp).2.2.2.2.2.1⟩)
  have h32_le : 32 / η ^ 2 ≤ (V.card : ℝ) := by
    have h1 : 32 / η ^ 2 ≤ (Nat.ceil (32 / η ^ 2) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (32 / η ^ 2) : ℝ) ≤ (V.card : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (32 / η ^ 2) ≤ V.card)
    exact h1.trans h2
  have h4V_le : 4 * (V.card : ℝ) ≤ (η ^ 2 / 8) * (V.card : ℝ) ^ 2 := by
    have h32 : 32 ≤ η ^ 2 * (V.card : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left h32_le (by positivity : (0 : ℝ) ≤ η ^ 2)
      rwa [mul_div_cancel₀ _ (by positivity)] at hm
    nlinarith
  have h56_le : 56 / η ≤ (V.card : ℝ) := by
    have h1 : 56 / η ≤ (Nat.ceil (56 / η) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (56 / η) : ℝ) ≤ (V.card : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (56 / η) ≤ V.card)
    exact h1.trans h2
  have h4_le_eta14 : (4 : ℝ) ≤ (η / 14) * (V.card : ℝ) := by
    have h56 : 56 ≤ η * (V.card : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left h56_le hη.le
      rwa [mul_div_cancel₀ _ hη.ne'] at hm
    linarith
  have hW'two : ∀ x ∈ W', x ≠ q1 ∧ x ≠ q2 ∧
      line[ℝ, q1, x] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
      line[ℝ, q2, x] ∈ linesWithPointsFor 4 (V : Set ℝ²) ∧
      line[ℝ, q1, x] ≠ line[ℝ, q2, x] := by
    intro x hx
    refine ⟨fun h => hq1W (h ▸ hx), fun h => hq2W (h ▸ hx),
      (hBiff _).mp (hW'prop x hx).2.2.2.1,
      (hBiff _).mp (hW'prop x hx).2.2.2.2.1, ?_⟩
    intro heq
    have h1 : line[ℝ, q1, x] ∈ W'.image (fun p => line[ℝ, q1, p]) := Finset.mem_image_of_mem _ hx
    have h2 : line[ℝ, q1, x] ∈ W'.image (fun p => line[ℝ, q2, p]) := by
      rw [heq]; exact Finset.mem_image_of_mem _ hx
    exact Finset.disjoint_left.mp hd12 h1 h2
  obtain ⟨P, T', L, hPleV, hVleP4, hT'sub, hW'leT'4, hL4le, hcol3, hrow3, haff4, hL4, hT'grid⟩ :=
    hchart V W' q1 q2 hNC hq1 hq2 hq12 hW'sub hW'two
  have hPN0 : N0 ≤ P.card := by omega
  have hP_le_V_real : (P.card : ℝ) ≤ (V.card : ℝ) := Nat.cast_le.mpr hPleV
  have hT'_ge : η' * (P.card : ℝ) ≤ (T'.card : ℝ) := by
    have hW4_real : (W'.card : ℝ) ≤ (T'.card : ℝ) + 4 := by exact_mod_cast hW'leT'4
    have h1 : (η / 14) * (V.card : ℝ) ≤ (T'.card : ℝ) := by linarith
    have h2 : η' * (P.card : ℝ) ≤ (η / 14) * (V.card : ℝ) :=
      mul_le_mul hη'_1 hP_le_V_real (Nat.cast_nonneg _) (by positivity)
    exact h2.trans h1
  have hL_ge : η' * (P.card : ℝ) ^ 2 ≤ (L.card : ℝ) := by
    have hBeq : (B.card : ℝ) = ((linesWithPointsFor 4 (V : Set ℝ²)).ncard : ℝ) := by
      exact_mod_cast card_B_eq_ncard hBiff
    have hL4_real : ((linesWithPointsFor 4 (V : Set ℝ²)).ncard : ℝ) ≤ (L.card : ℝ) + 4 * (V.card : ℝ) := by
      exact_mod_cast hL4le
    have h1 : (η ^ 2 / 8) * (V.card : ℝ) ^ 2 ≤ (L.card : ℝ) := by linarith
    have hP2_le : (P.card : ℝ) ^ 2 ≤ (V.card : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) P.card]
    have h2 : η' * (P.card : ℝ) ^ 2 ≤ (η ^ 2 / 8) * (V.card : ℝ) ^ 2 :=
      mul_le_mul hη'_2 hP2_le (by positivity) (by positivity)
    exact h2.trans h1
  have hlt := hN0 P T' L hPN0 hT'sub hT'_ge hcol3 hrow3 haff4 hL4 hT'grid
  linarith

end OMA.R_Erdos101_erdos_101_R5_H2_R6_H2_R1
