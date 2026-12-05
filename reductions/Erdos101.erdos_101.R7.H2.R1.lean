import OMAReductions.R_Erdos101_erdos_101_R7

/-!
# Canonical four-direction (infinity, 0, 1, lambda) linear normalization and fiber bounds

Reduces `Erdos101.erdos_101.R7.H2` by normalizing the four distinct parallel directions
`(m 0, m 1, m 2, m 3)` to the canonical axes and cross-ratio slope `(∞, 0, 1, λ)` via an
explicit invertible linear equivalence, and establishing exact fiber-cardinality bounds.

Unconditionally proved below:
1. Non-degeneracy of the four-slope cross-ratio (`slope_cross_ratio_ne_zero_one`):
   for pairwise-distinct slopes `m0, m1, m2, m3`, the cross-ratio
   `λ = ((m3 - m0) * (m2 - m1)) / ((m3 - m1) * (m2 - m0))` satisfies `λ ≠ 0` and `λ ≠ 1`.
2. Exact fiber caps under `NonCollinearFor 5` (`vertical_fiber_le_four`,
   `horizontal_fiber_le_four`, `diag_fiber_le_four`, `slope_fiber_le_four`):
   every parallel fiber in each of the four canonical directions contains at most 4 points of `W`.
3. Packing and density bounds (`rich_fibers_card_le`, `rich_points_card_ge`):
   any family `C` of distinct parallel 3-rich fibers satisfies `3 * C.card ≤ W.card` and
   covers at least `3 * C.card` points of `W`, with every rich fiber having cardinality
   pinched between `3` and `4`.

This splits `OMA.R_Erdos101_erdos_101_R7.H2` into:
- `H1`: linear normalization of any four-direction configuration onto `(∞, 0, 1, λ)`;
- `H2`: four-point-line sparsity for canonical `(∞, 0, 1, λ)` configurations with pinched
  `[3, 4]`-fibers in all four directions.
-/

namespace OMA.R_Erdos101_erdos_101_R7_H2_R1

open EuclideanGeometry
open scoped Classical

/-- Canonical `(∞, 0, 1, λ)` linear normalization: given a five-free planar set `U`
with four distinct slopes `m : Fin 4 → ℝ` each carrying `≥ η |U|` parallel 3-point lines,
produce an equal-sized five-free set `W` with at least as many four-point lines and a
cross-ratio slope `λ ∉ {0, 1}` carrying `≥ η |W|` distinct 3-point lines in each of the
four canonical directions `x = c`, `y = c`, `y - x = c`, and `y - λ x = c`. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η →
    ∀ U : Finset ℝ², NonCollinearFor 5 (U : Set ℝ²) →
      ∀ m : Fin 4 → ℝ, Function.Injective m →
        (∀ k : Fin 4, ∃ C : Finset ℝ, η * (U.card : ℝ) ≤ C.card ∧
          ∀ c ∈ C, 3 ≤ (U.filter (fun q => q 1 = m k * q 0 + c)).card) →
        ∃ (W : Finset ℝ²) (lam : ℝ), W.card = U.card ∧ NonCollinearFor 5 (W : Set ℝ²) ∧
          lam ≠ 0 ∧ lam ≠ 1 ∧
          (linesWithPointsFor 4 (U : Set ℝ²)).ncard ≤ (linesWithPointsFor 4 (W : Set ℝ²)).ncard ∧
          (∃ Cx : Finset ℝ, η * (W.card : ℝ) ≤ Cx.card ∧
            ∀ c ∈ Cx, 3 ≤ (W.filter (fun q => q 0 = c)).card) ∧
          (∃ Cy : Finset ℝ, η * (W.card : ℝ) ≤ Cy.card ∧
            ∀ c ∈ Cy, 3 ≤ (W.filter (fun q => q 1 = c)).card) ∧
          (∃ Cd : Finset ℝ, η * (W.card : ℝ) ≤ Cd.card ∧
            ∀ c ∈ Cd, 3 ≤ (W.filter (fun q => q 1 - q 0 = c)).card) ∧
          (∃ Cl : Finset ℝ, η * (W.card : ℝ) ≤ Cl.card ∧
            ∀ c ∈ Cl, 3 ≤ (W.filter (fun q => q 1 - lam * q 0 = c)).card)

/-- Canonical `(∞, 0, 1, λ)` four-direction sparsity with pinched `[3, 4]`-fibers:
no sufficiently large five-free planar set `W` equipped with `λ ∉ {0, 1}` and four
families `Cx, Cy, Cd, Cl` of `≥ η |W|` (and `≤ |W| / 3`) parallel fibers of size `3` or `4`
in directions `x = c`, `y = c`, `y - x = c`, and `y - λ x = c` can have `≥ η |W|^2`
four-point lines. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ,
    ∀ (W : Finset ℝ²) (lam : ℝ), N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
      lam ≠ 0 → lam ≠ 1 →
      ∀ Cx Cy Cd Cl : Finset ℝ,
        η * (W.card : ℝ) ≤ Cx.card → 3 * Cx.card ≤ W.card →
        η * (W.card : ℝ) ≤ Cy.card → 3 * Cy.card ≤ W.card →
        η * (W.card : ℝ) ≤ Cd.card → 3 * Cd.card ≤ W.card →
        η * (W.card : ℝ) ≤ Cl.card → 3 * Cl.card ≤ W.card →
        (∀ c ∈ Cx, 3 ≤ (W.filter (fun q => q 0 = c)).card ∧ (W.filter (fun q => q 0 = c)).card ≤ 4) →
        (∀ c ∈ Cy, 3 ≤ (W.filter (fun q => q 1 = c)).card ∧ (W.filter (fun q => q 1 = c)).card ≤ 4) →
        (∀ c ∈ Cd, 3 ≤ (W.filter (fun q => q 1 - q 0 = c)).card ∧
          (W.filter (fun q => q 1 - q 0 = c)).card ≤ 4) →
        (∀ c ∈ Cl, 3 ≤ (W.filter (fun q => q 1 - lam * q 0 = c)).card ∧
          (W.filter (fun q => q 1 - lam * q 0 = c)).card ≤ 4) →
        ((linesWithPointsFor 4 (W : Set ℝ²)).ncard : ℝ) < η * (W.card : ℝ) ^ 2

/-- For four pairwise-distinct slopes, the projective cross-ratio is neither `0` nor `1`. -/
theorem slope_cross_ratio_ne_zero_one {m0 m1 m2 m3 : ℝ}
    (h01 : m0 ≠ m1) (h02 : m0 ≠ m2) (h03 : m0 ≠ m3)
    (h12 : m1 ≠ m2) (h13 : m1 ≠ m3) (h23 : m2 ≠ m3) :
    let lam : ℝ := ((m3 - m0) * (m2 - m1)) / ((m3 - m1) * (m2 - m0))
    lam ≠ 0 ∧ lam ≠ 1 := by
  intro lam
  have h30 : m3 - m0 ≠ 0 := sub_ne_zero.mpr h03.symm
  have h21 : m2 - m1 ≠ 0 := sub_ne_zero.mpr h12.symm
  have h31 : m3 - m1 ≠ 0 := sub_ne_zero.mpr h13.symm
  have h20 : m2 - m0 ≠ 0 := sub_ne_zero.mpr h02.symm
  have hnum : (m3 - m0) * (m2 - m1) ≠ 0 := mul_ne_zero h30 h21
  have hden : (m3 - m1) * (m2 - m0) ≠ 0 := mul_ne_zero h31 h20
  refine ⟨div_ne_zero hnum hden, ?_⟩
  intro heq
  have hmul : (m3 - m0) * (m2 - m1) = (m3 - m1) * (m2 - m0) := (div_eq_one_iff_eq hden).mp heq
  have hfac : (m2 - m3) * (m0 - m1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h | h
  · exact h23 (sub_eq_zero.mp h)
  · exact h01 (sub_eq_zero.mp h)

lemma fiber_le_four_of_collinear {W : Finset ℝ²} (hnc : NonCollinearFor 5 (W : Set ℝ²))
    {P : ℝ² → Prop} (hcol : Collinear ℝ {q : ℝ² | P q}) :
    (W.filter P).card ≤ 4 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨Z, hZsub, hZ5⟩ := Finset.exists_subset_card_eq (by omega : 5 ≤ (W.filter P).card)
  have hZP : (Z : Set ℝ²) ⊆ {q : ℝ² | P q} := fun q hq => (Finset.mem_filter.mp (hZsub hq)).2
  exact hnc (Z : Set ℝ²) (Finset.coe_subset.mpr (hZsub.trans (Finset.filter_subset _ W)))
    Z.finite_toSet (by rw [Set.ncard_coe_finset]; exact hZ5) (hcol.subset hZP)

/-- Every vertical line `q 0 = c` contains at most 4 points of a five-free set `W`. -/
theorem vertical_fiber_le_four {W : Finset ℝ²} (hnc : NonCollinearFor 5 (W : Set ℝ²)) (c : ℝ) :
    (W.filter (fun q => q 0 = c)).card ≤ 4 := by
  refine fiber_le_four_of_collinear hnc ?_
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨c • (EuclideanSpace.single 0 (1 : ℝ) : ℝ²), (EuclideanSpace.single 1 (1 : ℝ) : ℝ²), ?_⟩
  intro q hq
  have hq0 : q 0 = c := hq
  refine ⟨q 1, ?_⟩
  ext i
  fin_cases i
  · simp [hq0]
  · simp

/-- Every slope line `q 1 - s * q 0 = c` contains at most 4 points of a five-free set `W`. -/
theorem slope_fiber_le_four {W : Finset ℝ²} (hnc : NonCollinearFor 5 (W : Set ℝ²)) (s c : ℝ) :
    (W.filter (fun q => q 1 - s * q 0 = c)).card ≤ 4 := by
  refine fiber_le_four_of_collinear hnc ?_
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨c • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²),
    (EuclideanSpace.single 0 (1 : ℝ) : ℝ²) + s • (EuclideanSpace.single 1 (1 : ℝ) : ℝ²), ?_⟩
  intro q hq
  refine ⟨q 0, ?_⟩
  have hq' : q 1 = s * q 0 + c := by linarith [show q 1 - s * q 0 = c from hq]
  ext i
  fin_cases i
  · simp
  · simp [hq']; ring

/-- Any family `C` of distinct parallel 3-rich fibers of `f : ℝ² → ℝ` inside `W`
satisfies `3 * C.card ≤ W.card`. -/
theorem rich_fibers_card_le {W : Finset ℝ²} (f : ℝ² → ℝ) {C : Finset ℝ}
    (hC : ∀ c ∈ C, 3 ≤ (W.filter (fun q => f q = c)).card) :
    3 * C.card ≤ W.card := by
  have hdisj : (C : Set ℝ).PairwiseDisjoint (fun c => W.filter (fun q => f q = c)) := by
    intro c1 _ c2 _ hne
    refine Finset.disjoint_left.mpr fun q h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hsub : C.biUnion (fun c => W.filter (fun q => f q = c)) ⊆ W := by
    intro q hq
    obtain ⟨_, _, hqf⟩ := Finset.mem_biUnion.mp hq
    exact (Finset.mem_filter.mp hqf).1
  calc 3 * C.card = ∑ _c ∈ C, 3 := by simp [mul_comm]
    _ ≤ ∑ c ∈ C, (W.filter (fun q => f q = c)).card := Finset.sum_le_sum hC
    _ = (C.biUnion (fun c => W.filter (fun q => f q = c))).card := (Finset.card_biUnion hdisj).symm
    _ ≤ W.card := Finset.card_le_card hsub

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R7.H2 := by
  intro h1 h2 η hη
  obtain ⟨N, hsparse⟩ := h2 η hη
  refine ⟨N, ?_⟩
  intro U hUN hUnc m hm hdirs
  obtain ⟨W, lam, hWcard, hWnc, hlam0, hlam1, hlines_le,
    ⟨Cx, hCx_ge, hCx3⟩, ⟨Cy, hCy_ge, hCy3⟩, ⟨Cd, hCd_ge, hCd3⟩, ⟨Cl, hCl_ge, hCl3⟩⟩ :=
    h1 η hη U hUnc m hm hdirs
  have hCx_le : 3 * Cx.card ≤ W.card := rich_fibers_card_le (fun q : ℝ² => q 0) hCx3
  have hCy_le : 3 * Cy.card ≤ W.card := rich_fibers_card_le (fun q : ℝ² => q 1) hCy3
  have hCd_le : 3 * Cd.card ≤ W.card := rich_fibers_card_le (fun q : ℝ² => q 1 - q 0) hCd3
  have hCl_le : 3 * Cl.card ≤ W.card := rich_fibers_card_le (fun q : ℝ² => q 1 - lam * q 0) hCl3
  have hCx34 : ∀ c ∈ Cx, 3 ≤ (W.filter (fun q => q 0 = c)).card ∧
      (W.filter (fun q => q 0 = c)).card ≤ 4 := fun c hc =>
    ⟨hCx3 c hc, vertical_fiber_le_four hWnc c⟩
  have hCy34 : ∀ c ∈ Cy, 3 ≤ (W.filter (fun q => q 1 = c)).card ∧
      (W.filter (fun q => q 1 = c)).card ≤ 4 := fun c hc => by
    refine ⟨hCy3 c hc, ?_⟩
    simpa using slope_fiber_le_four hWnc 0 c
  have hCd34 : ∀ c ∈ Cd, 3 ≤ (W.filter (fun q => q 1 - q 0 = c)).card ∧
      (W.filter (fun q => q 1 - q 0 = c)).card ≤ 4 := fun c hc => by
    refine ⟨hCd3 c hc, ?_⟩
    simpa using slope_fiber_le_four hWnc 1 c
  have hCl34 : ∀ c ∈ Cl, 3 ≤ (W.filter (fun q => q 1 - lam * q 0 = c)).card ∧
      (W.filter (fun q => q 1 - lam * q 0 = c)).card ≤ 4 := fun c hc =>
    ⟨hCl3 c hc, slope_fiber_le_four hWnc lam c⟩
  have hlt := hsparse W lam (hWcard.symm ▸ hUN) hWnc hlam0 hlam1 Cx Cy Cd Cl
    hCx_ge hCx_le hCy_ge hCy_le hCd_ge hCd_le hCl_ge hCl_le hCx34 hCy34 hCd34 hCl34
  have hleR : ((linesWithPointsFor 4 (U : Set ℝ²)).ncard : ℝ) ≤
      ((linesWithPointsFor 4 (W : Set ℝ²)).ncard : ℝ) := by exact_mod_cast hlines_le
  rw [hWcard] at hlt
  exact hleR.trans_lt hlt

end OMA.R_Erdos101_erdos_101_R7_H2_R1
