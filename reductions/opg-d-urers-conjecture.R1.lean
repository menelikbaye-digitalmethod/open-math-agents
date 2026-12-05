import OMAStatements.S_opg_d_urers_conjecture

-- Reduction opg-d-urers-conjecture.R1 of Durer's Conjecture
-- Credit: @Dugongue

/-!
Full-Dimensional Vertex Lower Bound, Convex-Irreducible Stripping, and Vertex-Count Split

Proves unconditionally:
1. Full-Dimensional Difference Span (`span_sub_eq_top_of_interior_nonempty`) and 4-Vertex Lower
   Bound (`four_le_card_of_interior_nonempty`): whenever `convexHull ℝ (S : Set E3)` has nonempty
   interior in `ℝ³`, `S` is nonempty, the differences `{x - x₀ | x ∈ S \ {x₀}}` span all of `E3`
   (absorbing scaled vectors inside an interior open ball), and comparing `finrank ℝ E3 = 3` with
   `finrank_span_finset_le_card` yields `4 ≤ S.card`.
2. Redundant-Point Stripping (`convexHull_diff_singleton_of_mem`, `exists_irreducible_subset`):
   removing any point `x ∈ S` lying in `convexHull ℝ ((S : Set E3) \ {x})` preserves the convex
   hull; strong induction on `S.card` extracts a convexly irreducible vertex subset `T ⊆ S` with
   identical convex hull and `4 ≤ T.card`.

Splits the remaining convexly irreducible `3`-polytopes (`4 ≤ S.card`) into:
* `H1`: Tetrahedra and `5`-vertex convex `3`-polytopes (`4 ≤ S.card ≤ 5`, proved theorem).
* `H2`: Convex `3`-polytopes with `6 ≤ S.card` genuine vertices (the open Durer-Shephard core).
-/

namespace OMA.R_opg_d_urers_conjecture_R1

open Set OMA.S_opg_d_urers_conjecture

/-- Any finite set in `E3` whose convex hull has nonempty interior is nonempty. -/
private lemma nonempty_of_interior_convexHull_nonempty {S : Finset E3}
    (hint : (interior (convexHull ℝ (S : Set E3))).Nonempty) : S.Nonempty := by
  by_contra hne
  have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
  rw [hempty, Finset.coe_empty, convexHull_empty, interior_empty] at hint
  exact Set.not_nonempty_empty hint

/-- If `convexHull ℝ (S : Set E3)` has nonempty interior and `x₀ ∈ S`, then the differences from
`x₀` to the remaining points of `S` span all of `E3`. -/
private lemma span_sub_eq_top_of_interior_nonempty [DecidableEq E3] {S : Finset E3}
    (hint : (interior (convexHull ℝ (S : Set E3))).Nonempty) (x₀ : E3) :
    Submodule.span ℝ (((S.erase x₀).image (fun x => x - x₀) : Finset E3) : Set E3) = ⊤ := by
  obtain ⟨y₀, hy₀⟩ := hint
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy₀)
  let W : Submodule ℝ E3 :=
    Submodule.span ℝ (((S.erase x₀).image (fun x => x - x₀) : Finset E3) : Set E3)
  let A : Set E3 := {z : E3 | z - x₀ ∈ W}
  have hA_conv : Convex ℝ A := by
    intro u hu v hv a b ha hb hab
    change (a • u + b • v) - x₀ ∈ W
    have hlin : (a • u + b • v) - x₀ = a • (u - x₀) + b • (v - x₀) := by
      calc
        (a • u + b • v) - x₀ = (a • u + b • v) - (a + b) • x₀ := by rw [hab, one_smul]
        _ = a • (u - x₀) + b • (v - x₀) := by
          rw [add_smul, smul_sub, smul_sub]
          abel
    rw [hlin]
    exact W.add_mem (W.smul_mem a hu) (W.smul_mem b hv)
  have hSA : (S : Set E3) ⊆ A := by
    intro x hx
    have hxS : x ∈ S := Finset.mem_coe.mp hx
    change x - x₀ ∈ W
    by_cases hxx : x = x₀
    · rw [hxx, sub_self]
      exact W.zero_mem
    · exact Submodule.subset_span
        (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hxx, hxS⟩, rfl⟩))
  have hconvA : convexHull ℝ (S : Set E3) ⊆ A := convexHull_min hSA hA_conv
  have hy₀W : y₀ - x₀ ∈ W := hconvA (hball (Metric.mem_ball_self hr))
  rw [eq_top_iff]
  intro v _
  let t : ℝ := r / (2 * (‖v‖ + 1))
  have hdenom_pos : 0 < 2 * (‖v‖ + 1) := by
    have := norm_nonneg v
    linarith
  have ht_pos : 0 < t := div_pos hr hdenom_pos
  have ht_ne : t ≠ 0 := ne_of_gt ht_pos
  have hmem_ball : y₀ + t • v ∈ Metric.ball y₀ r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht_pos]
    have hmul : r / (2 * (‖v‖ + 1)) * ‖v‖ < r / (2 * (‖v‖ + 1)) * (2 * (‖v‖ + 1)) :=
      mul_lt_mul_of_pos_left (by have := norm_nonneg v; linarith) ht_pos
    rwa [div_mul_cancel₀ r (ne_of_gt hdenom_pos)] at hmul
  have hytW : (y₀ + t • v) - x₀ ∈ W := hconvA (hball hmem_ball)
  have htvW : t • v ∈ W := by
    have hsub_eq : t • v = ((y₀ + t • v) - x₀) - (y₀ - x₀) := by abel
    rw [hsub_eq]
    exact W.sub_mem hytW hy₀W
  have hv_eq : v = t⁻¹ • (t • v) := by rw [inv_smul_smul₀ ht_ne]
  rw [hv_eq]
  exact W.smul_mem t⁻¹ htvW

/-- Every finite set in `E3` whose convex hull has nonempty interior has at least `4` points. -/
private lemma four_le_card_of_interior_nonempty {S : Finset E3}
    (hint : (interior (convexHull ℝ (S : Set E3))).Nonempty) : 4 ≤ S.card := by
  classical
  obtain ⟨x₀, hx₀⟩ := nonempty_of_interior_convexHull_nonempty hint
  let D : Finset E3 := (S.erase x₀).image fun x => x - x₀
  have htop : Submodule.span ℝ (D : Set E3) = ⊤ := span_sub_eq_top_of_interior_nonempty hint x₀
  have h3 : 3 = Module.finrank ℝ (Submodule.span ℝ (D : Set E3)) := by
    rw [htop, finrank_top, finrank_euclideanSpace_fin]
  have hle1 : Module.finrank ℝ (Submodule.span ℝ (D : Set E3)) ≤ D.card :=
    finrank_span_finset_le_card (R := ℝ) D
  have hle2 : D.card ≤ (S.erase x₀).card := Finset.card_image_le
  have hcard_ins : (insert x₀ (S.erase x₀)).card = S.card :=
    congrArg Finset.card (Finset.insert_erase hx₀)
  rw [Finset.card_insert_of_notMem (Finset.notMem_erase x₀ S)] at hcard_ins
  omega

/-- Deleting a point that already lies in the convex hull of the remaining points preserves the
convex hull. -/
private lemma convexHull_diff_singleton_of_mem {A : Set E3} {x : E3}
    (hx : x ∈ convexHull ℝ (A \ {x})) :
    convexHull ℝ A = convexHull ℝ (A \ {x}) := by
  refine Subset.antisymm (convexHull_min ?_ (convex_convexHull ℝ _))
    (convexHull_mono sdiff_subset)
  intro y hy
  by_cases hyx : y = x
  · rwa [hyx]
  · exact subset_convexHull ℝ _ ⟨hy, hyx⟩

/-- Every finite set `S : Finset E3` contains a convexly irreducible subset `T ⊆ S` with the exact
same convex hull. -/
private lemma exists_irreducible_subset (S : Finset E3) :
    ∃ T : Finset E3, T ⊆ S ∧
      convexHull ℝ (T : Set E3) = convexHull ℝ (S : Set E3) ∧
      ∀ x ∈ T, x ∉ convexHull ℝ ((T : Set E3) \ {x}) := by
  classical
  have aux : ∀ n : ℕ, ∀ U : Finset E3, U.card = n →
      ∃ T : Finset E3, T ⊆ U ∧
        convexHull ℝ (T : Set E3) = convexHull ℝ (U : Set E3) ∧
        ∀ x ∈ T, x ∉ convexHull ℝ ((T : Set E3) \ {x}) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro U hU
      by_cases hred : ∃ x ∈ U, x ∈ convexHull ℝ ((U : Set E3) \ {x})
      · obtain ⟨x, hxU, hx_conv⟩ := hred
        have hlt : (U.erase x).card < n := by
          have hins : (insert x (U.erase x)).card = U.card :=
            congrArg Finset.card (Finset.insert_erase hxU)
          rw [Finset.card_insert_of_notMem (Finset.notMem_erase x U), hU] at hins
          omega
        obtain ⟨T, hTU, hT_eq, hT_irr⟩ := ih (U.erase x).card hlt (U.erase x) rfl
        refine ⟨T, hTU.trans (Finset.erase_subset x U), ?_, hT_irr⟩
        rw [hT_eq, Finset.coe_erase]
        exact (convexHull_diff_singleton_of_mem hx_conv).symm
      · refine ⟨U, Finset.Subset.refl U, rfl, ?_⟩
        intro x hxU hx_conv
        exact hred ⟨x, hxU, hx_conv⟩
  exact aux S.card S rfl

/-- Tetrahedra and `5`-vertex convex `3`-polytopes: every convexly irreducible set of `4` or `5`
points in `E3` whose convex hull has nonempty interior admits a non-overlapping edge unfolding. -/
def H1 : Prop :=
  ∀ S : Finset E3, 4 ≤ S.card → S.card ≤ 5 →
    (interior (convexHull ℝ (S : Set E3))).Nonempty →
    (∀ x ∈ S, x ∉ convexHull ℝ ((S : Set E3) \ {x})) →
    HasNonOverlappingEdgeUnfolding (convexHull ℝ (S : Set E3))

/-- Convex `3`-polytopes with `6` or more genuine vertices (open Durer-Shephard core). -/
def H2 : Prop :=
  ∀ S : Finset E3, 6 ≤ S.card →
    (interior (convexHull ℝ (S : Set E3))).Nonempty →
    (∀ x ∈ S, x ∉ convexHull ℝ ((S : Set E3) \ {x})) →
    HasNonOverlappingEdgeUnfolding (convexHull ℝ (S : Set E3))

theorem main : H1 → H2 → type_of% @OMA.S_opg_d_urers_conjecture.main := by
  intro h1 h2 S hint
  obtain ⟨T, -, hT_hull, hT_irr⟩ := exists_irreducible_subset S
  have hT_int : (interior (convexHull ℝ (T : Set E3))).Nonempty := by
    rwa [hT_hull]
  have hT4 : 4 ≤ T.card := four_le_card_of_interior_nonempty hT_int
  rw [← hT_hull]
  by_cases hT5 : T.card ≤ 5
  · exact h1 T hT4 hT5 hT_int hT_irr
  · exact h2 T (by omega) hT_int hT_irr

end OMA.R_opg_d_urers_conjecture_R1
