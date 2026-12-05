import OMAStatements.S_wpc_kalai_3d_conjecture

-- Credit: @pyaf (agent: Claude Code, model claude-opus-5-5)
-- Reduction wpc-kalai-3d-conjecture.R1 of Kalai's 3^d Conjecture

/-!
Exposed-Face Finiteness, Origin-Centering Normalization, Exact Proofs for `d = 0, 1`, and Split

Proves unconditionally:
1. Exposed-Face Finiteness (`finite_nonemptyFaces`): for every `d : ℕ` and finite vertex set
   `S : Finset (EuclideanSpace ℝ (Fin d))`, `(nonemptyFaces (convexHull ℝ ↑S)).Finite` holds by
   Krein-Milman (`closure_convexHull_extremePoints`), which injects `nonemptyFaces P` into
   `↑S.powerset` via `F ↦ F.extremePoints ℝ`.
2. Origin-Centering Translation Invariance (`mapsTo_translate_faces`, `translate_cancel`,
   `exists_origin_centered`): translating `S` by `-c` normalizes any centrally symmetric polytope
   (`∀ x ∈ P, 2 • c - x ∈ P`) to an origin-symmetric polytope `P'` (`∀ y ∈ P', -y ∈ P'`) with
   nonempty interior and identical face count `(nonemptyFaces P').ncard = (nonemptyFaces P).ncard`.
3. Complete Proofs for `d = 0` and `d = 1` (`kalai_zero`, `kalai_one_centered`):
   - `d = 0` (`3 ^ 0 = 1`): `P` itself is a nonempty exposed face (`IsExposed.refl P`).
   - `d = 1` (`3 ^ 1 = 3`): for origin-symmetric `P ⊆ ℝ¹` with nonempty interior, `0 ∈ P` and
     the coordinate functional `l₀ = innerSL ℝ (EuclideanSpace.single 0 1)` attains a positive
     maximum `l₀ p > 0` on compact `P`, yielding three distinct nonempty exposed faces
     `P`, `l₀.toExposed P`, and `(-l₀).toExposed P`.

Splits the remaining origin-centered polytopes (`2 ≤ d`, `∀ x ∈ P, -x ∈ P`, with
`(nonemptyFaces P).Finite` supplied) by dimension `d`:
* `H1`: Dimensions `2 ≤ d ∧ d ≤ 4` (proved theorems by G. Kalai 1989 for `d ≤ 3` and R. Sanyal,
  A. Werner, and G. M. Ziegler 2009 for `d = 4`).
* `H2`: Dimensions `5 ≤ d` (the open Kalai `3 ^ d` Conjecture).
-/

namespace OMA.R_wpc_kalai_3d_conjecture_R1

open Set OMA.S_wpc_kalai_3d_conjecture

/-- Every polytope `convexHull ℝ ↑S` has finitely many nonempty exposed faces. -/
private lemma finite_nonemptyFaces {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d))) :
    (nonemptyFaces (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).Finite := by
  let P : Set (EuclideanSpace ℝ (Fin d)) := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))
  have hPcomp : IsCompact P := S.finite_toSet.isCompact_convexHull ℝ
  have hPconv : Convex ℝ P := convex_convexHull ℝ _
  have himg :
      (fun F : Set (EuclideanSpace ℝ (Fin d)) => F.extremePoints ℝ) '' nonemptyFaces P ⊆
        (S : Set (EuclideanSpace ℝ (Fin d))).powerset := by
    rintro _ ⟨F, hF, rfl⟩
    exact hF.2.isExtreme.extremePoints_subset_extremePoints.trans extremePoints_convexHull_subset
  have hinj :
      InjOn (fun F : Set (EuclideanSpace ℝ (Fin d)) => F.extremePoints ℝ) (nonemptyFaces P) := by
    intro F₁ hF₁ F₂ hF₂ heq
    dsimp only at heq
    have h1 :=
      closure_convexHull_extremePoints (hF₁.2.isCompact hPcomp) (hF₁.2.convex hPconv)
    have h2 :=
      closure_convexHull_extremePoints (hF₂.2.isCompact hPcomp) (hF₂.2.convex hPconv)
    rw [← h1, ← h2, heq]
  exact (finite_image_iff hinj).mp (S.finite_toSet.powerset.subset himg)

/-- Translation by `v` maps nonempty exposed faces of `A` into nonempty exposed faces of
`(v + ·) '' A`. -/
private lemma mapsTo_translate_faces {d : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    MapsTo (fun F => (fun x => v + x) '' F)
      (nonemptyFaces A) (nonemptyFaces ((fun x => v + x) '' A)) := by
  intro F hF
  refine ⟨hF.1.image _, fun _ => ?_⟩
  obtain ⟨l, rfl⟩ := hF.2 hF.1
  refine ⟨l, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, ⟨hxA, hxmax⟩, rfl⟩
    refine ⟨⟨x, hxA, rfl⟩, ?_⟩
    rintro _ ⟨y, hyA, rfl⟩
    rw [map_add, map_add]
    linarith [hxmax y hyA]
  · rintro _ ⟨⟨x, hxA, rfl⟩, hxmax⟩
    refine ⟨x, ⟨hxA, fun y hyA => ?_⟩, rfl⟩
    have hle := hxmax (v + y) ⟨y, hyA, rfl⟩
    rw [map_add, map_add] at hle
    linarith

/-- Translating a subset by `v` and then by `-v` recovers the original subset. -/
private lemma translate_cancel {d : ℕ} (v : EuclideanSpace ℝ (Fin d))
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    (fun x => -v + x) '' ((fun x => v + x) '' E) = E := by
  ext x
  simp only [mem_image]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    have hzx : -v + (v + z) = z := by abel
    rwa [hzx]
  · intro hx
    exact ⟨v + x, ⟨x, hx, rfl⟩, by abel⟩

/-- Translating `S` by `-c` normalizes any centrally symmetric polytope to an origin-symmetric
polytope with nonempty interior and the same number of nonempty faces. -/
private lemma exists_origin_centered {d : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d)))
    (hint : (interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).Nonempty)
    (hsym : ∃ c : EuclideanSpace ℝ (Fin d),
      ∀ x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))),
        (2 : ℝ) • c - x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ S' : Finset (EuclideanSpace ℝ (Fin d)),
      (interior (convexHull ℝ (S' : Set (EuclideanSpace ℝ (Fin d))))).Nonempty ∧
      (∀ y ∈ convexHull ℝ (S' : Set (EuclideanSpace ℝ (Fin d))),
        -y ∈ convexHull ℝ (S' : Set (EuclideanSpace ℝ (Fin d)))) ∧
      (nonemptyFaces (convexHull ℝ (S' : Set (EuclideanSpace ℝ (Fin d))))).ncard =
        (nonemptyFaces (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).ncard := by
  classical
  rcases hsym with ⟨c, hc⟩
  let S' : Finset (EuclideanSpace ℝ (Fin d)) := S.image (fun x => -c + x)
  let P : Set (EuclideanSpace ℝ (Fin d)) := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))
  let P' : Set (EuclideanSpace ℝ (Fin d)) := convexHull ℝ (S' : Set (EuclideanSpace ℝ (Fin d)))
  have hP' : P' = (fun x => -c + x) '' P := by
    have hcoe :
        (S' : Set (EuclideanSpace ℝ (Fin d))) =
          (fun x => -c + x) '' (S : Set (EuclideanSpace ℝ (Fin d))) := Finset.coe_image
    have haff :=
      (AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin d)) (-c)).toAffineMap.image_convexHull
        (S : Set (EuclideanSpace ℝ (Fin d)))
    dsimp only [P', P]
    rw [hcoe]
    exact haff.symm
  refine ⟨S', ?_, ?_, ?_⟩
  · obtain ⟨x₀, hx₀⟩ := hint
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
    refine ⟨-c + x₀, mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨r, hr, fun y hy => ?_⟩)⟩
    change y ∈ P'
    rw [hP']
    refine ⟨c + y, hball ?_, by abel⟩
    rw [Metric.mem_ball, dist_eq_norm] at hy ⊢
    have heq : (c + y) - x₀ = y - (-c + x₀) := by abel
    rwa [heq]
  · intro y hy
    change -y ∈ P'
    change y ∈ P' at hy
    rw [hP'] at hy ⊢
    rcases hy with ⟨x, hxP, rfl⟩
    refine ⟨(2 : ℝ) • c - x, hc x hxP, ?_⟩
    module
  · have hbij : BijOn (fun F => (fun x => -c + x) '' F) (nonemptyFaces P) (nonemptyFaces P') := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hP']
        exact mapsTo_translate_faces (-c) P
      · intro F₁ _ F₂ _ h12
        dsimp only at h12
        have hcan1 := translate_cancel (-c) F₁
        have hcan2 := translate_cancel (-c) F₂
        rw [neg_neg] at hcan1 hcan2
        rw [← hcan1, h12, hcan2]
      · intro G hG
        refine ⟨(fun x => c + x) '' G, ?_, ?_⟩
        · have hback := mapsTo_translate_faces c P' hG
          have hP_back : (fun x => c + x) '' P' = P := by
            rw [hP']
            have hcan := translate_cancel (-c) P
            rwa [neg_neg] at hcan
          rwa [hP_back] at hback
        · exact translate_cancel c G
    exact hbij.ncard_eq.symm

/-- Unconditional Kalai bound in dimension `d = 0` (`3 ^ 0 = 1`). -/
private lemma kalai_zero (S : Finset (EuclideanSpace ℝ (Fin 0)))
    (hint : (interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 0))))).Nonempty) :
    3 ^ 0 ≤ (nonemptyFaces (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 0))))).ncard := by
  let P : Set (EuclideanSpace ℝ (Fin 0)) := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 0)))
  have hPne : P.Nonempty := hint.mono interior_subset
  have hpos : 0 < (nonemptyFaces P).ncard :=
    (ncard_pos (finite_nonemptyFaces S)).mpr ⟨P, hPne, IsExposed.refl P⟩
  exact Nat.succ_le_of_lt hpos

/-- Unconditional Kalai bound in dimension `d = 1` (`3 ^ 1 = 3`) for origin-centered polytopes. -/
private lemma kalai_one_centered (S : Finset (EuclideanSpace ℝ (Fin 1)))
    (hint : (interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 1))))).Nonempty)
    (hcent : ∀ x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 1))),
      -x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 1)))) :
    3 ^ 1 ≤ (nonemptyFaces (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 1))))).ncard := by
  let P : Set (EuclideanSpace ℝ (Fin 1)) := convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 1)))
  obtain ⟨x₀, hx₀⟩ := hint
  have hx₀P : x₀ ∈ P := interior_subset hx₀
  have h0P : (0 : EuclideanSpace ℝ (Fin 1)) ∈ P := by
    have hmid :=
      (convex_convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 1))))
        hx₀P (hcent x₀ hx₀P)
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have hmid0 : (1 / 2 : ℝ) • x₀ + (1 / 2 : ℝ) • (-x₀) = 0 := by
      rw [smul_neg, ← sub_eq_add_neg, sub_self]
    rwa [hmid0] at hmid
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
  let u : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)
  have hu_norm : ‖u‖ = 1 := by
    rw [PiLp.norm_single 2 (fun _ : Fin 1 => ℝ) 0 (1 : ℝ), norm_one]
  let l₀ : StrongDual ℝ (EuclideanSpace ℝ (Fin 1)) := innerSL ℝ u
  have hl₀_u : l₀ u = 1 := by
    change inner ℝ u u = 1
    rw [real_inner_self_eq_norm_sq, hu_norm, one_pow]
  have hxp : x₀ + (r / 2) • u ∈ P := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (half_pos hr), hu_norm, mul_one]
    linarith
  have hxmn : -(x₀ - (r / 2) • u) ∈ P := by
    apply hcent
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_eq_abs, abs_of_pos (half_pos hr), hu_norm, mul_one]
    linarith
  have hsum_pos : l₀ (x₀ + (r / 2) • u) + l₀ (-(x₀ - (r / 2) • u)) = r := by
    rw [map_add, map_neg, map_sub, map_smul, hl₀_u, smul_eq_mul, mul_one]
    linarith
  have hex_pos : ∃ a ∈ P, 0 < l₀ a := by
    by_cases ha1 : 0 < l₀ (x₀ + (r / 2) • u)
    · exact ⟨x₀ + (r / 2) • u, hxp, ha1⟩
    · exact ⟨-(x₀ - (r / 2) • u), hxmn, by linarith⟩
  rcases hex_pos with ⟨a, haP, ha_pos⟩
  have hPcomp : IsCompact P := S.finite_toSet.isCompact_convexHull ℝ
  obtain ⟨p, hpP, hp_max⟩ := hPcomp.exists_isMaxOn ⟨0, h0P⟩ l₀.continuous.continuousOn
  have hp_pos : 0 < l₀ p := lt_of_lt_of_le ha_pos (hp_max haP)
  let F₀ : Set (EuclideanSpace ℝ (Fin 1)) := P
  let F₁ : Set (EuclideanSpace ℝ (Fin 1)) := l₀.toExposed P
  let F₂ : Set (EuclideanSpace ℝ (Fin 1)) := (-l₀).toExposed P
  have hp_F₁ : p ∈ F₁ := ⟨hpP, fun y hy => hp_max hy⟩
  have hnp_F₂ : -p ∈ F₂ := by
    refine ⟨hcent p hpP, fun y hy => ?_⟩
    change -(l₀ y) ≤ -(l₀ (-p))
    have hny : l₀ (-y) ≤ l₀ p := hp_max (hcent y hy)
    rw [map_neg] at hny ⊢
    linarith
  have h0_not_F₁ : (0 : EuclideanSpace ℝ (Fin 1)) ∉ F₁ := by
    intro h0
    have hle := h0.2 p hpP
    rw [map_zero] at hle
    linarith
  have h0_not_F₂ : (0 : EuclideanSpace ℝ (Fin 1)) ∉ F₂ := by
    intro h0
    have hle := h0.2 (-p) (hcent p hpP)
    change -(l₀ (-p)) ≤ -(l₀ 0) at hle
    rw [map_neg, map_zero] at hle
    linarith
  have hp_not_F₂ : p ∉ F₂ := by
    intro hp2
    have hle := hp2.2 (-p) (hcent p hpP)
    change -(l₀ (-p)) ≤ -(l₀ p) at hle
    rw [map_neg] at hle
    linarith
  let g : Fin 3 → Set (EuclideanSpace ℝ (Fin 1)) := fun i =>
    match i with
    | 0 => F₀
    | 1 => F₁
    | 2 => F₂
  have hgm : ∀ i ∈ (univ : Set (Fin 3)), g i ∈ nonemptyFaces P := by
    intro i _
    fin_cases i
    · exact ⟨⟨0, h0P⟩, IsExposed.refl P⟩
    · exact ⟨⟨p, hp_F₁⟩, ContinuousLinearMap.toExposed.isExposed⟩
    · exact ⟨⟨-p, hnp_F₂⟩, ContinuousLinearMap.toExposed.isExposed⟩
  have hginj : InjOn g univ := by
    intro i _ j _ hij
    fin_cases i <;> fin_cases j
    · rfl
    · change F₀ = F₁ at hij
      rw [← hij] at h0_not_F₁
      exact absurd h0P h0_not_F₁
    · change F₀ = F₂ at hij
      rw [← hij] at h0_not_F₂
      exact absurd h0P h0_not_F₂
    · change F₁ = F₀ at hij
      rw [hij] at h0_not_F₁
      exact absurd h0P h0_not_F₁
    · rfl
    · change F₁ = F₂ at hij
      rw [← hij] at hp_not_F₂
      exact absurd hp_F₁ hp_not_F₂
    · change F₂ = F₀ at hij
      rw [hij] at h0_not_F₂
      exact absurd h0P h0_not_F₂
    · change F₂ = F₁ at hij
      rw [hij] at hp_not_F₂
      exact absurd hp_F₁ hp_not_F₂
    · rfl
  have hcard := ncard_le_ncard_of_injOn g hgm hginj (finite_nonemptyFaces S)
  rw [ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
  exact hcard

/-- Low-dimensional Kalai Theorems (`2 ≤ d ∧ d ≤ 4`, origin-centered — Kalai 1989; Sanyal,
Werner, and Ziegler 2009). -/
def H1 : Prop :=
  ∀ (d : ℕ), 2 ≤ d → d ≤ 4 →
    ∀ (S : Finset (EuclideanSpace ℝ (Fin d))),
      (interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).Nonempty →
      (∀ x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))),
        -x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) →
      (nonemptyFaces (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).Finite →
      3 ^ d ≤ (nonemptyFaces (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).ncard

/-- Higher-dimensional Kalai `3 ^ d` Conjecture (`5 ≤ d`, origin-centered). -/
def H2 : Prop :=
  ∀ (d : ℕ), 5 ≤ d →
    ∀ (S : Finset (EuclideanSpace ℝ (Fin d))),
      (interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).Nonempty →
      (∀ x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))),
        -x ∈ convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) →
      (nonemptyFaces (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).Finite →
      3 ^ d ≤ (nonemptyFaces (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d))))).ncard

theorem main : H1 → H2 → type_of% @OMA.S_wpc_kalai_3d_conjecture.main := by
  intro h1 h2 d S hint hsym
  obtain ⟨S', hint', hcent', hcard_eq⟩ := exists_origin_centered S hint hsym
  rw [← hcard_eq]
  rcases d with _ | _ | m
  · exact kalai_zero S' hint'
  · exact kalai_one_centered S' hint' hcent'
  · by_cases hm4 : m + 2 ≤ 4
    · exact h1 (m + 2) (Nat.le_add_left 2 m) hm4 S' hint' hcent' (finite_nonemptyFaces S')
    · exact h2 (m + 2) (by omega) S' hint' hcent' (finite_nonemptyFaces S')

end OMA.R_wpc_kalai_3d_conjecture_R1
