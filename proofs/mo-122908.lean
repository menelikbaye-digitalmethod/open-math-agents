import OMAStatements.S_mo_122908

/-!
# Enlarging a polytope inside its negative polar to a self-polar polytope

Given a polytope `P = convexHull ℝ S ⊆ negativePolar c P` (`c > 0`), we first
adjoin a small coordinate cross `{±ε e_k}` (making the polar bounded), then
iterate over all `2^d` orthants `σ : Fin d → Bool`: in each orthant,
`negativePolar c V ∩ orthant σ` is a bounded finite intersection of half-spaces,
hence a polytope by Krein-Milman and finiteness of active-constraint faces, and
pairs inside a single orthant have nonnegative inner product `≥ -c`.
-/

namespace OMA.P_mo_122908

open OMA.S_mo_122908 Filter
open scoped InnerProductSpace Classical Topology

noncomputable section

private lemma convex_halfspace {d : ℕ} (v : Space d) (r : ℝ) :
    Convex ℝ {y : Space d | r ≤ ⟪y, v⟫_ℝ} := by
  intro y₁ (h₁ : r ≤ ⟪y₁, v⟫_ℝ) y₂ (h₂ : r ≤ ⟪y₂, v⟫_ℝ) a b ha hb hab
  change r ≤ ⟪a • y₁ + b • y₂, v⟫_ℝ
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  linarith [show a * r + b * r = r by rw [← add_mul, hab, one_mul],
    mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hb]

private lemma negativePolar_convexHull {d : ℕ} (c : ℝ) (S : Set (Space d)) :
    negativePolar c (convexHull ℝ S) = negativePolar c S :=
  Set.Subset.antisymm (fun _ hy x hx => hy x (subset_convexHull ℝ S hx)) fun y hy x hx => by
    rw [real_inner_comm]
    exact convexHull_min (fun s hs => by
      change -c ≤ ⟪s, y⟫_ℝ; rw [real_inner_comm]; exact hy s hs) (convex_halfspace y (-c)) hx

private lemma isPolytope_of_bounded_halfspaces {d : ℕ} (J : Finset (Space d × ℝ))
    (hK_ne : {y : Space d | ∀ p ∈ J, p.2 ≤ ⟪y, p.1⟫_ℝ}.Nonempty)
    (hK_bdd : Bornology.IsBounded {y : Space d | ∀ p ∈ J, p.2 ≤ ⟪y, p.1⟫_ℝ}) :
    IsPolytope {y : Space d | ∀ p ∈ J, p.2 ≤ ⟪y, p.1⟫_ℝ} := by
  set K : Set (Space d) := {y : Space d | ∀ p ∈ J, p.2 ≤ ⟪y, p.1⟫_ℝ}
  have hK_eq : K = ⋂ p ∈ (J : Set (Space d × ℝ)), {y : Space d | p.2 ≤ ⟪y, p.1⟫_ℝ} := by
    ext y; simp [K]
  have hK_compact : IsCompact K := Metric.isCompact_of_isClosed_isBounded
    (hK_eq ▸ isClosed_biInter fun p _ => isClosed_le continuous_const (continuous_id.inner continuous_const))
    hK_bdd
  have hK_convex : Convex ℝ K :=
    hK_eq ▸ convex_iInter₂ fun p _ => convex_halfspace p.1 p.2
  set E : Set (Space d) := Set.extremePoints ℝ K
  let act : E → J.powerset := fun x =>
    ⟨J.filter fun p => ⟪x.1, p.1⟫_ℝ = p.2, Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
  have hact_inj : Function.Injective act := by
    intro x y hxy
    by_contra hne
    set v : Space d := y.1 - x.1
    have hv : v ≠ 0 := sub_ne_zero.mpr fun h => hne (Subtype.ext h.symm)
    have hfilt : J.filter (fun p => ⟪x.1, p.1⟫_ℝ = p.2) = J.filter (fun p => ⟪y.1, p.1⟫_ℝ = p.2) :=
      congrArg Subtype.val hxy
    have hev : ∀ᶠ s in 𝓝 (0 : ℝ), x.1 + s • v ∈ K := by
      have hall : ∀ p ∈ J, ∀ᶠ s in 𝓝 (0 : ℝ), p.2 ≤ ⟪x.1 + s • v, p.1⟫_ℝ := fun p hp => by
        by_cases heq : ⟪x.1, p.1⟫_ℝ = p.2
        · have hpy : p ∈ J.filter (fun q => ⟪y.1, q.1⟫_ℝ = q.2) := by
            rw [← hfilt]; exact Finset.mem_filter.mpr ⟨hp, heq⟩
          have hy0 : ⟪y.1, p.1⟫_ℝ = p.2 := (Finset.mem_filter.mp hpy).2
          refine Eventually.of_forall fun s => ?_
          rw [inner_add_left, real_inner_smul_left, show v = y.1 - x.1 from rfl,
            inner_sub_left, hy0, heq, sub_self, mul_zero, add_zero]
        · have hlt : p.2 < ⟪x.1, p.1⟫_ℝ := lt_of_le_of_ne (x.2.1 p hp) (Ne.symm heq)
          have hcont : Continuous fun s : ℝ => ⟪x.1 + s • v, p.1⟫_ℝ :=
            (continuous_const.add (continuous_id.smul continuous_const)).inner continuous_const
          exact ((hcont.tendsto 0).eventually (Ioi_mem_nhds (by simpa using hlt))).mono
            fun _ h => h.le
      exact (Finset.finite_toSet J).eventually_all.mpr hall
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    let t : ℝ := δ / 2
    have hxp : x.1 + t • v ∈ K :=
      hball (by rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]; linarith)
    have hxm : x.1 + (-t) • v ∈ K :=
      hball (by rw [dist_zero_right, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hδ)]; linarith)
    have hseg : x.1 ∈ openSegment ℝ (x.1 + (-t) • v) (x.1 + t • v) :=
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
    have htv : (-t) • v = 0 := add_eq_left.mp (x.2.2 hxm hxp hseg)
    rcases smul_eq_zero.mp htv with ht0 | hv0
    · dsimp only [t] at ht0; linarith
    · exact hv hv0
  have hE_fin : E.Finite := by
    have : Finite E := Finite.of_injective act hact_inj
    exact Set.toFinite E
  have hconv : convexHull ℝ E = K := by
    have hcl := closure_convexHull_extremePoints hK_compact hK_convex
    rwa [(hE_fin.isCompact_convexHull ℝ).isClosed.closure_eq] at hcl
  refine ⟨hE_fin.toFinset, ?_, by rw [Set.Finite.coe_toFinset, hconv]⟩
  by_contra hempty
  have hE0 : E = ∅ := Set.not_nonempty_iff_eq_empty.mp (by simpa using hempty)
  rw [hE0, convexHull_empty] at hconv
  exact hK_ne.ne_empty hconv.symm

private lemma enlarge_with_cross {d : ℕ} {c : ℝ} (hc : 0 < c) {S : Finset (Space d)}
    (hSne : S.Nonempty) (hS : ∀ x ∈ S, ∀ y ∈ S, -c ≤ ⟪x, y⟫_ℝ) :
    ∃ S₀ : Finset (Space d), S ⊆ S₀ ∧ S₀.Nonempty ∧
      (∀ x ∈ S₀, ∀ y ∈ S₀, -c ≤ ⟪x, y⟫_ℝ) ∧
      Bornology.IsBounded (negativePolar c (S₀ : Set (Space d))) := by
  let M : ℝ := 1 + c + ∑ x ∈ S, ‖x‖
  have hsum_nn : 0 ≤ ∑ x ∈ S, ‖x‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hM_pos : 0 < M := by linarith
  let ε : ℝ := c / M
  have hε_pos : 0 < ε := div_pos hc hM_pos
  have hεM : ε * M = c := div_mul_cancel₀ c hM_pos.ne'
  have hε_le1 : ε ≤ 1 := (div_le_one hM_pos).mpr (by linarith)
  have hε_lec : ε ≤ c := by nlinarith [show 1 ≤ M by linarith]
  let C : Finset (Space d) :=
    (Finset.univ : Finset (Fin d × Bool)).image fun p =>
      EuclideanSpace.single p.1 (if p.2 then ε else -ε)
  let S₀ : Finset (Space d) := S ∪ C
  have hnorm_C : ∀ z ∈ C, ‖z‖ = ε := by
    rintro z hz
    obtain ⟨⟨k, b⟩, _, rfl⟩ := Finset.mem_image.mp hz
    rw [PiLp.norm_single, Real.norm_eq_abs]
    cases b <;> simp [abs_of_pos hε_pos]
  have hnorm_S : ∀ x ∈ S, ‖x‖ ≤ M := fun x hx => by
    have := Finset.single_le_sum (f := fun y : Space d => ‖y‖) (fun _ _ => norm_nonneg _) hx
    linarith
  refine ⟨S₀, Finset.subset_union_left, hSne.mono Finset.subset_union_left, ?_, ?_⟩
  · intro x hx y hy
    rcases Finset.mem_union.mp hx with hxS | hxC <;> rcases Finset.mem_union.mp hy with hyS | hyC
    · exact hS x hxS y hyS
    · have := abs_real_inner_le_norm x y
      rw [hnorm_C y hyC] at this
      have := hnorm_S x hxS
      linarith [neg_abs_le ⟪x, y⟫_ℝ, mul_le_mul_of_nonneg_right this hε_pos.le]
    · have := abs_real_inner_le_norm x y
      rw [hnorm_C x hxC] at this
      have := hnorm_S y hyS
      linarith [neg_abs_le ⟪x, y⟫_ℝ, mul_le_mul_of_nonneg_left this hε_pos.le]
    · have := abs_real_inner_le_norm x y
      rw [hnorm_C x hxC, hnorm_C y hyC] at this
      nlinarith [neg_abs_le ⟪x, y⟫_ℝ]
  · rw [Metric.isBounded_iff_subset_closedBall (0 : Space d)]
    refine ⟨Real.sqrt d * (c / ε), fun y hy => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hcoord : ∀ k : Fin d, |y.ofLp k| ≤ c / ε := fun k => by
      have hp : -c ≤ ⟪y, EuclideanSpace.single k ε⟫_ℝ :=
        hy _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(k, true), Finset.mem_univ _, rfl⟩))
      have hm : -c ≤ ⟪y, EuclideanSpace.single k (-ε)⟫_ℝ :=
        hy _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(k, false), Finset.mem_univ _, rfl⟩))
      rw [EuclideanSpace.inner_single_right] at hp hm
      simp only [RCLike.conj_to_real] at hp hm
      rw [abs_le, ← neg_div, div_le_iff₀ hε_pos, le_div_iff₀ hε_pos]
      constructor <;> linarith
    have hsq : ‖y‖ ^ 2 ≤ (Real.sqrt d * (c / ε)) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      calc ∑ k : Fin d, inner ℝ (y.ofLp k) (y.ofLp k)
          = ∑ k : Fin d, |y.ofLp k| ^ 2 := Finset.sum_congr rfl fun k _ => by simp [sq]
        _ ≤ ∑ _k : Fin d, (c / ε) ^ 2 :=
            Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (abs_nonneg _) (hcoord k) 2
        _ = (d : ℝ) * (c / ε) ^ 2 := by simp
    nlinarith [norm_nonneg y, mul_nonneg (Real.sqrt_nonneg d) (div_nonneg hc.le hε_pos.le)]

private def signVec {d : ℕ} (σ : Fin d → Bool) (k : Fin d) : Space d :=
  EuclideanSpace.single k (if σ k then (1 : ℝ) else -1)

private def orthant {d : ℕ} (σ : Fin d → Bool) : Set (Space d) :=
  {y : Space d | ∀ k : Fin d, 0 ≤ ⟪y, signVec σ k⟫_ℝ}

private lemma orthant_step {d : ℕ} {c : ℝ} (hc : 0 < c) (σ : Fin d → Bool)
    {V : Finset (Space d)} (hVne : V.Nonempty)
    (hV : ∀ x ∈ V, ∀ y ∈ V, -c ≤ ⟪x, y⟫_ℝ)
    (hVbdd : Bornology.IsBounded (negativePolar c (V : Set (Space d)))) :
    ∃ V' : Finset (Space d), V ⊆ V' ∧ V'.Nonempty ∧
      (∀ x ∈ V', ∀ y ∈ V', -c ≤ ⟪x, y⟫_ℝ) ∧
      negativePolar c (V : Set (Space d)) ∩ orthant σ ⊆ convexHull ℝ (V' : Set (Space d)) := by
  let J : Finset (Space d × ℝ) :=
    (V.image fun v => (v, -c)) ∪ (Finset.univ.image fun k : Fin d => (signVec σ k, (0 : ℝ)))
  have hK_eq : {y : Space d | ∀ p ∈ J, p.2 ≤ ⟪y, p.1⟫_ℝ} =
      negativePolar c (V : Set (Space d)) ∩ orthant σ := by
    ext y
    simp only [Set.mem_ofPred_eq, J, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Set.mem_inter_iff, negativePolar, Finset.mem_coe, orthant]
    exact ⟨fun h => ⟨fun x hx => h (x, -c) (Or.inl ⟨x, hx, rfl⟩),
        fun k => h (signVec σ k, 0) (Or.inr ⟨k, rfl⟩)⟩,
      fun ⟨h1, h2⟩ p hp => hp.elim (fun ⟨x, hx, h⟩ => h ▸ h1 x hx) (fun ⟨k, h⟩ => h ▸ h2 k)⟩
  have h0_mem : (0 : Space d) ∈ negativePolar c (V : Set (Space d)) ∩ orthant σ :=
    ⟨fun _ _ => by simp [hc.le], fun _ => by simp⟩
  obtain ⟨W, _, hWconv⟩ := hK_eq ▸ isPolytope_of_bounded_halfspaces J
    (hK_eq.symm ▸ ⟨0, h0_mem⟩) (hK_eq.symm ▸ hVbdd.subset Set.inter_subset_left)
  have hWsub : (W : Set (Space d)) ⊆ negativePolar c (V : Set (Space d)) ∩ orthant σ :=
    hWconv ▸ subset_convexHull ℝ _
  refine ⟨V ∪ W, Finset.subset_union_left, hVne.mono Finset.subset_union_left, ?_, ?_⟩
  · intro x hx y hy
    rcases Finset.mem_union.mp hx with hxV | hxW <;> rcases Finset.mem_union.mp hy with hyV | hyW
    · exact hV x hxV y hyV
    · rw [real_inner_comm]; exact (hWsub hyW).1 x hxV
    · exact (hWsub hxW).1 y hyV
    · have hnn : 0 ≤ ⟪x, y⟫_ℝ := by
        rw [PiLp.inner_apply]
        refine Finset.sum_nonneg fun k _ => ?_
        have hxk := (hWsub hxW).2 k
        have hyk := (hWsub hyW).2 k
        simp only [signVec, EuclideanSpace.inner_single_right, RCLike.conj_to_real] at hxk hyk
        simp only [RCLike.inner_apply, conj_trivial]
        cases hσ : σ k <;> simp [hσ] at hxk hyk <;> nlinarith
      linarith
  · rw [hWconv]
    exact convexHull_mono (Finset.coe_subset.mpr Finset.subset_union_right)

end

end OMA.P_mo_122908

open OMA.S_mo_122908 OMA.P_mo_122908 in
open scoped InnerProductSpace Classical in
theorem OMA.solution : type_of% @OMA.S_mo_122908.main := by
  rintro d c P hc ⟨S, hSne, rfl⟩ hP
  have hS : ∀ x ∈ S, ∀ y ∈ S, -c ≤ ⟪x, y⟫_ℝ := fun x hx y hy => by
    rw [negativePolar_convexHull] at hP
    exact hP (subset_convexHull ℝ _ hx) y hy
  obtain ⟨S₀, hSS₀, hS₀ne, hS₀, hS₀bdd⟩ := enlarge_with_cross hc hSne hS
  have hind : ∀ T : Finset (Fin d → Bool),
      ∃ V : Finset (Space d), S₀ ⊆ V ∧ V.Nonempty ∧
        (∀ x ∈ V, ∀ y ∈ V, -c ≤ ⟪x, y⟫_ℝ) ∧
        ∀ σ ∈ T, negativePolar c (V : Set (Space d)) ∩ orthant σ ⊆ convexHull ℝ (V : Set (Space d)) := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨S₀, Finset.Subset.rfl, hS₀ne, hS₀, fun _ h => absurd h (Finset.notMem_empty _)⟩
    | @insert σ T _ ih =>
      obtain ⟨V, hS₀V, hVne, hV, hT⟩ := ih
      have hVbdd : Bornology.IsBounded (negativePolar c (V : Set (Space d))) :=
        hS₀bdd.subset fun _ hy x hx => hy x (hS₀V hx)
      obtain ⟨V', hVV', hV'ne, hV', hσ⟩ := orthant_step hc σ hVne hV hVbdd
      have hpol : negativePolar c (V' : Set (Space d)) ⊆ negativePolar c (V : Set (Space d)) :=
        fun _ hy x hx => hy x (hVV' hx)
      refine ⟨V', hS₀V.trans hVV', hV'ne, hV', fun τ hτ => ?_⟩
      rcases Finset.mem_insert.mp hτ with rfl | hτT
      · exact (Set.inter_subset_inter_left _ hpol).trans hσ
      · exact ((Set.inter_subset_inter_left _ hpol).trans (hT τ hτT)).trans
          (convexHull_mono (Finset.coe_subset.mpr hVV'))
  obtain ⟨V, hS₀V, hVne, hV, hcov⟩ := hind Finset.univ
  refine ⟨convexHull ℝ (V : Set (Space d)), ⟨V, hVne, rfl⟩,
    convexHull_mono (Finset.coe_subset.mpr (hSS₀.trans hS₀V)), Set.Subset.antisymm ?_ ?_⟩
  · rw [negativePolar_convexHull]
    exact convexHull_min (fun x hx y hy => hV x hx y hy)
      (by
        have hEq : negativePolar c (V : Set (Space d)) =
            ⋂ x ∈ (V : Set (Space d)), {y | -c ≤ ⟪y, x⟫_ℝ} := by ext y; simp [negativePolar]
        exact hEq ▸ convex_iInter₂ fun x _ => convex_halfspace x (-c))
  · rw [negativePolar_convexHull]
    intro y hy
    let σ : Fin d → Bool := fun k => decide (0 ≤ y.ofLp k)
    have hyσ : y ∈ orthant σ := fun k => by
      simp only [signVec, EuclideanSpace.inner_single_right, RCLike.conj_to_real, σ]
      by_cases h : 0 ≤ y.ofLp k
      · simp [h]
      · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]; linarith
    exact hcov σ (Finset.mem_univ σ) ⟨hy, hyσ⟩
