import OMAStatements.S_mo_66904

namespace MO66904Proof

open OMA.S_mo_66904
open MeasureTheory
open scoped BigOperators RealInnerProductSpace

universe u v

section BasicHelpers

lemma pi_eq_sum_single {d : ℕ} (w : Fin d → ℝ) :
    w = ∑ i : Fin d, w i • Pi.single i (1 : ℝ) := by
  ext j
  simp [Pi.single_apply]

lemma linearMap_apply_eq_sum {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : (Fin d → ℝ) →ₗ[ℝ] E) (w : Fin d → ℝ) :
    T w = ∑ i : Fin d, w i • T (Pi.single i 1) := by
  conv_lhs => rw [pi_eq_sum_single w]
  simp [map_sum, map_smul]

lemma stdBasis_isParsevalFrame (d : ℕ) :
    IsParsevalFrame (fun k : Fin d => Pi.single k (1 : ℝ)) := by
  intro i j
  simp [Pi.single_apply]

lemma integral_count_fintype {N : ℕ} (f : Fin N → ℝ) :
    ∫ k, f k ∂(Measure.count : Measure (Fin N)) = ∑ k : Fin N, f k := by
  rw [integral_fintype (Integrable.of_finite)]
  simp [Measure.real]

lemma isParsevalFrame_to_isL2Isometry {d N : ℕ} {v : Fin N → Fin d → ℝ}
    (hv : IsParsevalFrame v) :
    IsL2Isometry (Measure.count : Measure (Fin N)) v := by
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · have hmeas : AEStronglyMeasurable (fun k : Fin N => v k i) Measure.count :=
      (measurable_of_countable _).aestronglyMeasurable
    have hbd : ∃ C : ℝ, ∀ k : Fin N, ‖v k i‖ ≤ C := by
      refine ⟨∑ k : Fin N, ‖v k i‖, fun k => ?_⟩
      exact Finset.single_le_sum (f := fun j : Fin N => ‖v j i‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ k)
    rcases hbd with ⟨C, hC⟩
    have htop : MemLp (fun k : Fin N => v k i) ⊤ (Measure.count : Measure (Fin N)) :=
      memLp_top_of_bound hmeas C (Filter.Eventually.of_forall hC)
    exact htop.mono_exponent le_top
  · rw [integral_count_fintype]
    exact hv i j

lemma isL2Isometry_integrable_mul {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {μ : Measure Ω} {F : Ω → Fin d → ℝ} (hF : IsL2Isometry μ F) (i j : Fin d) :
    Integrable (fun ω => F ω i * F ω j) μ :=
  (hF.1 i).integrable_mul (hF.1 j)

lemma isL2Isometry_integrable_norm_sq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Ω} {F : Ω → Fin d → ℝ} (hF : IsL2Isometry μ F)
    (T : (Fin d → ℝ) →ₗ[ℝ] E) :
    Integrable (fun ω => ‖T (F ω)‖ ^ 2) μ := by
  have hmeas_T : AEStronglyMeasurable (fun ω => T (F ω)) μ := by
    have hfun : (fun ω => T (F ω)) = fun ω => ∑ i : Fin d, F ω i • T (Pi.single i 1) := by
      ext ω; exact linearMap_apply_eq_sum T (F ω)
    rw [hfun]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ =>
      (hF.1 i).aestronglyMeasurable.smul_const (T (Pi.single i 1))
  have hmeas : AEStronglyMeasurable (fun ω => ‖T (F ω)‖ ^ 2) μ :=
    hmeas_T.norm.pow 2
  have hdom_int : Integrable
      (fun ω => (d : ℝ) * ∑ i : Fin d, (F ω i * F ω i) * ‖T (Pi.single i 1)‖ ^ 2) μ := by
    refine Integrable.const_mul ?_ (d : ℝ)
    refine integrable_finsetSum Finset.univ fun i _ => ?_
    exact (isL2Isometry_integrable_mul hF i i).mul_const _
  refine hdom_int.mono' hmeas (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 : ‖T (F ω)‖ ≤ ∑ i : Fin d, |F ω i| * ‖T (Pi.single i 1)‖ := by
    rw [linearMap_apply_eq_sum]
    calc ‖∑ i : Fin d, F ω i • T (Pi.single i 1)‖
        ≤ ∑ i : Fin d, ‖F ω i • T (Pi.single i 1)‖ := norm_sum_le _ _
      _ = ∑ i : Fin d, |F ω i| * ‖T (Pi.single i 1)‖ := by
          congr 1; ext i; rw [norm_smul, Real.norm_eq_abs]
  have h2 : ‖T (F ω)‖ ^ 2 ≤ (∑ i : Fin d, |F ω i| * ‖T (Pi.single i 1)‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (T (F ω))]) h1
  have h3 : (∑ i : Fin d, |F ω i| * ‖T (Pi.single i 1)‖) ^ 2 ≤
      (Finset.univ : Finset (Fin d)).card *
        ∑ i : Fin d, (|F ω i| * ‖T (Pi.single i 1)‖) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have h4 : ∑ i : Fin d, (|F ω i| * ‖T (Pi.single i 1)‖) ^ 2 =
      ∑ i : Fin d, (F ω i * F ω i) * ‖T (Pi.single i 1)‖ ^ 2 := by
    congr 1; ext i; rw [mul_pow, sq_abs, sq]
  simpa [h4] using h2.trans h3

end BasicHelpers

section WeakDuality

lemma weak_duality_measure {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Ω} {F : Ω → Fin d → ℝ} (hF : IsL2Isometry μ F)
    (T : (Fin d → ℝ) →ₗ[ℝ] E)
    {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : ∀ w : Fin d → ℝ, ∑ i : Fin d, ∑ j : Fin d, M i j * w i * w j ≤ ‖T w‖ ^ 2) :
    M.trace ≤ ∫ ω, ‖T (F ω)‖ ^ 2 ∂μ := by
  have hint_lhs : Integrable
      (fun ω => ∑ i : Fin d, ∑ j : Fin d, M i j * (F ω i * F ω j)) μ := by
    refine integrable_finsetSum Finset.univ fun i _ => ?_
    refine integrable_finsetSum Finset.univ fun j _ => ?_
    exact (isL2Isometry_integrable_mul hF i j).const_mul (M i j)
  have hint_rhs : Integrable (fun ω => ‖T (F ω)‖ ^ 2) μ :=
    isL2Isometry_integrable_norm_sq hF T
  have hle : ∫ ω, (∑ i : Fin d, ∑ j : Fin d, M i j * (F ω i * F ω j)) ∂μ ≤
      ∫ ω, ‖T (F ω)‖ ^ 2 ∂μ := by
    refine integral_mono hint_lhs hint_rhs fun ω => ?_
    have hω := hM (F ω)
    simpa [mul_assoc] using hω
  have hcalc : ∫ ω, (∑ i : Fin d, ∑ j : Fin d, M i j * (F ω i * F ω j)) ∂μ = M.trace := by
    rw [integral_finsetSum Finset.univ (fun i _ =>
      integrable_finsetSum Finset.univ (fun j _ =>
        (isL2Isometry_integrable_mul hF i j).const_mul (M i j)))]
    have hinner : ∀ i : Fin d,
        ∫ ω, (∑ j : Fin d, M i j * (F ω i * F ω j)) ∂μ = M i i := by
      intro i
      rw [integral_finsetSum Finset.univ (fun j _ =>
        (isL2Isometry_integrable_mul hF i j).const_mul (M i j))]
      calc ∑ j : Fin d, ∫ ω, M i j * (F ω i * F ω j) ∂μ
          = ∑ j : Fin d, M i j * ∫ ω, F ω i * F ω j ∂μ := by
              congr 1; ext j; exact integral_const_mul _ _
        _ = ∑ j : Fin d, M i j * (if i = j then (1 : ℝ) else 0) := by
              congr 1; ext j; rw [hF.2 i j]
        _ = M i i := by simp
    simp [hinner, Matrix.trace, Matrix.diag]
  linarith

lemma weak_duality_frame {d N : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : Fin N → Fin d → ℝ} (hv : IsParsevalFrame v)
    (T : (Fin d → ℝ) →ₗ[ℝ] E)
    {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : ∀ w : Fin d → ℝ, ∑ i : Fin d, ∑ j : Fin d, M i j * w i * w j ≤ ‖T w‖ ^ 2) :
    M.trace ≤ ∑ k : Fin N, ‖T (v k)‖ ^ 2 := by
  have h := weak_duality_measure (isParsevalFrame_to_isL2Isometry hv) T hM
  rwa [integral_count_fintype] at h

lemma frameSet_nonempty {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : (Fin d → ℝ) →ₗ[ℝ] E) :
    {s : ℝ | ∃ (N : ℕ) (v : Fin N → Fin d → ℝ),
      IsParsevalFrame v ∧ s = ∑ k : Fin N, ‖T (v k)‖ ^ 2}.Nonempty :=
  ⟨∑ k : Fin d, ‖T (Pi.single k 1)‖ ^ 2, d, fun k => Pi.single k 1,
    stdBasis_isParsevalFrame d, rfl⟩

lemma frameSet_bddBelow {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : (Fin d → ℝ) →ₗ[ℝ] E) :
    BddBelow {s : ℝ | ∃ (N : ℕ) (v : Fin N → Fin d → ℝ),
      IsParsevalFrame v ∧ s = ∑ k : Fin N, ‖T (v k)‖ ^ 2} := by
  refine ⟨0, ?_⟩
  rintro s ⟨N, v, _, rfl⟩
  exact Finset.sum_nonneg fun k _ => sq_nonneg _

lemma infL2Sq_nonneg {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : (Fin d → ℝ) →ₗ[ℝ] E) : 0 ≤ infL2Sq T := by
  refine le_csInf (frameSet_nonempty T) ?_
  rintro s ⟨N, v, _, rfl⟩
  exact Finset.sum_nonneg fun k _ => sq_nonneg _

lemma infL2Sq_le_frame {d N : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : (Fin d → ℝ) →ₗ[ℝ] E) {v : Fin N → Fin d → ℝ} (hv : IsParsevalFrame v) :
    infL2Sq T ≤ ∑ k : Fin N, ‖T (v k)‖ ^ 2 :=
  csInf_le (frameSet_bddBelow T) ⟨N, v, hv, rfl⟩

lemma dualSet_nonempty {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : (Fin d → ℝ) →ₗ[ℝ] E) :
    {t : ℝ | ∃ M : Matrix (Fin d) (Fin d) ℝ, M.IsSymm ∧
      (∀ w : Fin d → ℝ, ∑ i : Fin d, ∑ j : Fin d, M i j * w i * w j ≤ ‖T w‖ ^ 2) ∧
      t = M.trace}.Nonempty := by
  refine ⟨0, 0, Matrix.isSymm_zero, fun w => ?_, by simp⟩
  simp

lemma dualSet_bddAbove {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : (Fin d → ℝ) →ₗ[ℝ] E) :
    BddAbove {t : ℝ | ∃ M : Matrix (Fin d) (Fin d) ℝ, M.IsSymm ∧
      (∀ w : Fin d → ℝ, ∑ i : Fin d, ∑ j : Fin d, M i j * w i * w j ≤ ‖T w‖ ^ 2) ∧
      t = M.trace} := by
  refine ⟨∑ k : Fin d, ‖T (Pi.single k 1)‖ ^ 2, ?_⟩
  rintro t ⟨M, _, hM, rfl⟩
  exact weak_duality_frame (stdBasis_isParsevalFrame d) T hM

lemma le_dualSupSq {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : (Fin d → ℝ) →ₗ[ℝ] E) {M : Matrix (Fin d) (Fin d) ℝ}
    (hSymm : M.IsSymm)
    (hM : ∀ w : Fin d → ℝ, ∑ i : Fin d, ∑ j : Fin d, M i j * w i * w j ≤ ‖T w‖ ^ 2) :
    M.trace ≤ dualSupSq T :=
  le_csSup (dualSet_bddAbove T) ⟨M, hSymm, hM, rfl⟩

lemma dualSupSq_le_integral {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Ω} {F : Ω → Fin d → ℝ} (hF : IsL2Isometry μ F)
    (T : (Fin d → ℝ) →ₗ[ℝ] E) :
    dualSupSq T ≤ ∫ ω, ‖T (F ω)‖ ^ 2 ∂μ := by
  refine csSup_le (dualSet_nonempty T) ?_
  rintro t ⟨M, _, hM, rfl⟩
  exact weak_duality_measure hF T hM

lemma dualSupSq_le_infL2Sq {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : (Fin d → ℝ) →ₗ[ℝ] E) :
    dualSupSq T ≤ infL2Sq T := by
  refine le_csInf (frameSet_nonempty T) ?_
  rintro s ⟨N, v, hv, rfl⟩
  have h := dualSupSq_le_integral (isParsevalFrame_to_isL2Isometry hv) T
  rwa [integral_count_fintype] at h

end WeakDuality

section StrongDuality

private abbrev MatSpace (d : ℕ) := (Fin d → Fin d → ℝ) × ℝ

private def matTrace {d : ℕ} (X : Fin d → Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, X i i

private def matOne {d : ℕ} : Fin d → Fin d → ℝ :=
  fun i j => if i = j then 1 else 0

private def matSingle {d : ℕ} (i j : Fin d) : Fin d → Fin d → ℝ :=
  fun a b => if a = i ∧ b = j then 1 else 0

private def unitSphereL2 (d : ℕ) : Set (Fin d → ℝ) :=
  {u | ∑ i : Fin d, (u i) ^ 2 = 1}

private noncomputable def rankOneLift {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : (Fin d → ℝ) →ₗ[ℝ] E) (u : Fin d → ℝ) : MatSpace d :=
  (fun i j => u i * u j, ‖T u‖ ^ 2)

private lemma isCompact_unitSphereL2 (d : ℕ) : IsCompact (unitSphereL2 d) := by
  have hclosed : IsClosed (unitSphereL2 d) := by
    have hcont : Continuous (fun u : Fin d → ℝ => ∑ i : Fin d, (u i) ^ 2) :=
      continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).pow 2
    exact isClosed_eq hcont continuous_const
  have hbdd : Bornology.IsBounded (unitSphereL2 d) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun u hu => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hsq : (u i) ^ 2 ≤ 1 := by
      have hle : (u i) ^ 2 ≤ ∑ j : Fin d, (u j) ^ 2 :=
        Finset.single_le_sum (f := fun j : Fin d => (u j) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      linarith [show ∑ j : Fin d, (u j) ^ 2 = 1 from hu]
    have habs : |u i| ≤ 1 := by nlinarith [sq_abs (u i), abs_nonneg (u i)]
    simpa [Real.norm_eq_abs] using habs
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

private lemma continuous_rankOneLift {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : (Fin d → ℝ) →ₗ[ℝ] E) : Continuous (rankOneLift T) := by
  refine Continuous.prodMk ?_ ?_
  · refine continuous_pi fun i => continuous_pi fun j => ?_
    exact (continuous_apply i).mul (continuous_apply j)
  · exact (LinearMap.continuous_of_finiteDimensional T).norm.pow 2

/-- Compactness of the convex hull of a compact set in a finite-dimensional real normed space
via Carathéodory's theorem. -/
private lemma isCompact_convexHull_of_isCompact {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {A : Set V} (hA : IsCompact A) : IsCompact (convexHull ℝ A) := by
  by_cases hAne : A.Nonempty
  · rcases hAne with ⟨a₀, ha₀⟩
    let m : ℕ := Module.finrank ℝ V + 1
    let Δ : Set (Fin m → ℝ) := {w | (∀ k, 0 ≤ w k) ∧ ∑ k : Fin m, w k = 1}
    have hΔ_closed : IsClosed Δ := by
      have h1 : IsClosed (⋂ k : Fin m, {w : Fin m → ℝ | 0 ≤ w k}) :=
        isClosed_iInter fun k => isClosed_le continuous_const (continuous_apply k)
      have h2 : IsClosed {w : Fin m → ℝ | ∑ k : Fin m, w k = 1} :=
        isClosed_eq
          (continuous_finsetSum Finset.univ fun k _ => continuous_apply k) continuous_const
      have hΔ_eq : Δ = (⋂ k : Fin m, {w : Fin m → ℝ | 0 ≤ w k}) ∩
          {w : Fin m → ℝ | ∑ k : Fin m, w k = 1} := by
        ext w; simp [Δ]
      rw [hΔ_eq]
      exact h1.inter h2
    have hΔ_bdd : Bornology.IsBounded Δ := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨1, fun w hw => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro k
      have hle : w k ≤ ∑ j : Fin m, w j :=
        Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ k)
      rw [hw.2] at hle
      rw [Real.norm_eq_abs, abs_of_nonneg (hw.1 k)]
      exact hle
    have hΔ_comp : IsCompact Δ := Metric.isCompact_of_isClosed_isBounded hΔ_closed hΔ_bdd
    have hAm_comp : IsCompact (Set.univ.pi fun _ : Fin m => A) :=
      isCompact_univ_pi fun _ => hA
    let f : (Fin m → ℝ) × (Fin m → V) → V := fun p => ∑ k : Fin m, p.1 k • p.2 k
    have hf_cont : Continuous f :=
      continuous_finsetSum Finset.univ fun k _ =>
        ((continuous_apply k).comp continuous_fst).smul ((continuous_apply k).comp continuous_snd)
    have himg : f '' (Δ ×ˢ Set.univ.pi fun _ : Fin m => A) = convexHull ℝ A := by
      apply Set.Subset.antisymm
      · rintro _ ⟨⟨w, z⟩, ⟨hw, hz⟩, rfl⟩
        exact (convex_convexHull ℝ A).sum_mem (fun k _ => hw.1 k) hw.2
          (fun k _ => subset_convexHull ℝ A (hz k (Set.mem_univ k)))
      · intro x hx
        rw [convexHull_eq_union] at hx
        simp only [exists_prop, Set.mem_iUnion] at hx
        rcases hx with ⟨t, ht_sub, ht_ind, hx_hull⟩
        have ht_card : t.card ≤ m := by
          by_cases hte : t.Nonempty
          · have : Nonempty t := ⟨⟨hte.choose, hte.choose_spec⟩⟩
            have h1 := ht_ind.finrank_vectorSpan_add_one
            have h2 := Submodule.finrank_le (vectorSpan ℝ (Set.range ((↑) : t → V)))
            rw [Fintype.card_coe] at h1
            dsimp [m]
            omega
          · rw [Finset.not_nonempty_iff_eq_empty.mp hte]
            exact Nat.zero_le m
        rw [t.convexHull_eq] at hx_hull
        rcases hx_hull with ⟨w, hw_nn, hw_sum, hx_eq⟩
        let e : t ≃ Fin t.card := t.equivFin
        let w' : Fin m → ℝ := fun k =>
          if h : k.1 < t.card then w (e.symm ⟨k.1, h⟩).1 else 0
        let z' : Fin m → V := fun k =>
          if h : k.1 < t.card then (e.symm ⟨k.1, h⟩).1 else a₀
        refine ⟨(w', z'), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
        · intro k
          dsimp [w']
          split_ifs with h
          · exact hw_nn _ (e.symm ⟨k.1, h⟩).2
          · exact le_refl 0
        · have hsum_split : ∑ k : Fin m, w' k = ∑ j : Fin t.card, w (e.symm j).1 := by
            have h1 : ∑ k : Fin m, w' k =
                ∑ k ∈ Finset.univ.filter (fun k : Fin m => k.1 < t.card), w' k := by
              symm
              refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
              simp [w', hk]
            rw [h1]
            refine Finset.sum_bij (fun k hk => ⟨k.1, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro a₁ _ a₂ _ h; exact Fin.ext (Fin.mk.inj h)
            · intro j _
              refine ⟨⟨j.1, lt_of_lt_of_le j.2 ht_card⟩, ?_, by ext; rfl⟩
              simp [j.2]
            · intro k hk
              have hlt : k.1 < t.card := (Finset.mem_filter.mp hk).2
              simp [w', hlt]
          rw [hsum_split]
          calc ∑ j : Fin t.card, w (e.symm j).1
              = ∑ y : t, w y.1 := Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
            _ = ∑ y ∈ t, w y := Finset.sum_attach t w
            _ = 1 := hw_sum
        · intro k _
          dsimp [z']
          split_ifs with h
          · exact ht_sub (e.symm ⟨k.1, h⟩).2
          · exact ha₀
        · dsimp [f]
          have hsum_split : ∑ k : Fin m, w' k • z' k =
              ∑ j : Fin t.card, w (e.symm j).1 • (e.symm j).1 := by
            have h1 : ∑ k : Fin m, w' k • z' k =
                ∑ k ∈ Finset.univ.filter (fun k : Fin m => k.1 < t.card), w' k • z' k := by
              symm
              refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
              simp [w', hk]
            rw [h1]
            refine Finset.sum_bij (fun k hk => ⟨k.1, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro a₁ _ a₂ _ h; exact Fin.ext (Fin.mk.inj h)
            · intro j _
              refine ⟨⟨j.1, lt_of_lt_of_le j.2 ht_card⟩, ?_, by ext; rfl⟩
              simp [j.2]
            · intro k hk
              have hlt : k.1 < t.card := (Finset.mem_filter.mp hk).2
              simp [w', z', hlt]
          rw [hsum_split]
          calc ∑ j : Fin t.card, w (e.symm j).1 • (e.symm j).1
              = ∑ y : t, w y.1 • y.1 := Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
            _ = ∑ y ∈ t, w y • y := Finset.sum_attach t (fun y => w y • y)
            _ = t.centerMass w id := (t.centerMass_eq_of_sum_1 id hw_sum).symm
            _ = x := hx_eq
    rw [← himg]
    exact (hΔ_comp.prod hAm_comp).image hf_cont
  · rw [Set.not_nonempty_iff_eq_empty.mp hAne, convexHull_empty]
    exact isCompact_empty

private lemma convex_cone_of_convex {V : Type*} [AddCommGroup V] [Module ℝ V]
    {C : Set V} (hC : Convex ℝ C) (hCne : C.Nonempty) :
    Convex ℝ {p : V | ∃ c : ℝ, 0 ≤ c ∧ ∃ q ∈ C, p = c • q} := by
  rintro _ ⟨c₁, hc₁, q₁, hq₁, rfl⟩ _ ⟨c₂, hc₂, q₂, hq₂, rfl⟩ a b ha hb hab
  by_cases hsum : a * c₁ + b * c₂ = 0
  · have h1 : a * c₁ = 0 := by nlinarith
    have h2 : b * c₂ = 0 := by nlinarith
    rcases hCne with ⟨q₀, hq₀⟩
    refine ⟨0, le_refl 0, q₀, hq₀, ?_⟩
    simp [smul_smul, h1, h2]
  · have hpos : 0 < a * c₁ + b * c₂ := lt_of_le_of_ne (by nlinarith) (Ne.symm hsum)
    set c := a * c₁ + b * c₂
    refine ⟨c, le_of_lt hpos, (a * c₁ / c) • q₁ + (b * c₂ / c) • q₂, ?_, ?_⟩
    · refine hC hq₁ hq₂ (div_nonneg (mul_nonneg ha hc₁) (le_of_lt hpos))
        (div_nonneg (mul_nonneg hb hc₂) (le_of_lt hpos)) ?_
      rw [← add_div, div_self (ne_of_gt hpos)]
    · rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
        mul_div_cancel₀ _ (ne_of_gt hpos), mul_div_cancel₀ _ (ne_of_gt hpos)]

private lemma trace_eq_one_of_mem_C {d : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : (Fin d → ℝ) →ₗ[ℝ] E) {q : MatSpace d}
    (hq : q ∈ convexHull ℝ (rankOneLift T '' unitSphereL2 d)) :
    matTrace q.1 = 1 := by
  have hsub : rankOneLift T '' unitSphereL2 d ⊆ {p : MatSpace d | matTrace p.1 = 1} := by
    rintro _ ⟨u, hu, rfl⟩
    change ∑ i : Fin d, u i * u i = 1
    have hsq : ∑ i : Fin d, u i * u i = ∑ i : Fin d, (u i) ^ 2 := by
      congr 1; ext i; ring
    rw [hsq]
    exact hu
  have hconv : Convex ℝ {p : MatSpace d | matTrace p.1 = 1} := by
    intro p₁ hp₁ p₂ hp₂ a b _ _ hab
    change ∑ i : Fin d, (a * p₁.1 i i + b * p₂.1 i i) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [show ∑ i : Fin d, p₁.1 i i = 1 from hp₁, show ∑ i : Fin d, p₂.1 i i = 1 from hp₂]
    linarith
  exact convexHull_min hsub hconv hq

private lemma isClosed_cone_of_compact_trace_one {d : ℕ}
    {C : Set (MatSpace d)}
    (hCcomp : IsCompact C) (hCtr : ∀ q ∈ C, matTrace q.1 = 1) :
    IsClosed {p : MatSpace d | ∃ c : ℝ, 0 ≤ c ∧ ∃ q ∈ C, p = c • q} := by
  let K := {p : MatSpace d | ∃ c : ℝ, 0 ≤ c ∧ ∃ q ∈ C, p = c • q}
  change IsClosed K
  refine IsSeqClosed.isClosed ?_
  intro seq p hseq htend
  choose c hc q hq hseq_eq using hseq
  have htr_cont : Continuous (fun x : MatSpace d => matTrace x.1) := by
    unfold matTrace
    exact continuous_finsetSum Finset.univ fun i _ =>
      (continuous_apply i).comp ((continuous_apply i).comp continuous_fst)
  have htr_seq : ∀ n, matTrace (seq n).1 = c n := by
    intro n
    rw [hseq_eq n]
    have hqn : ∑ i : Fin d, (q n).1 i i = 1 := hCtr (q n) (hq n)
    change ∑ i : Fin d, c n * (q n).1 i i = c n
    rw [← Finset.mul_sum, hqn, mul_one]
  have hc_tend : Filter.Tendsto c Filter.atTop (nhds (matTrace p.1)) := by
    have h1 := (htr_cont.tendsto p).comp htend
    have heq : ((fun x : MatSpace d => matTrace x.1) ∘ seq) = c := funext htr_seq
    rwa [heq] at h1
  have hp_nonneg : 0 ≤ matTrace p.1 :=
    ge_of_tendsto' hc_tend hc
  rcases hCcomp.tendsto_subseq hq with ⟨q₀, hq₀, φ, hφ_mono, hq_tend⟩
  have hsub_tend : Filter.Tendsto (fun n => seq (φ n)) Filter.atTop (nhds (matTrace p.1 • q₀)) := by
    have h1 : Filter.Tendsto (fun n => c (φ n) • q (φ n)) Filter.atTop
        (nhds (matTrace p.1 • q₀)) :=
      (hc_tend.comp hφ_mono.tendsto_atTop).smul hq_tend
    simpa [hseq_eq] using h1
  have hsub_tend' : Filter.Tendsto (fun n => seq (φ n)) Filter.atTop (nhds p) :=
    htend.comp hφ_mono.tendsto_atTop
  have hp_eq : p = matTrace p.1 • q₀ := tendsto_nhds_unique hsub_tend' hsub_tend
  exact ⟨matTrace p.1, hp_nonneg, q₀, hq₀, hp_eq⟩

private lemma mem_K_one_iff {d : ℕ} (hd : 0 < d) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : (Fin d → ℝ) →ₗ[ℝ] E) (s : ℝ) :
    ((matOne : Fin d → Fin d → ℝ), s) ∈
      {p : MatSpace d |
        ∃ c : ℝ, 0 ≤ c ∧ ∃ q ∈ convexHull ℝ (rankOneLift T '' unitSphereL2 d), p = c • q} ↔
    ∃ (N : ℕ) (v : Fin N → Fin d → ℝ),
      IsParsevalFrame v ∧ s = ∑ k : Fin N, ‖T (v k)‖ ^ 2 := by
  let C := convexHull ℝ (rankOneLift T '' unitSphereL2 d)
  constructor
  · rintro ⟨c, hc, q, hq, heq⟩
    have hc_eq : c = (d : ℝ) := by
      have h1 : matTrace ((matOne : Fin d → Fin d → ℝ), s).1 = matTrace (c • q).1 := by
        rw [heq]
      have hq1 : ∑ i : Fin d, q.1 i i = 1 := trace_eq_one_of_mem_C T hq
      change ∑ i : Fin d, (if i = i then (1 : ℝ) else 0) = ∑ i : Fin d, c * q.1 i i at h1
      rw [← Finset.mul_sum, hq1, mul_one] at h1
      simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one] at h1
      exact h1.symm
    rw [convexHull_eq] at hq
    rcases hq with ⟨ι, t, w, z, hw_nonneg, hw_sum, hz_mem, hq_eq⟩
    have hz_lift : ∀ k ∈ t, ∃ u ∈ unitSphereL2 d, rankOneLift T u = z k :=
      fun k hk => hz_mem k hk
    choose u hu_mem hu_eq using fun k : {x // x ∈ t} => hz_lift k.1 k.2
    let e := t.equivFin
    let N := t.card
    let w' : Fin N → ℝ := fun k => w (e.symm k).1
    let u' : Fin N → Fin d → ℝ := fun k => u (e.symm k)
    let v : Fin N → Fin d → ℝ := fun k => Real.sqrt ((d : ℝ) * w' k) • u' k
    have hw'_nonneg : ∀ k : Fin N, 0 ≤ w' k := fun k => hw_nonneg _ (e.symm k).2
    have hq_sum : q = ∑ k : Fin N, w' k • rankOneLift T (u' k) := by
      rw [← hq_eq, Finset.centerMass_eq_of_sum_1 _ _ hw_sum]
      rw [← Finset.sum_attach (s := t)]
      refine Fintype.sum_equiv e _ _ fun x => ?_
      simp [w', u', hu_eq]
    have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    have hprod_eq : ((matOne : Fin d → Fin d → ℝ), s) =
        ∑ k : Fin N, ((d : ℝ) * w' k) • rankOneLift T (u' k) := by
      rw [heq, hc_eq, hq_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_smul]
    refine ⟨N, v, ?_, ?_⟩
    · intro i j
      have hij := congr_arg (fun p : MatSpace d => p.1 i j) hprod_eq
      simp only [matOne, Prod.fst_sum, Finset.sum_apply, Prod.smul_fst,
        Pi.smul_apply, smul_eq_mul, rankOneLift] at hij
      rw [hij]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [v, Pi.smul_apply, smul_eq_mul]
      have hsq : Real.sqrt ((d : ℝ) * w' k) * Real.sqrt ((d : ℝ) * w' k) = (d : ℝ) * w' k :=
        Real.mul_self_sqrt (mul_nonneg hd_nonneg (hw'_nonneg k))
      calc Real.sqrt ((d : ℝ) * w' k) * u' k i * (Real.sqrt ((d : ℝ) * w' k) * u' k j)
          = (Real.sqrt ((d : ℝ) * w' k) * Real.sqrt ((d : ℝ) * w' k)) * (u' k i * u' k j) := by ring
        _ = (d : ℝ) * w' k * (u' k i * u' k j) := by rw [hsq]
    · have hs := congr_arg Prod.snd hprod_eq
      simp only [Prod.snd_sum, Prod.smul_snd, smul_eq_mul, rankOneLift] at hs
      rw [hs]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [v, map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        Real.sq_sqrt (mul_nonneg hd_nonneg (hw'_nonneg k))]
  · rintro ⟨N, v, hv, rfl⟩
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    let r : Fin N → ℝ := fun k => ∑ i : Fin d, (v k i) ^ 2
    have hr_nonneg : ∀ k : Fin N, 0 ≤ r k := fun k =>
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have hr_sum : ∑ k : Fin N, r k = (d : ℝ) := by
      calc ∑ k : Fin N, ∑ i : Fin d, (v k i) ^ 2
          = ∑ i : Fin d, ∑ k : Fin N, v k i * v k i := by
              rw [Finset.sum_comm]
              congr 1; ext i; congr 1; ext k; ring
        _ = ∑ i : Fin d, (1 : ℝ) := by
              congr 1; ext i; simpa using hv i i
        _ = (d : ℝ) := by simp
    let S : Finset (Fin N) := Finset.univ.filter (fun k => r k ≠ 0)
    have hzero : ∀ k : Fin N, r k = 0 → v k = 0 := by
      intro k hk
      ext i
      simp only [Pi.zero_apply]
      have hle : (v k i) ^ 2 ≤ r k :=
        Finset.single_le_sum (f := fun j : Fin d => (v k j) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      nlinarith [sq_nonneg (v k i)]
    let w : Fin N → ℝ := fun k => r k / (d : ℝ)
    let u : Fin N → Fin d → ℝ := fun k => (Real.sqrt (r k))⁻¹ • v k
    have hw_nonneg : ∀ k ∈ S, 0 ≤ w k := fun k _ =>
      div_nonneg (hr_nonneg k) (le_of_lt hd_pos)
    have hw_sum : ∑ k ∈ S, w k = 1 := by
      have hS_sum : ∑ k ∈ S, r k = ∑ k : Fin N, r k := by
        refine Finset.sum_subset (Finset.subset_univ S) fun k _ hk => ?_
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk
        exact hk
      calc ∑ k ∈ S, r k / (d : ℝ)
          = (∑ k ∈ S, r k) / (d : ℝ) := (Finset.sum_div _ _ _).symm
        _ = (d : ℝ) / (d : ℝ) := by rw [hS_sum, hr_sum]
        _ = 1 := div_self (ne_of_gt hd_pos)
    have hu_mem : ∀ k ∈ S, rankOneLift T (u k) ∈ C := by
      intro k hk
      refine subset_convexHull ℝ _ ⟨u k, ?_, rfl⟩
      have hr_pos : 0 < r k := lt_of_le_of_ne (hr_nonneg k) (Ne.symm (Finset.mem_filter.mp hk).2)
      change ∑ i : Fin d, ((Real.sqrt (r k))⁻¹ * v k i) ^ 2 = 1
      calc ∑ i : Fin d, ((Real.sqrt (r k))⁻¹ * v k i) ^ 2
          = ((Real.sqrt (r k))⁻¹) ^ 2 * ∑ i : Fin d, (v k i) ^ 2 := by
              rw [Finset.mul_sum]; congr 1; ext i; ring
        _ = (r k)⁻¹ * r k := by
              rw [inv_pow, Real.sq_sqrt (le_of_lt hr_pos)]
        _ = 1 := inv_mul_cancel₀ (ne_of_gt hr_pos)
    have hq_mem : (∑ k ∈ S, w k • rankOneLift T (u k)) ∈ C :=
      (convex_convexHull ℝ _).sum_mem hw_nonneg hw_sum hu_mem
    refine ⟨(d : ℝ), le_of_lt hd_pos, ∑ k ∈ S, w k • rankOneLift T (u k), hq_mem, ?_⟩
    rw [Finset.smul_sum]
    have hterm : ∀ k ∈ S,
        (d : ℝ) • (w k • rankOneLift T (u k)) =
          ((fun i j => v k i * v k j), ‖T (v k)‖ ^ 2) := by
      intro k hk
      have hr_pos : 0 < r k := lt_of_le_of_ne (hr_nonneg k) (Ne.symm (Finset.mem_filter.mp hk).2)
      have hdw : (d : ℝ) * w k = r k := mul_div_cancel₀ (r k) (ne_of_gt hd_pos)
      rw [smul_smul, hdw]
      apply Prod.ext
      · ext i j
        simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, rankOneLift, u]
        have hinv : r k * ((Real.sqrt (r k))⁻¹ * (Real.sqrt (r k))⁻¹) = 1 := by
          rw [← mul_inv, Real.mul_self_sqrt (le_of_lt hr_pos), mul_inv_cancel₀ (ne_of_gt hr_pos)]
        calc r k * ((Real.sqrt (r k))⁻¹ * v k i * ((Real.sqrt (r k))⁻¹ * v k j))
            = (r k * ((Real.sqrt (r k))⁻¹ * (Real.sqrt (r k))⁻¹)) * (v k i * v k j) := by ring
          _ = v k i * v k j := by rw [hinv, one_mul]
      · simp only [Prod.smul_snd, smul_eq_mul, rankOneLift, u, map_smul, norm_smul,
          Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, Real.sq_sqrt (le_of_lt hr_pos)]
        rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hr_pos), one_mul]
    rw [Finset.sum_congr rfl hterm]
    apply Prod.ext
    · ext i j
      simp only [matOne, Prod.fst_sum, Finset.sum_apply]
      rw [← hv i j]
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun k _ hk => ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk
      rw [hzero k hk]
      simp
    · simp only [Prod.snd_sum]
      symm
      refine Finset.sum_subset (Finset.subset_univ S) fun k _ hk => ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk
      rw [hzero k hk]
      simp

private lemma strong_duality_pos {d : ℕ} (hd : 0 < d) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : (Fin d → ℝ) →ₗ[ℝ] E) :
    infL2Sq T = dualSupSq T ∧
    ∃ (N : ℕ) (v : Fin N → Fin d → ℝ),
      IsParsevalFrame v ∧ ∑ k : Fin N, ‖T (v k)‖ ^ 2 = infL2Sq T := by
  let C : Set (MatSpace d) := convexHull ℝ (rankOneLift T '' unitSphereL2 d)
  let K : Set (MatSpace d) := {p | ∃ c : ℝ, 0 ≤ c ∧ ∃ q ∈ C, p = c • q}
  have hCne : C.Nonempty := by
    let e0 : Fin d → ℝ := Pi.single (⟨0, hd⟩ : Fin d) (1 : ℝ)
    have he0 : e0 ∈ unitSphereL2 d := by
      change ∑ i : Fin d, (e0 i) ^ 2 = 1
      simp [e0, Pi.single_apply]
    exact ⟨rankOneLift T e0, subset_convexHull ℝ _ ⟨e0, he0, rfl⟩⟩
  have hCcomp : IsCompact C :=
    isCompact_convexHull_of_isCompact
      ((isCompact_unitSphereL2 d).image (continuous_rankOneLift T))
  have hKconv : Convex ℝ K := convex_cone_of_convex (convex_convexHull ℝ _) hCne
  have hKclosed : IsClosed K :=
    isClosed_cone_of_compact_trace_one hCcomp (fun q hq => trace_eq_one_of_mem_C T hq)
  have hK_zero : (0 : MatSpace d) ∈ K := by
    rcases hCne with ⟨q₀, hq₀⟩
    exact ⟨0, le_refl 0, q₀, hq₀, by simp⟩
  have hK_smul : ∀ (a : ℝ), 0 ≤ a → ∀ p ∈ K, a • p ∈ K := by
    rintro a ha _ ⟨c, hc, q, hq, rfl⟩
    exact ⟨a * c, mul_nonneg ha hc, q, hq, (mul_smul a c q).symm⟩
  -- Attainment: (matOne, infL2Sq T) ∈ K
  have hmem_inf : ((matOne : Fin d → Fin d → ℝ), infL2Sq T) ∈ K := by
    have hS_ne := frameSet_nonempty T
    have hS_bdd := frameSet_bddBelow T
    rcases exists_seq_tendsto_sInf hS_ne hS_bdd with ⟨s, _, hs_tend, hs_mem⟩
    have hseq_K : ∀ n, ((matOne : Fin d → Fin d → ℝ), s n) ∈ K := by
      intro n
      exact (mem_K_one_iff hd T (s n)).2 (hs_mem n)
    have htend : Filter.Tendsto (fun n => ((matOne : Fin d → Fin d → ℝ), s n))
        Filter.atTop (nhds (matOne, infL2Sq T)) :=
      tendsto_const_nhds.prodMk_nhds hs_tend
    exact hKclosed.mem_of_tendsto htend (Filter.Eventually.of_forall hseq_K)
  have hattain : ∃ (N : ℕ) (v : Fin N → Fin d → ℝ),
      IsParsevalFrame v ∧ ∑ k : Fin N, ‖T (v k)‖ ^ 2 = infL2Sq T := by
    rcases (mem_K_one_iff hd T (infL2Sq T)).1 hmem_inf with ⟨N, v, hv, hs⟩
    exact ⟨N, v, hv, hs.symm⟩
  -- Strong duality via Hahn-Banach
  have hstrong : infL2Sq T ≤ dualSupSq T := by
    refine le_of_forall_lt fun t ht => ?_
    have hnotmem : ((matOne : Fin d → Fin d → ℝ), t) ∉ K := by
      intro hmem
      rcases (mem_K_one_iff hd T t).1 hmem with ⟨N, v, hv, hst⟩
      have hle : infL2Sq T ≤ t := by
        rw [hst]; exact infL2Sq_le_frame T hv
      linarith
    rcases geometric_hahn_banach_point_closed hKconv hKclosed hnotmem with ⟨f, b, hft, hfK⟩
    have hb_le_zero : b ≤ 0 := by
      have h0 : b < 0 := by simpa using hfK 0 hK_zero
      exact le_of_lt h0
    have hft_neg : f (matOne, t) < 0 := lt_of_lt_of_le hft hb_le_zero
    have hfK_nonneg : ∀ p ∈ K, 0 ≤ f p := by
      intro p hp
      by_contra hneg
      push Not at hneg
      let c : ℝ := (|b| + 1) / (-f p)
      have hc_pos : 0 < c := div_pos (by linarith [abs_nonneg b]) (by linarith)
      have hcp := hfK (c • p) (hK_smul c (le_of_lt hc_pos) p hp)
      rw [map_smul, smul_eq_mul] at hcp
      have hmul : c * f p = -(|b| + 1) := by
        dsimp [c]
        field_simp [ne_of_lt hneg]
      linarith [neg_abs_le b]
    -- Represent f on MatSpace d
    let A : Fin d → Fin d → ℝ := fun i j => f (matSingle i j, 0)
    let r : ℝ := f (0, 1)
    have hf_repr : ∀ (X : Fin d → Fin d → ℝ) (y : ℝ),
        f (X, y) = (∑ i : Fin d, ∑ j : Fin d, A i j * X i j) + r * y := by
      intro X y
      have hX : X = ∑ i : Fin d, ∑ j : Fin d, X i j • matSingle i j := by
        ext a b
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, matSingle, mul_ite, mul_one,
          mul_zero]
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · simp
          · intro j _ hjb; simp [Ne.symm hjb]
          · intro hb; exact absurd (Finset.mem_univ b) hb
        · intro i _ hia
          refine Finset.sum_eq_zero fun j _ => ?_
          simp [Ne.symm hia]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      have hpair : (X, y) =
          (∑ i : Fin d, ∑ j : Fin d, X i j • (matSingle i j, (0 : ℝ))) +
          y • ((0 : Fin d → Fin d → ℝ), (1 : ℝ)) := by
        apply Prod.ext
        · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, add_zero]
          exact hX
        · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_eq_mul, mul_zero,
            Finset.sum_const_zero, zero_add, mul_one]
      rw [hpair, map_add, map_sum]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, smul_eq_mul]
        change X i j * A i j = A i j * X i j
        ring
      · rw [map_smul, smul_eq_mul]
        change y * r = r * y
        ring
    have hinf_nonneg : 0 ≤ f (matOne, infL2Sq T) := hfK_nonneg _ hmem_inf
    have hr_pos : 0 < r := by
      have h1 := hf_repr matOne (infL2Sq T)
      have h2 := hf_repr matOne t
      have hdiff : r * (infL2Sq T - t) = f (matOne, infL2Sq T) - f (matOne, t) := by
        rw [h1, h2]; ring
      have hdiff_pos : 0 < r * (infL2Sq T - t) := by linarith
      nlinarith
    let M : Matrix (Fin d) (Fin d) ℝ :=
      Matrix.of (fun i j => -(A i j + A j i) / (2 * r))
    have hM_symm : M.IsSymm := by
      ext i j
      simp only [Matrix.transpose_apply, M, Matrix.of_apply]
      ring
    have hM_quad : ∀ w : Fin d → ℝ,
        ∑ i : Fin d, ∑ j : Fin d, M i j * w i * w j ≤ ‖T w‖ ^ 2 := by
      intro w
      by_cases hw : w = 0
      · subst hw; simp
      · have hnorm_pos : 0 < ∑ i : Fin d, (w i) ^ 2 := by
          have hne : ∃ i, w i ≠ 0 := by
            by_contra hall
            push Not at hall
            exact hw (funext hall)
          rcases hne with ⟨i₀, hi₀⟩
          have hpos0 : 0 < (w i₀) ^ 2 := sq_pos_of_ne_zero hi₀
          have hle : (w i₀) ^ 2 ≤ ∑ i : Fin d, (w i) ^ 2 :=
            Finset.single_le_sum (f := fun i => (w i) ^ 2)
              (fun _ _ => sq_nonneg _) (Finset.mem_univ i₀)
          linarith
        let ρ := Real.sqrt (∑ i : Fin d, (w i) ^ 2)
        have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hnorm_pos
        let u : Fin d → ℝ := ρ⁻¹ • w
        have hu_mem : u ∈ unitSphereL2 d := by
          change ∑ i : Fin d, (ρ⁻¹ * w i) ^ 2 = 1
          calc ∑ i : Fin d, (ρ⁻¹ * w i) ^ 2
              = (ρ⁻¹) ^ 2 * ∑ i : Fin d, (w i) ^ 2 := by
                  rw [Finset.mul_sum]; congr 1; ext i; ring
            _ = (∑ i : Fin d, (w i) ^ 2)⁻¹ * ∑ i : Fin d, (w i) ^ 2 := by
                  rw [inv_pow, Real.sq_sqrt (le_of_lt hnorm_pos)]
            _ = 1 := inv_mul_cancel₀ (ne_of_gt hnorm_pos)
        have hφ_K : rankOneLift T u ∈ K :=
          ⟨1, zero_le_one, rankOneLift T u, subset_convexHull ℝ _ ⟨u, hu_mem, rfl⟩,
            (one_smul _ _).symm⟩
        have hfu : 0 ≤ f (rankOneLift T u) := hfK_nonneg _ hφ_K
        rw [hf_repr] at hfu
        simp only [rankOneLift] at hfu
        have hsym_sum : ∑ i : Fin d, ∑ j : Fin d, A j i * (u i * u j) =
            ∑ i : Fin d, ∑ j : Fin d, A i j * (u i * u j) := by
          rw [Finset.sum_comm]
          congr 1; ext i; congr 1; ext j; ring
        have hMu : ∑ i : Fin d, ∑ j : Fin d, M i j * u i * u j =
            -(∑ i : Fin d, ∑ j : Fin d, A i j * (u i * u j)) / r := by
          calc ∑ i : Fin d, ∑ j : Fin d, M i j * u i * u j
              = ∑ i : Fin d, ∑ j : Fin d,
                  (-(1 / (2 * r)) * (A i j * (u i * u j)) +
                   -(1 / (2 * r)) * (A j i * (u i * u j))) := by
                  congr 1; ext i; congr 1; ext j
                  simp only [M, Matrix.of_apply]
                  ring
            _ = -(1 / (2 * r)) * (∑ i : Fin d, ∑ j : Fin d, A i j * (u i * u j)) +
                -(1 / (2 * r)) * (∑ i : Fin d, ∑ j : Fin d, A j i * (u i * u j)) := by
                  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
            _ = -(∑ i : Fin d, ∑ j : Fin d, A i j * (u i * u j)) / r := by
                  rw [hsym_sum]; ring
        have hMu_le : ∑ i : Fin d, ∑ j : Fin d, M i j * u i * u j ≤ ‖T u‖ ^ 2 := by
          rw [hMu, div_le_iff₀ hr_pos]
          linarith
        have hw_eq : w = ρ • u := by
          ext i
          simp [u, mul_inv_cancel_left₀ (ne_of_gt hρ_pos)]
        have hquad_scale : ∑ i : Fin d, ∑ j : Fin d, M i j * w i * w j =
            ρ ^ 2 * ∑ i : Fin d, ∑ j : Fin d, M i j * u i * u j := by
          rw [Finset.mul_sum]
          congr 1; ext i
          rw [Finset.mul_sum]
          congr 1; ext j
          have hwi : w i = ρ * u i := by
            have := congr_fun hw_eq i; simpa using this
          have hwj : w j = ρ * u j := by
            have := congr_fun hw_eq j; simpa using this
          rw [hwi, hwj]; ring
        have hT_scale : ‖T w‖ ^ 2 = ρ ^ 2 * ‖T u‖ ^ 2 := by
          rw [hw_eq, map_smul, norm_smul, Real.norm_of_nonneg (le_of_lt hρ_pos), mul_pow]
        rw [hquad_scale, hT_scale]
        exact mul_le_mul_of_nonneg_left hMu_le (sq_nonneg ρ)
    have hM_trace : t < M.trace := by
      have h1 := hf_repr matOne t
      have hA1 : ∑ i : Fin d, ∑ j : Fin d, A i j * matOne i j = ∑ i : Fin d, A i i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [matOne]
      rw [hA1] at h1
      have htr : M.trace = -(∑ i : Fin d, A i i) / r := by
        simp only [Matrix.trace, Matrix.diag, M, Matrix.of_apply]
        calc ∑ i : Fin d, -(A i i + A i i) / (2 * r)
            = ∑ i : Fin d, -(A i i) / r := by
                congr 1; ext i; ring
          _ = -(∑ i : Fin d, A i i) / r := by
                rw [← Finset.sum_div, Finset.sum_neg_distrib]
      rw [htr, lt_div_iff₀ hr_pos]
      linarith
    exact lt_of_lt_of_le hM_trace (le_dualSupSq T hM_symm hM_quad)
  exact ⟨le_antisymm hstrong (dualSupSq_le_infL2Sq T), hattain⟩

theorem strong_duality_and_attainment (d : ℕ) {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : (Fin d → ℝ) →ₗ[ℝ] E) :
    infL2Sq T = dualSupSq T ∧
    (∀ {Ω : Type v} [MeasurableSpace Ω] (μ : Measure Ω)
      (F : Ω → Fin d → ℝ), IsL2Isometry μ F →
        infL2Sq T ≤ ∫ ω, ‖T (F ω)‖ ^ 2 ∂μ) ∧
    (∃ (N : ℕ) (v : Fin N → Fin d → ℝ),
      IsParsevalFrame v ∧
      IsL2Isometry Measure.count v ∧
      ∑ k : Fin N, ‖T (v k)‖ ^ 2 = infL2Sq T ∧
      ∫ k, ‖T (v k)‖ ^ 2 ∂Measure.count = infL2Sq T) := by
  by_cases hd : d = 0
  · subst hd
    have hinf0 : infL2Sq T = 0 := by
      refine le_antisymm ?_ (infL2Sq_nonneg T)
      have h := infL2Sq_le_frame T (stdBasis_isParsevalFrame 0)
      simpa using h
    have hdual0 : dualSupSq T = 0 := by
      refine le_antisymm ?_ ?_
      · exact (dualSupSq_le_infL2Sq T).trans (le_of_eq hinf0)
      · have h := le_dualSupSq T (M := (0 : Matrix (Fin 0) (Fin 0) ℝ)) Matrix.isSymm_zero
          (fun w => by simp)
        simpa using h
    refine ⟨by rw [hinf0, hdual0], fun μ F _ => ?_, 0, Fin.elim0, ?_, ?_, ?_, ?_⟩
    · rw [hinf0]
      exact integral_nonneg fun ω => sq_nonneg _
    · intro i; exact Fin.elim0 i
    · exact isParsevalFrame_to_isL2Isometry (fun i => Fin.elim0 i)
    · simp [hinf0]
    · rw [integral_count_fintype]; simp [hinf0]
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    rcases strong_duality_pos hd_pos T with ⟨hduality, N, v, hv, hsum⟩
    refine ⟨hduality, fun μ F hF => ?_, N, v, hv, isParsevalFrame_to_isL2Isometry hv, hsum, ?_⟩
    · rw [hduality]
      exact dualSupSq_le_integral hF T
    · rw [integral_count_fintype, hsum]

end StrongDuality

section PropertiesAndHilbert

theorem basic_properties (d : ℕ) {E : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : (Fin d → ℝ) →ₗ[ℝ] E) :
    0 ≤ alpha T ∧
    (∀ c : ℝ, alpha (c • T) = |c| * alpha T) ∧
    (∀ w : Fin d → ℝ, ‖T w‖ ≤ alpha T * Real.sqrt (∑ i : Fin d, (w i) ^ 2)) ∧
    alpha T ≤ Real.sqrt (∑ i : Fin d, ‖T (Pi.single i 1)‖ ^ 2) ∧
    (alpha T = 0 ↔ T = 0) := by
  have hnonneg : 0 ≤ alpha T := Real.sqrt_nonneg _
  have hhomog : ∀ c : ℝ, alpha (c • T) = |c| * alpha T := by
    intro c
    have hsq : infL2Sq (c • T) = c ^ 2 * infL2Sq T := by
      by_cases hc : c = 0
      · subst hc
        have h0 : infL2Sq (0 : (Fin d → ℝ) →ₗ[ℝ] E) = 0 := by
          refine le_antisymm ?_ (infL2Sq_nonneg _)
          have h := infL2Sq_le_frame (0 : (Fin d → ℝ) →ₗ[ℝ] E) (stdBasis_isParsevalFrame d)
          simpa using h
        simp [zero_smul, h0]
      · have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
        refine le_antisymm ?_ ?_
        · refine (div_le_iff₀' hc2).1 ?_
          refine le_csInf (frameSet_nonempty T) ?_
          rintro s ⟨N, v, hv, rfl⟩
          rw [div_le_iff₀' hc2]
          have h := infL2Sq_le_frame (c • T) hv
          have hsc : ∑ k : Fin N, ‖(c • T) (v k)‖ ^ 2 = c ^ 2 * ∑ k : Fin N, ‖T (v k)‖ ^ 2 := by
            rw [Finset.mul_sum]
            congr 1; ext k
            simp [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          linarith
        · refine le_csInf (frameSet_nonempty (c • T)) ?_
          rintro s ⟨N, v, hv, rfl⟩
          have h := infL2Sq_le_frame T hv
          have hsc : ∑ k : Fin N, ‖(c • T) (v k)‖ ^ 2 = c ^ 2 * ∑ k : Fin N, ‖T (v k)‖ ^ 2 := by
            rw [Finset.mul_sum]
            congr 1; ext k
            simp [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          rw [hsc]
          exact mul_le_mul_of_nonneg_left h (le_of_lt hc2)
    unfold alpha
    rw [hsq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
  have hinj : ∀ w : Fin d → ℝ, ‖T w‖ ≤ alpha T * Real.sqrt (∑ i : Fin d, (w i) ^ 2) := by
    intro w
    by_cases hTw : T w = 0
    · rw [hTw, norm_zero]
      exact mul_nonneg hnonneg (Real.sqrt_nonneg _)
    · rcases exists_dual_vector ℝ (T w) (norm_ne_zero_iff.mpr hTw) with ⟨φ, hφ_norm, hφ_val⟩
      simp only [RCLike.ofReal_real_eq_id, id_eq] at hφ_val
      let a : Fin d → ℝ := fun i => φ (T (Pi.single i 1))
      let M : Matrix (Fin d) (Fin d) ℝ := Matrix.of (fun i j => a i * a j)
      have hM_symm : M.IsSymm := by
        ext i j; simp [M, mul_comm]
      have hφT : ∀ x : Fin d → ℝ, φ (T x) = ∑ i : Fin d, x i * a i := by
        intro x
        rw [linearMap_apply_eq_sum T x, map_sum]
        congr 1; ext i; simp [a, map_smul, smul_eq_mul]
      have hM_quad : ∀ x : Fin d → ℝ,
          ∑ i : Fin d, ∑ j : Fin d, M i j * x i * x j ≤ ‖T x‖ ^ 2 := by
        intro x
        have hfac : ∑ i : Fin d, ∑ j : Fin d, M i j * x i * x j = (φ (T x)) ^ 2 := by
          rw [hφT x, sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp [M]; ring
        rw [hfac]
        have hle := φ.le_opNorm (T x)
        rw [hφ_norm, one_mul] at hle
        exact sq_le_sq' (by linarith [abs_le.mp (show |φ (T x)| ≤ ‖T x‖ from hle)])
          (le_of_abs_le hle)
      have htr_le : ∑ i : Fin d, (a i) ^ 2 ≤ infL2Sq T := by
        have h1 := le_dualSupSq T hM_symm hM_quad
        have h2 := dualSupSq_le_infL2Sq T
        have htr : M.trace = ∑ i : Fin d, (a i) ^ 2 := by
          simp [Matrix.trace, Matrix.diag, M, sq]
        linarith
      have hcs : (∑ i : Fin d, w i * a i) ^ 2 ≤
          (∑ i : Fin d, (w i) ^ 2) * (∑ i : Fin d, (a i) ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w a
      have hTw_sq : ‖T w‖ ^ 2 ≤ infL2Sq T * ∑ i : Fin d, (w i) ^ 2 := by
        have hval : ‖T w‖ = ∑ i : Fin d, w i * a i := by
          rw [← hφ_val, hφT w]
        rw [hval]
        calc (∑ i : Fin d, w i * a i) ^ 2
            ≤ (∑ i : Fin d, (w i) ^ 2) * (∑ i : Fin d, (a i) ^ 2) := hcs
          _ ≤ (∑ i : Fin d, (w i) ^ 2) * infL2Sq T :=
              mul_le_mul_of_nonneg_left htr_le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          _ = infL2Sq T * ∑ i : Fin d, (w i) ^ 2 := mul_comm _ _
      have hsqrt := Real.sqrt_le_sqrt hTw_sq
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (infL2Sq_nonneg T)] at hsqrt
      exact hsqrt
  have hupper : alpha T ≤ Real.sqrt (∑ i : Fin d, ‖T (Pi.single i 1)‖ ^ 2) :=
    Real.sqrt_le_sqrt (infL2Sq_le_frame T (stdBasis_isParsevalFrame d))
  have hzero : alpha T = 0 ↔ T = 0 := by
    constructor
    · intro hα
      apply LinearMap.ext
      intro w
      have h := hinj w
      rw [hα, zero_mul] at h
      exact norm_le_zero_iff.mp h
    · intro hT
      subst hT
      have hle : alpha (0 : (Fin d → ℝ) →ₗ[ℝ] E) ≤ 0 := by
        simpa using hupper
      exact le_antisymm hle hnonneg
  exact ⟨hnonneg, hhomog, hinj, hupper, hzero⟩

private lemma hilbert_integral_const {d : ℕ} {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : (Fin d → ℝ) →ₗ[ℝ] E)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : Ω → Fin d → ℝ) (hF : IsL2Isometry μ F) :
    ∫ ω, ‖T (F ω)‖ ^ 2 ∂μ = ∑ i : Fin d, ‖T (Pi.single i 1)‖ ^ 2 := by
  have hpt : ∀ ω, ‖T (F ω)‖ ^ 2 =
      ∑ i : Fin d, ∑ j : Fin d,
        ⟪T (Pi.single i 1), T (Pi.single j 1)⟫ * (F ω i * F ω j) := by
    intro ω
    rw [← real_inner_self_eq_norm_sq, linearMap_apply_eq_sum T (F ω), sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  simp_rw [hpt]
  rw [integral_finsetSum Finset.univ (fun i _ =>
    integrable_finsetSum Finset.univ (fun j _ =>
      (isL2Isometry_integrable_mul hF i j).const_mul _))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum Finset.univ (fun j _ =>
    (isL2Isometry_integrable_mul hF i j).const_mul _)]
  calc ∑ j : Fin d, ∫ ω, ⟪T (Pi.single i 1), T (Pi.single j 1)⟫ * (F ω i * F ω j) ∂μ
      = ∑ j : Fin d, ⟪T (Pi.single i 1), T (Pi.single j 1)⟫ * ∫ ω, F ω i * F ω j ∂μ := by
          congr 1; ext j; exact integral_const_mul _ _
    _ = ∑ j : Fin d, ⟪T (Pi.single i 1), T (Pi.single j 1)⟫ * (if i = j then (1 : ℝ) else 0) := by
          congr 1; ext j; rw [hF.2 i j]
    _ = ⟪T (Pi.single i 1), T (Pi.single i 1)⟫ := by simp
    _ = ‖T (Pi.single i 1)‖ ^ 2 := real_inner_self_eq_norm_sq _

theorem hilbert_constancy (d : ℕ) {E : Type u}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : (Fin d → ℝ) →ₗ[ℝ] E) :
    infL2Sq T = ∑ i : Fin d, ‖T (Pi.single i 1)‖ ^ 2 ∧
    (∀ {Ω : Type v} [MeasurableSpace Ω] (μ : Measure Ω)
      (F : Ω → Fin d → ℝ), IsL2Isometry μ F →
        ∫ ω, ‖T (F ω)‖ ^ 2 ∂μ = ∑ i : Fin d, ‖T (Pi.single i 1)‖ ^ 2) := by
  refine ⟨?_, fun μ F hF => hilbert_integral_const T μ F hF⟩
  refine le_antisymm (infL2Sq_le_frame T (stdBasis_isParsevalFrame d)) ?_
  refine le_csInf (frameSet_nonempty T) ?_
  rintro s ⟨N, v, hv, rfl⟩
  have h := hilbert_integral_const T Measure.count v (isParsevalFrame_to_isL2Isometry hv)
  rw [integral_count_fintype] at h
  exact le_of_eq h.symm

end PropertiesAndHilbert

section ExplicitExamples

private lemma norm_fin2 (x : Fin 2 → ℝ) : ‖x‖ = max |x 0| |x 1| := by
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg (le_trans (abs_nonneg _) (le_max_left _ _))]
    intro i
    fin_cases i
    · simp [Real.norm_eq_abs]
    · simp [Real.norm_eq_abs]
  · exact max_le
      (by simp [← Real.norm_eq_abs, norm_le_pi_norm])
      (by simp [← Real.norm_eq_abs, norm_le_pi_norm])

private lemma norm_fin3 (x : Fin 3 → ℝ) : ‖x‖ = max |x 0| (max |x 1| |x 2|) := by
  refine le_antisymm ?_ ?_
  · rw [pi_norm_le_iff_of_nonneg (le_trans (abs_nonneg _) (le_max_left _ _))]
    intro i
    fin_cases i
    · simp [Real.norm_eq_abs]
    · simp [Real.norm_eq_abs]
    · simp [Real.norm_eq_abs]
  · exact max_le
      (by simp [← Real.norm_eq_abs, norm_le_pi_norm])
      (max_le
        (by simp [← Real.norm_eq_abs, norm_le_pi_norm])
        (by simp [← Real.norm_eq_abs, norm_le_pi_norm]))

theorem linf2_exact :
    alpha (LinearMap.id : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) = 1 := by
  have hlower : 1 ≤ alpha (LinearMap.id : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) := by
    have h := (basic_properties 2 (LinearMap.id : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))).2.2.1 ![1, 0]
    have hnorm : ‖(![1, 0] : Fin 2 → ℝ)‖ = 1 := by
      rw [norm_fin2]; norm_num
    have hsum : (∑ i : Fin 2, ((![1, 0] : Fin 2 → ℝ) i) ^ 2) = 1 := by
      simp [Fin.sum_univ_two]
    simpa [hnorm, hsum] using h
  have hupper : alpha (LinearMap.id : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) ≤ 1 := by
    let s := 1 / Real.sqrt 2
    let v : Fin 2 → Fin 2 → ℝ := ![ ![s, s], ![s, -s] ]
    have hs2 : s * s = 1 / 2 := by
      simp only [s]
      rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    have hv : IsParsevalFrame v := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [Fin.sum_univ_two, v, hs2] <;> ring
    have hs_nonneg : 0 ≤ s := div_nonneg zero_le_one (Real.sqrt_nonneg 2)
    have hsum : ∑ k : Fin 2, ‖(LinearMap.id : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) (v k)‖ ^ 2 = 1 := by
      simp only [LinearMap.id_apply, Fin.sum_univ_two, norm_fin2, v, Matrix.cons_val_zero,
        Matrix.cons_val_one, abs_neg, abs_of_nonneg hs_nonneg, max_self, sq, hs2]
      norm_num
    have hle := infL2Sq_le_frame (LinearMap.id : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) hv
    rw [hsum] at hle
    calc alpha (LinearMap.id : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
        ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hle
      _ = 1 := Real.sqrt_one
  exact le_antisymm hupper hlower

private lemma mercedesBenz_op_le (w : Fin 2 → ℝ) :
    ‖mercedesBenzMap w‖ ≤ Real.sqrt (w 0 ^ 2 + w 1 ^ 2) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [norm_fin3]
  have habs_le : ∀ z : ℝ, z ^ 2 ≤ w 0 ^ 2 + w 1 ^ 2 → |z| ≤ Real.sqrt (w 0 ^ 2 + w 1 ^ 2) := by
    intro z hz
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hz
  refine max_le ?_ (max_le ?_ ?_)
  · refine habs_le _ ?_
    change (w 0) ^ 2 ≤ w 0 ^ 2 + w 1 ^ 2
    nlinarith [sq_nonneg (w 1)]
  · refine habs_le _ ?_
    change (-(1 / 2) * w 0 + Real.sqrt 3 / 2 * w 1) ^ 2 ≤ w 0 ^ 2 + w 1 ^ 2
    have haux : (Real.sqrt 3 / 2 * w 0 + 1 / 2 * w 1) ^ 2 ≥ 0 := sq_nonneg _
    nlinarith [hsq3]
  · refine habs_le _ ?_
    change (-(1 / 2) * w 0 - Real.sqrt 3 / 2 * w 1) ^ 2 ≤ w 0 ^ 2 + w 1 ^ 2
    have haux : (Real.sqrt 3 / 2 * w 0 - 1 / 2 * w 1) ^ 2 ≥ 0 := sq_nonneg _
    nlinarith [hsq3]

private lemma mercedesBenz_inf_ge : 3 / 2 ≤ infL2Sq mercedesBenzMap := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let M : Matrix (Fin 2) (Fin 2) ℝ := (3 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hM_symm : M.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  have hM_tr : M.trace = 3 / 2 := by
    simp [M, Matrix.trace, Matrix.diag]
    norm_num
  have hM_quad : ∀ w : Fin 2 → ℝ,
      ∑ i : Fin 2, ∑ j : Fin 2, M i j * w i * w j ≤ ‖mercedesBenzMap w‖ ^ 2 := by
    intro w
    have hlhs : ∑ i : Fin 2, ∑ j : Fin 2, M i j * w i * w j =
        (3 / 4) * (w 0 ^ 2 + w 1 ^ 2) := by
      simp [M, Fin.sum_univ_two]
      ring
    rw [hlhs]
    have h0 : (w 0) ^ 2 ≤ ‖mercedesBenzMap w‖ ^ 2 := by
      have h := norm_le_pi_norm (mercedesBenzMap w) 0
      have h' : |w 0| ≤ ‖mercedesBenzMap w‖ := by simpa [mercedesBenzMap, Real.norm_eq_abs] using h
      nlinarith [sq_abs (w 0), abs_nonneg (w 0)]
    have h1 : (-(1 / 2) * w 0 + Real.sqrt 3 / 2 * w 1) ^ 2 ≤ ‖mercedesBenzMap w‖ ^ 2 := by
      have h := norm_le_pi_norm (mercedesBenzMap w) 1
      have h' : |-(1 / 2) * w 0 + Real.sqrt 3 / 2 * w 1| ≤ ‖mercedesBenzMap w‖ := by
        simpa [mercedesBenzMap, Real.norm_eq_abs] using h
      nlinarith [sq_abs (-(1 / 2) * w 0 + Real.sqrt 3 / 2 * w 1),
        abs_nonneg (-(1 / 2) * w 0 + Real.sqrt 3 / 2 * w 1)]
    have h2 : (-(1 / 2) * w 0 - Real.sqrt 3 / 2 * w 1) ^ 2 ≤ ‖mercedesBenzMap w‖ ^ 2 := by
      have h := norm_le_pi_norm (mercedesBenzMap w) 2
      have h' : |-(1 / 2) * w 0 - Real.sqrt 3 / 2 * w 1| ≤ ‖mercedesBenzMap w‖ := by
        simpa [mercedesBenzMap, Real.norm_eq_abs] using h
      nlinarith [sq_abs (-(1 / 2) * w 0 - Real.sqrt 3 / 2 * w 1),
        abs_nonneg (-(1 / 2) * w 0 - Real.sqrt 3 / 2 * w 1)]
    by_cases hcase : 3 * (w 1) ^ 2 ≤ (w 0) ^ 2
    · linarith
    · push Not at hcase
      have habs : |w 0| ≤ Real.sqrt 3 * |w 1| := by
        have hsq : |w 0| ^ 2 ≤ (Real.sqrt 3 * |w 1|) ^ 2 := by
          rw [mul_pow, hsq3, sq_abs, sq_abs]; linarith
        have hmul_nn : 0 ≤ Real.sqrt 3 * |w 1| := by positivity
        nlinarith [abs_nonneg (w 0), hmul_nn]
      have hxy : (w 0) ^ 2 ≤ Real.sqrt 3 * |w 0 * w 1| := by
        rw [abs_mul, ← sq_abs (w 0)]
        nlinarith [abs_nonneg (w 0)]
      rcases le_total (w 0 * w 1) 0 with hneg | hpos
      · rw [abs_of_nonpos hneg] at hxy
        have hexp : (-(1 / 2) * w 0 + Real.sqrt 3 / 2 * w 1) ^ 2 =
            (1 / 4) * w 0 ^ 2 + (3 / 4) * w 1 ^ 2 - (Real.sqrt 3 / 2) * (w 0 * w 1) := by
          nlinarith [hsq3]
        linarith
      · rw [abs_of_nonneg hpos] at hxy
        have hexp : (-(1 / 2) * w 0 - Real.sqrt 3 / 2 * w 1) ^ 2 =
            (1 / 4) * w 0 ^ 2 + (3 / 4) * w 1 ^ 2 + (Real.sqrt 3 / 2) * (w 0 * w 1) := by
          nlinarith [hsq3]
        linarith
  have h1 := le_dualSupSq mercedesBenzMap hM_symm hM_quad
  have h2 := dualSupSq_le_infL2Sq mercedesBenzMap
  linarith

private lemma mercedesBenz_inf_le : infL2Sq mercedesBenzMap ≤ 3 / 2 := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  let a := Real.sqrt 2 / Real.sqrt 3
  let b := 1 / Real.sqrt 2
  let c := 1 / Real.sqrt 6
  let v : Fin 3 → Fin 2 → ℝ := ![ ![0, a], ![b, c], ![b, -c] ]
  have h2pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h3pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h6pos : 0 < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have ha2 : a * a = 2 / 3 := by
    dsimp [a]; field_simp [ne_of_gt h3pos]; rw [hsq2, hsq3]; norm_num
  have hb2 : b * b = 1 / 2 := by
    dsimp [b]; field_simp [ne_of_gt h2pos]; rw [hsq2]
  have hc2 : c * c = 1 / 6 := by
    dsimp [c]; field_simp [ne_of_gt h6pos]; rw [hsq6]
  have hv : IsParsevalFrame v := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.sum_univ_three, v, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue, Fin.zero_eta,
        Fin.mk_one, Fin.reduceEq, ↓reduceIte]
    · linarith [hb2]
    · ring
    · ring
    · linarith [ha2, hc2]
  have hprod1 : Real.sqrt 3 / 2 * a = b := by
    dsimp [a, b]
    field_simp [ne_of_gt h2pos, ne_of_gt h3pos]
    rw [hsq2]
  have hprod2 : Real.sqrt 3 / 2 * c = (1 / 2) * b := by
    have h1 : 0 ≤ Real.sqrt 3 / 2 * c := by dsimp [c]; positivity
    have h2 : 0 ≤ (1 / 2) * b := by dsimp [b]; positivity
    have hsq : (Real.sqrt 3 / 2 * c) ^ 2 = ((1 / 2) * b) ^ 2 := by
      dsimp [b, c]
      field_simp [ne_of_gt h2pos, ne_of_gt h6pos]
      rw [hsq3, hsq2, hsq6]
      norm_num
    nlinarith
  have hb_nn : 0 ≤ b := by dsimp [b]; positivity
  have hn0 : ‖mercedesBenzMap (v 0)‖ = b := by
    rw [norm_fin3]
    simp only [mercedesBenzMap, LinearMap.coe_mk, AddHom.coe_mk, v, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have h1 : -(1 / 2) * (0 : ℝ) + Real.sqrt 3 / 2 * a = b := by linarith [hprod1]
    have h2 : -(1 / 2) * (0 : ℝ) - Real.sqrt 3 / 2 * a = -b := by linarith [hprod1]
    rw [h1, h2, abs_zero, abs_neg, abs_of_nonneg hb_nn, max_self, max_eq_right hb_nn]
  have hn1 : ‖mercedesBenzMap (v 1)‖ = b := by
    rw [norm_fin3]
    simp only [mercedesBenzMap, LinearMap.coe_mk, AddHom.coe_mk, v, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have h1 : -(1 / 2) * b + Real.sqrt 3 / 2 * c = 0 := by linarith [hprod2]
    have h2 : -(1 / 2) * b - Real.sqrt 3 / 2 * c = -b := by linarith [hprod2]
    rw [h1, h2, abs_zero, abs_neg, abs_of_nonneg hb_nn, max_eq_right hb_nn, max_self]
  have hn2 : ‖mercedesBenzMap (v 2)‖ = b := by
    rw [norm_fin3]
    simp only [mercedesBenzMap, LinearMap.coe_mk, AddHom.coe_mk, v, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have h1 : -(1 / 2) * b + Real.sqrt 3 / 2 * (-c) = -b := by linarith [hprod2]
    have h2 : -(1 / 2) * b - Real.sqrt 3 / 2 * (-c) = 0 := by linarith [hprod2]
    rw [h1, h2, abs_zero, abs_neg, abs_of_nonneg hb_nn, max_eq_left hb_nn, max_self]
  have hsum : ∑ k : Fin 3, ‖mercedesBenzMap (v k)‖ ^ 2 = 3 / 2 := by
    rw [Fin.sum_univ_three, hn0, hn1, hn2, sq, hb2]
    norm_num
  have hle := infL2Sq_le_frame mercedesBenzMap hv
  linarith

theorem mercedesBenz_results :
    (∀ w : Fin 2 → ℝ, ‖mercedesBenzMap w‖ ≤ Real.sqrt (w 0 ^ 2 + w 1 ^ 2)) ∧
    ‖mercedesBenzMap ![1, 0]‖ = 1 ∧
    infL2Sq mercedesBenzMap = 3 / 2 ∧
    1 < alpha mercedesBenzMap := by
  have hop_eq : ‖mercedesBenzMap ![1, 0]‖ = 1 := by
    rw [norm_fin3]
    simp only [mercedesBenzMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    norm_num
  have hinf_eq : infL2Sq mercedesBenzMap = 3 / 2 :=
    le_antisymm mercedesBenz_inf_le mercedesBenz_inf_ge
  have hgt1 : 1 < alpha mercedesBenzMap := by
    unfold alpha
    rw [hinf_eq]
    have : Real.sqrt 1 < Real.sqrt (3 / 2) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    simpa using this
  exact ⟨mercedesBenz_op_le, hop_eq, hinf_eq, hgt1⟩

private lemma norm_withLp1_fin4 (x : Fin 4 → ℝ) :
    ‖WithLp.toLp 1 x‖ = |x 0| + |x 1| + |x 2| + |x 3| := by
  rw [PiLp.norm_eq_of_L1]
  simp [Fin.sum_univ_four, Real.norm_eq_abs, add_assoc]

private lemma abs_add_add_abs_sub (x y : ℝ) :
    |x + y| + |x - y| = 2 * max |x| |y| := by
  have hlhs_nn : 0 ≤ |x + y| + |x - y| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hrhs_nn : 0 ≤ 2 * max |x| |y| := by positivity
  have hsq : (|x + y| + |x - y|) ^ 2 = (2 * max |x| |y|) ^ 2 := by
    have hprod : |x + y| * |x - y| = |x ^ 2 - y ^ 2| := by
      rw [← abs_mul]; congr 1; ring
    have hexp : (|x + y| + |x - y|) ^ 2 = 2 * (x ^ 2 + y ^ 2) + 2 * |x ^ 2 - y ^ 2| := by
      calc (|x + y| + |x - y|) ^ 2
          = |x + y| ^ 2 + |x - y| ^ 2 + 2 * (|x + y| * |x - y|) := by ring
        _ = (x + y) ^ 2 + (x - y) ^ 2 + 2 * |x ^ 2 - y ^ 2| := by rw [sq_abs, sq_abs, hprod]
        _ = 2 * (x ^ 2 + y ^ 2) + 2 * |x ^ 2 - y ^ 2| := by ring
    rw [hexp]
    rcases le_total |x| |y| with hxy | hxy
    · have hsq_le : x ^ 2 ≤ y ^ 2 := by
        rw [← sq_abs x, ← sq_abs y]
        exact sq_le_sq' (by linarith [abs_nonneg x]) hxy
      rw [max_eq_right hxy, abs_of_nonpos (sub_nonpos.mpr hsq_le), mul_pow, sq_abs]
      ring
    · have hsq_le : y ^ 2 ≤ x ^ 2 := by
        rw [← sq_abs x, ← sq_abs y]
        exact sq_le_sq' (by linarith [abs_nonneg y]) hxy
      rw [max_eq_left hxy, abs_of_nonneg (sub_nonneg.mpr hsq_le), mul_pow, sq_abs]
      ring
  nlinarith

theorem triangle_inequality_fails :
    alpha counterexampleT1 ≤ Real.sqrt 2 ∧
    alpha counterexampleT2 ≤ Real.sqrt 2 ∧
    Real.sqrt 2 * (1 + Real.sqrt 2) ≤ alpha (counterexampleT1 + counterexampleT2) ∧
    alpha counterexampleT1 + alpha counterexampleT2 <
      alpha (counterexampleT1 + counterexampleT2) := by
  have hT1 : alpha counterexampleT1 ≤ Real.sqrt 2 := by
    have hle := infL2Sq_le_frame counterexampleT1 (stdBasis_isParsevalFrame 2)
    have hsum : ∑ k : Fin 2, ‖counterexampleT1 (Pi.single k 1)‖ ^ 2 = 2 := by
      simp only [Fin.sum_univ_two, counterexampleT1, LinearMap.coe_mk, AddHom.coe_mk,
        norm_withLp1_fin4, Pi.single_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three]
      norm_num
    rw [hsum] at hle
    exact Real.sqrt_le_sqrt hle
  have hT2 : alpha counterexampleT2 ≤ Real.sqrt 2 := by
    let s := 1 / Real.sqrt 2
    let v : Fin 2 → Fin 2 → ℝ := ![ ![s, s], ![s, -s] ]
    have hs2 : s * s = 1 / 2 := by
      simp only [s]
      rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    have hv : IsParsevalFrame v := by
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [Fin.sum_univ_two, v, hs2] <;> ring
    have hsqrt2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    have h2s : (s + s) / Real.sqrt 2 = 1 := by
      simp only [s]
      field_simp [hsqrt2_ne]
      rw [Real.sq_sqrt (by norm_num)]
      ring
    have hsum : ∑ k : Fin 2, ‖counterexampleT2 (v k)‖ ^ 2 = 2 := by
      rw [Fin.sum_univ_two]
      have h0 : ‖counterexampleT2 (v 0)‖ = 1 := by
        change ‖WithLp.toLp 1 ![0, 0, (s + s) / Real.sqrt 2, (s - s) / Real.sqrt 2]‖ = 1
        rw [norm_withLp1_fin4]
        simp [h2s]
      have h1 : ‖counterexampleT2 (v 1)‖ = 1 := by
        change ‖WithLp.toLp 1 ![0, 0, (s + -s) / Real.sqrt 2, (s - -s) / Real.sqrt 2]‖ = 1
        rw [norm_withLp1_fin4]
        simp [h2s]
      rw [h0, h1]
      norm_num
    have hle := infL2Sq_le_frame counterexampleT2 hv
    rw [hsum] at hle
    exact Real.sqrt_le_sqrt hle
  have hT12 : Real.sqrt 2 * (1 + Real.sqrt 2) ≤ alpha (counterexampleT1 + counterexampleT2) := by
    let c : ℝ := 1 + Real.sqrt 2
    let M : Matrix (Fin 2) (Fin 2) ℝ := (c ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    have hM_symm : M.IsSymm := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M]
    have hM_tr : M.trace = 2 * c ^ 2 := by
      simp [M, Matrix.trace, Matrix.diag]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hM_quad : ∀ w : Fin 2 → ℝ,
        ∑ i : Fin 2, ∑ j : Fin 2, M i j * w i * w j ≤
          ‖(counterexampleT1 + counterexampleT2) w‖ ^ 2 := by
      intro w
      have hlhs : ∑ i : Fin 2, ∑ j : Fin 2, M i j * w i * w j =
          c ^ 2 * (w 0 ^ 2 + w 1 ^ 2) := by
        simp [M, Fin.sum_univ_two]
        ring
      rw [hlhs]
      have hnorm : ‖(counterexampleT1 + counterexampleT2) w‖ =
          |w 0| + |w 1| + (|w 0 + w 1| + |w 0 - w 1|) / Real.sqrt 2 := by
        have hval : (counterexampleT1 + counterexampleT2) w =
            WithLp.toLp 1 ![w 0, w 1, (w 0 + w 1) / Real.sqrt 2, (w 0 - w 1) / Real.sqrt 2] := by
          ext i
          fin_cases i <;> simp [counterexampleT1, counterexampleT2]
        rw [hval, norm_withLp1_fin4]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.cons_val_three,
          abs_div, abs_of_pos hsqrt2_pos]
        ring
      rw [hnorm, abs_add_add_abs_sub]
      let a := max |w 0| |w 1|
      let b := min |w 0| |w 1|
      have hb_nn : 0 ≤ b := le_min (abs_nonneg _) (abs_nonneg _)
      have hba : b ≤ a := min_le_max
      have hab_sum : |w 0| + |w 1| = a + b := (max_add_min |w 0| |w 1|).symm
      have hab_sq : w 0 ^ 2 + w 1 ^ 2 = a ^ 2 + b ^ 2 := by
        rcases le_total |w 0| |w 1| with hle | hle
        · simp [a, b, max_eq_right hle, min_eq_left hle, sq_abs]
          ring
        · simp [a, b, max_eq_left hle, min_eq_right hle, sq_abs]
      have hdiv2 : 2 * a / Real.sqrt 2 = Real.sqrt 2 * a := by
        field_simp [ne_of_gt hsqrt2_pos]
        nlinarith [hsq2]
      have hcomb : |w 0| + |w 1| + 2 * a / Real.sqrt 2 = c * a + b := by
        rw [hab_sum, hdiv2]
        dsimp [c]
        ring
      rw [hcomb, hab_sq]
      have hid : (c * a + b) ^ 2 - c ^ 2 * (a ^ 2 + b ^ 2) = 2 * c * b * (a - b) := by
        dsimp [c]
        nlinarith [hsq2]
      have hc_nn : 0 ≤ c := by dsimp [c]; linarith
      have hdiff_nn : 0 ≤ 2 * c * b * (a - b) := by
        have h1 : 0 ≤ 2 * c * b := by positivity
        exact mul_nonneg h1 (sub_nonneg.mpr hba)
      linarith
    have hinf_ge : 2 * c ^ 2 ≤ infL2Sq (counterexampleT1 + counterexampleT2) := by
      have h1 := le_dualSupSq (counterexampleT1 + counterexampleT2) hM_symm hM_quad
      have h2 := dualSupSq_le_infL2Sq (counterexampleT1 + counterexampleT2)
      linarith
    have hsqrt := Real.sqrt_le_sqrt hinf_ge
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by dsimp [c]; linarith)] at hsqrt
    exact hsqrt
  have hstrict : alpha counterexampleT1 + alpha counterexampleT2 <
      alpha (counterexampleT1 + counterexampleT2) := by
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqrt2_lt : Real.sqrt 2 < 2 := by nlinarith [Real.sqrt_nonneg 2]
    nlinarith [hT1, hT2, hT12]
  exact ⟨hT1, hT2, hT12, hstrict⟩

end ExplicitExamples

theorem main :
    (∀ (d : ℕ) {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (T : (Fin d → ℝ) →ₗ[ℝ] E),
      infL2Sq T = dualSupSq T ∧
      (∀ {Ω : Type v} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
        (F : Ω → Fin d → ℝ), IsL2Isometry μ F →
          infL2Sq T ≤ ∫ ω, ‖T (F ω)‖ ^ 2 ∂μ) ∧
      (∃ (N : ℕ) (v : Fin N → Fin d → ℝ),
        IsParsevalFrame v ∧
        IsL2Isometry MeasureTheory.Measure.count v ∧
        ∑ k : Fin N, ‖T (v k)‖ ^ 2 = infL2Sq T ∧
        ∫ k, ‖T (v k)‖ ^ 2 ∂MeasureTheory.Measure.count = infL2Sq T)) ∧
    (∀ (d : ℕ) {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (T : (Fin d → ℝ) →ₗ[ℝ] E),
      0 ≤ alpha T ∧
      (∀ c : ℝ, alpha (c • T) = |c| * alpha T) ∧
      (∀ w : Fin d → ℝ, ‖T w‖ ≤ alpha T * Real.sqrt (∑ i : Fin d, (w i) ^ 2)) ∧
      alpha T ≤ Real.sqrt (∑ i : Fin d, ‖T (Pi.single i 1)‖ ^ 2) ∧
      (alpha T = 0 ↔ T = 0)) ∧
    (∀ (d : ℕ) {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      (T : (Fin d → ℝ) →ₗ[ℝ] E),
      infL2Sq T = ∑ i : Fin d, ‖T (Pi.single i 1)‖ ^ 2 ∧
      (∀ {Ω : Type v} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
        (F : Ω → Fin d → ℝ), IsL2Isometry μ F →
          ∫ ω, ‖T (F ω)‖ ^ 2 ∂μ = ∑ i : Fin d, ‖T (Pi.single i 1)‖ ^ 2)) ∧
    (alpha (LinearMap.id : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) = 1) ∧
    ((∀ w : Fin 2 → ℝ, ‖mercedesBenzMap w‖ ≤ Real.sqrt (w 0 ^ 2 + w 1 ^ 2)) ∧
      ‖mercedesBenzMap ![1, 0]‖ = 1 ∧
      infL2Sq mercedesBenzMap = 3 / 2 ∧
      1 < alpha mercedesBenzMap) ∧
    (alpha counterexampleT1 ≤ Real.sqrt 2 ∧
      alpha counterexampleT2 ≤ Real.sqrt 2 ∧
      Real.sqrt 2 * (1 + Real.sqrt 2) ≤ alpha (counterexampleT1 + counterexampleT2) ∧
      alpha counterexampleT1 + alpha counterexampleT2 <
        alpha (counterexampleT1 + counterexampleT2)) :=
  ⟨fun d _ _ _ T => strong_duality_and_attainment d T,
   fun d _ _ _ T => basic_properties d T,
   fun d _ _ _ T => hilbert_constancy d T,
   linf2_exact,
   mercedesBenz_results,
   triangle_inequality_fails⟩

end MO66904Proof

theorem OMA.solution : type_of% @OMA.S_mo_66904.main := @MO66904Proof.main
