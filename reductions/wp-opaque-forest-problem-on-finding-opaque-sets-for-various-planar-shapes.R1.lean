import OMAStatements.S_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes

/-!
Reduction of the Opaque Forest Problem for the unit square into the connected opaque-barrier
case (Steiner opaque trees, where the minimum length is 1 + sqrt 3 > sqrt 2 + sqrt 6 / 2) and
the disconnected opaque-forest case (the open Mazurkiewicz-Bagemihl-Jones conjecture).

Unconditional results established before splitting:
1. Individual bounded variation BoundedVariationOn (curves i) Set.univ for every component arc
   from finiteness of totalLength curves.
2. A general directional support-width lower bound directional_width_le_totalLength: for any
   unit vector u in the plane and nonzero orthogonal direction d, the length of any interval
   [a, b] realized by inner products of points of the square with u is at most totalLength curves,
   established via extreme-value compactness on [0, 1], Lebesgue outer-measure subadditivity,
   Cauchy-Schwarz, and eVariationOn.edist_le.
3. Instantiation along the 45-degree diagonal direction u = (1 / sqrt 2, 1 / sqrt 2), proving the
   universal Cauchy-width lower bound ENNReal.ofReal (Real.sqrt 2) <= totalLength curves for
   every opaque barrier of the unit square.
-/

open MeasureTheory
open OMA.S_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes
open scoped ENNReal

namespace OMA.R_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes_R1

private lemma curves_boundedVariationOn {curves : ℕ → Arc} (hfin : totalLength curves < ⊤)
    (i : ℕ) : BoundedVariationOn (curves i) Set.univ := by
  unfold BoundedVariationOn
  exact ne_of_lt (lt_of_le_of_lt (ENNReal.le_tsum i) hfin)

private lemma arc_projection_volume_le (γ : Arc) (hγ : Continuous γ)
    (u : Plane) (hu : ‖u‖ = 1) :
    volume (Set.range (fun t => inner ℝ (γ t) u)) ≤ eVariationOn γ Set.univ := by
  let g : Set.Icc (0 : ℝ) 1 → ℝ := fun t => inner ℝ (γ t) u
  have hg : Continuous g := hγ.inner continuous_const
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  have hne : (Set.univ : Set (Set.Icc (0 : ℝ) 1)).Nonempty := ⟨t₀, Set.mem_univ t₀⟩
  obtain ⟨tmin, _, hmin⟩ := isCompact_univ.exists_isMinOn hne hg.continuousOn
  obtain ⟨tmax, _, hmax⟩ := isCompact_univ.exists_isMaxOn hne hg.continuousOn
  have hsub : Set.range g ⊆ Set.Icc (g tmin) (g tmax) := by
    rintro _ ⟨t, rfl⟩
    exact ⟨hmin (Set.mem_univ t), hmax (Set.mem_univ t)⟩
  have hdiff_le : g tmax - g tmin ≤ ‖γ tmax - γ tmin‖ := by
    calc g tmax - g tmin
        = inner ℝ (γ tmax - γ tmin) u := (inner_sub_left (γ tmax) (γ tmin) u).symm
      _ ≤ ‖γ tmax - γ tmin‖ * ‖u‖ := real_inner_le_norm (γ tmax - γ tmin) u
      _ = ‖γ tmax - γ tmin‖ := by rw [hu, mul_one]
  calc volume (Set.range g)
      ≤ volume (Set.Icc (g tmin) (g tmax)) := measure_mono hsub
    _ = ENNReal.ofReal (g tmax - g tmin) := Real.volume_Icc
    _ ≤ ENNReal.ofReal ‖γ tmax - γ tmin‖ := ENNReal.ofReal_le_ofReal hdiff_le
    _ = edist (γ tmax) (γ tmin) := by rw [edist_dist, dist_eq_norm]
    _ ≤ eVariationOn γ Set.univ :=
          eVariationOn.edist_le γ (Set.mem_univ tmax) (Set.mem_univ tmin)

private lemma directional_width_le_totalLength {curves : ℕ → Arc}
    (hcont : ∀ i, Continuous (curves i))
    (hop : Opaque (⋃ i, Set.range (curves i)))
    {u d : Plane} (hu : ‖u‖ = 1) (hd0 : d ≠ 0) (hdu : inner ℝ d u = 0)
    {a b : ℝ} (hcov : ∀ s ∈ Set.Icc a b, ∃ p ∈ square, inner ℝ p u = s) :
    ENNReal.ofReal (b - a) ≤ totalLength curves := by
  have hIcc_sub : Set.Icc a b ⊆ ⋃ i : ℕ, Set.range (fun t => inner ℝ (curves i t) u) := by
    intro s hs
    obtain ⟨p, hp_sq, hp_in⟩ := hcov s hs
    obtain ⟨r, hr_mem⟩ := hop p d hd0 ⟨0, by simpa using hp_sq⟩
    rcases Set.mem_iUnion.mp hr_mem with ⟨i, t, ht_eq⟩
    refine Set.mem_iUnion.mpr ⟨i, t, ?_⟩
    calc inner ℝ (curves i t) u
        = inner ℝ (p + r • d) u := by rw [ht_eq]
      _ = inner ℝ p u + r * inner ℝ d u := by rw [inner_add_left, inner_smul_left]; simp
      _ = s := by rw [hp_in, hdu, mul_zero, add_zero]
  calc ENNReal.ofReal (b - a)
      = volume (Set.Icc a b) := Real.volume_Icc.symm
    _ ≤ volume (⋃ i : ℕ, Set.range (fun t => inner ℝ (curves i t) u)) := measure_mono hIcc_sub
    _ ≤ ∑' i : ℕ, volume (Set.range (fun t => inner ℝ (curves i t) u)) := measure_iUnion_le _
    _ ≤ ∑' i : ℕ, eVariationOn (curves i) Set.univ :=
          ENNReal.tsum_le_tsum fun i => arc_projection_volume_le (curves i) (hcont i) u hu

private lemma sqrt_two_le_totalLength {curves : ℕ → Arc}
    (hcont : ∀ i, Continuous (curves i))
    (hop : Opaque (⋃ i, Set.range (curves i))) :
    ENNReal.ofReal (Real.sqrt 2) ≤ totalLength curves := by
  let c : ℝ := 1 / Real.sqrt 2
  let u : Plane := EuclideanSpace.single 0 c + EuclideanSpace.single 1 c
  let d : Plane := EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (-1 : ℝ)
  let diag : Plane := EuclideanSpace.single 0 (1 : ℝ) + EuclideanSpace.single 1 (1 : ℝ)
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_ne : Real.sqrt 2 ≠ 0 := ne_of_gt hsqrt_pos
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hu0 : u 0 = c := by simp [u, PiLp.add_apply]
  have hu1 : u 1 = c := by simp [u, PiLp.add_apply]
  have hd_c0 : d 0 = 1 := by simp [d, PiLp.add_apply]
  have hd_c1 : d 1 = -1 := by simp [d, PiLp.add_apply]
  have hdiag0 : diag 0 = 1 := by simp [diag, PiLp.add_apply]
  have hdiag1 : diag 1 = 1 := by simp [diag, PiLp.add_apply]
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_eq_sqrt_real_inner]
    have huu : inner ℝ u u = 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, RCLike.inner_apply, hu0, hu1]
      simp only [conj_trivial]
      dsimp [c]
      field_simp [hsqrt_ne]
      rw [hsq2]
      ring
    rw [huu, Real.sqrt_one]
  have hd0 : d ≠ 0 := by
    intro h0
    have h10 : d 0 = 0 := by rw [h0]; simp
    linarith [hd_c0]
  have hdu : inner ℝ d u = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, RCLike.inner_apply,
      hd_c0, hd_c1, hu0, hu1]
    simp
  have hcov : ∀ s ∈ Set.Icc (0 : ℝ) (Real.sqrt 2), ∃ p ∈ square, inner ℝ p u = s := by
    intro s hs
    let r : ℝ := s / Real.sqrt 2
    have hr0 : 0 ≤ r := div_nonneg hs.1 (le_of_lt hsqrt_pos)
    have hr1 : r ≤ 1 := (div_le_one hsqrt_pos).mpr hs.2
    refine ⟨r • diag, ?_, ?_⟩
    · intro i
      fin_cases i
      · simpa [PiLp.smul_apply, hdiag0] using Set.mem_Icc.mpr ⟨hr0, hr1⟩
      · simpa [PiLp.smul_apply, hdiag1] using Set.mem_Icc.mpr ⟨hr0, hr1⟩
    · rw [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, RCLike.inner_apply]
      simp only [PiLp.smul_apply, smul_eq_mul, hdiag0, hdiag1, mul_one, hu0, hu1,
        conj_trivial]
      dsimp [r, c]
      field_simp [hsqrt_ne]
      rw [hsq2]
      ring
  simpa using directional_width_le_totalLength hcont hop hu_norm hd0 hdu hcov

def H1 : Prop :=
  ∀ curves : ℕ → Arc, (∀ i, Continuous (curves i)) →
    totalLength curves < ⊤ →
    (∀ i, BoundedVariationOn (curves i) Set.univ) →
    Opaque (⋃ i, Set.range (curves i)) →
    ENNReal.ofReal (Real.sqrt 2) ≤ totalLength curves →
    IsConnected (⋃ i, Set.range (curves i)) →
      ENNReal.ofReal (Real.sqrt 2 + Real.sqrt 6 / 2) ≤ totalLength curves

def H2 : Prop :=
  ∀ curves : ℕ → Arc, (∀ i, Continuous (curves i)) →
    totalLength curves < ⊤ →
    (∀ i, BoundedVariationOn (curves i) Set.univ) →
    Opaque (⋃ i, Set.range (curves i)) →
    ENNReal.ofReal (Real.sqrt 2) ≤ totalLength curves →
    ¬ IsConnected (⋃ i, Set.range (curves i)) →
      ENNReal.ofReal (Real.sqrt 2 + Real.sqrt 6 / 2) ≤ totalLength curves

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes.main := by
  intro h1 h2 curves hcont hfin hop
  have hbv : ∀ i, BoundedVariationOn (curves i) Set.univ := curves_boundedVariationOn hfin
  have hsqrt2 : ENNReal.ofReal (Real.sqrt 2) ≤ totalLength curves :=
    sqrt_two_le_totalLength hcont hop
  by_cases hconn : IsConnected (⋃ i, Set.range (curves i))
  · exact h1 curves hcont hfin hbv hop hsqrt2 hconn
  · exact h2 curves hcont hfin hbv hop hsqrt2 hconn

end OMA.R_wp_opaque_forest_problem_on_finding_opaque_sets_for_various_planar_shapes_R1
