import OMAStatements.S_mo_211499
import Mathlib

open OMA.S_mo_211499

private lemma periodic_neg_cos_two :
    Function.Periodic (fun t : ℝ => -Real.cos (2 * t)) (2 * Real.pi) := by
  intro t
  dsimp only
  have h : 2 * (t + 2 * Real.pi) = 2 * t + (2 : ℕ) * (2 * Real.pi) := by push_cast; ring
  rw [h, Real.cos_add_nat_mul_two_pi]

private lemma iteratedDeriv_two_cos (t : ℝ) :
    iteratedDeriv 2 Real.cos t = -Real.cos t := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have h1 : deriv Real.cos = fun x => -Real.sin x := by
    ext x
    exact Real.deriv_cos
  rw [h1]
  have h2 : HasDerivAt (fun x => -Real.sin x) (-Real.cos t) t :=
    (Real.hasDerivAt_sin t).neg
  exact h2.deriv

private lemma iteratedDeriv_two_neg_cos_two (t : ℝ) :
    iteratedDeriv 2 (fun s : ℝ => -Real.cos (2 * s)) t = 4 * Real.cos (2 * t) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have h1 : deriv (fun s : ℝ => -Real.cos (2 * s)) = fun s => 2 * Real.sin (2 * s) := by
    ext s
    have hmul : HasDerivAt (fun u : ℝ => 2 * u) 2 s := by
      simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
    have hcos : HasDerivAt (fun u : ℝ => Real.cos (2 * u)) (-Real.sin (2 * s) * 2) s :=
      (Real.hasDerivAt_cos (2 * s)).comp s hmul
    have hd : HasDerivAt (fun u : ℝ => -Real.cos (2 * u)) (2 * Real.sin (2 * s)) s := by
      have hneg := hcos.neg
      rwa [show -(-Real.sin (2 * s) * 2) = 2 * Real.sin (2 * s) by ring] at hneg
    exact hd.deriv
  rw [h1]
  have hmul : HasDerivAt (fun u : ℝ => 2 * u) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  have hsin : HasDerivAt (fun u : ℝ => Real.sin (2 * u)) (Real.cos (2 * t) * 2) t :=
    (Real.hasDerivAt_sin (2 * t)).comp t hmul
  have h2 : HasDerivAt (fun s : ℝ => 2 * Real.sin (2 * s)) (4 * Real.cos (2 * t)) t := by
    have hcm := hsin.const_mul (2 : ℝ)
    rwa [show 2 * (Real.cos (2 * t) * 2) = 4 * Real.cos (2 * t) by ring] at hcm
  exact h2.deriv

private lemma laplacian_cos_coord {n : ℕ} (i0 : Fin n) (x : Fin n → ℝ) :
    laplacian (fun y : Fin n → ℝ => Real.cos (y i0)) x = -(1 : ℝ) * Real.cos (x i0) := by
  unfold laplacian
  rw [Finset.sum_eq_single i0]
  · simp [Function.update_self, iteratedDeriv_two_cos]
  · intro i _ hi
    have hconst : (fun t : ℝ => Real.cos (Function.update x i t i0)) = fun _ => Real.cos (x i0) := by
      ext t
      rw [Function.update_of_ne hi.symm]
    rw [hconst, iteratedDeriv_succ, iteratedDeriv_one]
    simp [deriv_const]
  · intro h
    exact (h (Finset.mem_univ i0)).elim

private lemma laplacian_neg_cos_two_coord {n : ℕ} (i0 : Fin n) (x : Fin n → ℝ) :
    laplacian (fun y : Fin n → ℝ => -Real.cos (2 * y i0)) x =
      -(4 : ℝ) * (-Real.cos (2 * x i0)) := by
  unfold laplacian
  rw [Finset.sum_eq_single i0]
  · simp only [Function.update_self, iteratedDeriv_two_neg_cos_two]
    ring
  · intro i _ hi
    have hconst :
        (fun t : ℝ => -Real.cos (2 * Function.update x i t i0)) =
          fun _ => -Real.cos (2 * x i0) := by
      ext t
      rw [Function.update_of_ne hi.symm]
    rw [hconst, iteratedDeriv_succ, iteratedDeriv_one]
    simp [deriv_const]
  · intro h
    exact (h (Finset.mem_univ i0)).elim

private lemma hasFDerivAt_sum_cos {n : ℕ} (i0 : Fin n) (x : Fin n → ℝ) :
    HasFDerivAt
      (fun y : Fin n → ℝ => Real.cos (y i0) + -Real.cos (2 * y i0))
      ((-Real.sin (x i0) + 2 * Real.sin (2 * x i0)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i0)
      x := by
  have hproj : HasFDerivAt (fun y : Fin n → ℝ => y i0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i0).hasFDerivAt
  have h1 : HasDerivAt (fun t : ℝ => Real.cos t + -Real.cos (2 * t))
      (-Real.sin (x i0) + 2 * Real.sin (2 * x i0)) (x i0) := by
    have hc1 : HasDerivAt Real.cos (-Real.sin (x i0)) (x i0) := Real.hasDerivAt_cos (x i0)
    have hmul : HasDerivAt (fun u : ℝ => 2 * u) 2 (x i0) := by
      simpa using (hasDerivAt_id (x i0)).const_mul (2 : ℝ)
    have hc2 : HasDerivAt (fun u : ℝ => -Real.cos (2 * u)) (2 * Real.sin (2 * x i0)) (x i0) := by
      have hneg := ((Real.hasDerivAt_cos (2 * x i0)).comp (x i0) hmul).neg
      rwa [show -(-Real.sin (2 * x i0) * 2) = 2 * Real.sin (2 * x i0) by ring] at hneg
    exact hc1.add hc2
  exact h1.comp_hasFDerivAt x hproj

private lemma singularSet_eq_slice {n : ℕ} (i0 : Fin n) :
    singularSet (fun p : Torus n =>
      Real.cos_periodic.lift (p i0) + periodic_neg_cos_two.lift (p i0)) =
      {p : Torus n | p i0 = 0} := by
  set f : Torus n → ℝ := fun p =>
    Real.cos_periodic.lift (p i0) + periodic_neg_cos_two.lift (p i0)
  have hcomp : f ∘ proj n = fun y : Fin n → ℝ => Real.cos (y i0) + -Real.cos (2 * y i0) := by
    ext y
    simp [f, proj, Function.Periodic.lift_coe]
  ext p
  change (f p = 0 ∧ ∀ x : Fin n → ℝ, proj n x = p → fderiv ℝ (f ∘ proj n) x = 0) ↔ p i0 = 0
  constructor
  · rintro ⟨hf0, hdf0⟩
    have hex : ∃ x : Fin n → ℝ, proj n x = p := by
      choose x hx using fun i => Quotient.exists_rep (p i)
      exact ⟨x, funext hx⟩
    obtain ⟨x, rfl⟩ := hex
    have hfx : Real.cos (x i0) + -Real.cos (2 * x i0) = 0 := by
      simpa [f, proj, Function.Periodic.lift_coe] using hf0
    have hfd : fderiv ℝ (f ∘ proj n) x = 0 := hdf0 x rfl
    have hderiv0 : -Real.sin (x i0) + 2 * Real.sin (2 * x i0) = 0 := by
      have hfeq : fderiv ℝ (f ∘ proj n) x =
          (-Real.sin (x i0) + 2 * Real.sin (2 * x i0)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i0 := by
        rw [hcomp]
        exact (hasFDerivAt_sum_cos i0 x).fderiv
      rw [hfeq] at hfd
      have happ := congrArg (fun L => L (Pi.single i0 (1 : ℝ))) hfd
      simpa [Pi.single_eq_same] using happ
    have hcos_eq : Real.cos (x i0) = 1 := by
      have h2c : Real.cos (2 * x i0) = 2 * Real.cos (x i0) ^ 2 - 1 := Real.cos_two_mul (x i0)
      have h2s : Real.sin (2 * x i0) = 2 * Real.sin (x i0) * Real.cos (x i0) :=
        Real.sin_two_mul (x i0)
      have hpoly : (Real.cos (x i0) - 1) * (2 * Real.cos (x i0) + 1) = 0 := by
        nlinarith [hfx, h2c]
      rcases mul_eq_zero.mp hpoly with h1 | h2
      · linarith
      · have hc : Real.cos (x i0) = -(1 / 2 : ℝ) := by linarith
        have hs0 : Real.sin (x i0) = 0 := by nlinarith [hderiv0, h2s, hc]
        have hpyth := Real.sin_sq_add_cos_sq (x i0)
        nlinarith [hc, hs0, hpyth]
    rw [Real.cos_eq_one_iff] at hcos_eq
    obtain ⟨k, hk⟩ := hcos_eq
    simp only [proj]
    rw [AddCircle.coe_eq_zero_iff]
    exact ⟨k, by simpa [zsmul_eq_mul] using hk⟩
  · intro hp0
    constructor
    · have h0 : Real.cos_periodic.lift (0 : AddCircle (2 * Real.pi)) = 1 := by
        have := Real.cos_periodic.lift_coe (0 : ℝ)
        simpa using this
      have h1 : periodic_neg_cos_two.lift (0 : AddCircle (2 * Real.pi)) = -1 := by
        have := periodic_neg_cos_two.lift_coe (0 : ℝ)
        simpa using this
      simp [f, hp0, h0, h1]
    · intro x hx
      have hx0 : (x i0 : AddCircle (2 * Real.pi)) = 0 := by
        have := congrFun hx i0
        simpa [proj, hp0] using this
      rw [AddCircle.coe_eq_zero_iff] at hx0
      obtain ⟨k, hk⟩ := hx0
      have hxk : x i0 = (k : ℝ) * (2 * Real.pi) := by
        simpa [zsmul_eq_mul] using hk.symm
      have hsin1 : Real.sin (x i0) = 0 := by
        have h1k : x i0 = ((2 * k : ℤ) : ℝ) * Real.pi := by
          rw [hxk]; push_cast; ring
        rw [h1k]
        exact Real.sin_int_mul_pi (2 * k)
      have hsin2 : Real.sin (2 * x i0) = 0 := by
        have h2k : 2 * x i0 = ((4 * k : ℤ) : ℝ) * Real.pi := by
          rw [hxk]; push_cast; ring
        rw [h2k]
        exact Real.sin_int_mul_pi (4 * k)
      rw [hcomp, (hasFDerivAt_sum_cos i0 x).fderiv]
      simp [hsin1, hsin2]

private noncomputable def embedR {n : ℕ} (hn : 1 ≤ n) (y : Fin (n - 1) → ℝ) : Torus n :=
  fun i => if h : i.val = 0 then 0 else (y ⟨i.val - 1, by omega⟩ : AddCircle (2 * Real.pi))

private lemma embedR_lipschitz {n : ℕ} (hn : 1 ≤ n) :
    LipschitzWith 1 (embedR hn) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro y z
  simp only [NNReal.coe_one, one_mul]
  rw [dist_pi_le_iff dist_nonneg]
  intro i
  by_cases hi : i.val = 0
  · simp [embedR, hi]
  · simp only [embedR, hi, ↓reduceDIte]
    have hdist :
        dist (y ⟨i.val - 1, by omega⟩ : AddCircle (2 * Real.pi))
          (z ⟨i.val - 1, by omega⟩ : AddCircle (2 * Real.pi)) ≤
          dist (y ⟨i.val - 1, by omega⟩) (z ⟨i.val - 1, by omega⟩) := by
      rw [dist_eq_norm, dist_eq_norm, ← QuotientAddGroup.mk_sub]
      exact QuotientAddGroup.norm_mk_le_norm
    exact hdist.trans (dist_le_pi_dist y z ⟨i.val - 1, by omega⟩)

private lemma dimH_slice_eq {n : ℕ} (hn : 1 ≤ n) :
    dimH {p : Torus n | p ⟨0, hn⟩ = 0} = ((n - 1 : ℕ) : ENNReal) := by
  set S : Set (Torus n) := {p : Torus n | p ⟨0, hn⟩ = 0}
  apply le_antisymm
  · have hsub : S ⊆ Set.range (embedR hn) := by
      intro p hp
      have hp0 : p ⟨0, hn⟩ = 0 := hp
      choose y hy using fun j : Fin (n - 1) => Quotient.exists_rep (p ⟨j.val + 1, by omega⟩)
      refine ⟨y, ?_⟩
      ext i
      by_cases hi : i.val = 0
      · have hi0 : i = ⟨0, hn⟩ := Fin.ext hi
        simp [embedR, hi0, hp0]
      · simp only [embedR, hi, ↓reduceDIte]
        have heq : (⟨i.val - 1 + 1, by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
        simpa [heq] using hy ⟨i.val - 1, by omega⟩
    calc
      dimH S ≤ dimH (Set.range (embedR hn)) := dimH_mono hsub
      _ ≤ dimH (Set.univ : Set (Fin (n - 1) → ℝ)) := (embedR_lipschitz hn).dimH_range_le
      _ = ((n - 1 : ℕ) : ENNReal) := Real.dimH_univ_pi_fin (n - 1)
  · set B : Set (Fin (n - 1) → ℝ) := Metric.ball (0 : Fin (n - 1) → ℝ) 1
    have hB_dim : dimH B = ((n - 1 : ℕ) : ENNReal) := by
      have hnhds : B ∈ nhds (0 : Fin (n - 1) → ℝ) := Metric.ball_mem_nhds 0 zero_lt_one
      rw [Real.dimH_of_mem_nhds hnhds, Module.finrank_fin_fun]
    have hsub : embedR hn '' B ⊆ S := by
      rintro _ ⟨y, _, rfl⟩
      simp [S, embedR]
    let g : B → Torus n := fun y => embedR hn y.1
    have hg_iso : Isometry g := by
      rw [isometry_iff_dist_eq]
      intro y z
      have hdist_yz : dist y.1 z.1 < 2 := by
        have hy : dist y.1 0 < 1 := Metric.mem_ball.mp y.2
        have hz : dist z.1 0 < 1 := Metric.mem_ball.mp z.2
        calc
          dist y.1 z.1 ≤ dist y.1 0 + dist 0 z.1 := dist_triangle _ _ _
          _ = dist y.1 0 + dist z.1 0 := by rw [dist_comm 0 z.1]
          _ < 1 + 1 := add_lt_add hy hz
          _ = 2 := by norm_num
      have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hcoord : ∀ j : Fin (n - 1),
          dist (y.1 j : AddCircle (2 * Real.pi)) (z.1 j : AddCircle (2 * Real.pi)) =
            dist (y.1 j) (z.1 j) := by
        intro j
        rw [dist_eq_norm, dist_eq_norm, ← QuotientAddGroup.mk_sub, Real.norm_eq_abs]
        rw [AddCircle.norm_coe_eq_abs_iff (p := 2 * Real.pi) hpi_ne]
        have hj : |y.1 j - z.1 j| ≤ dist y.1 z.1 := by
          simpa [Real.dist_eq] using dist_le_pi_dist y.1 z.1 j
        have hpi : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
        have habs : |2 * Real.pi| / 2 = Real.pi := by
          rw [abs_of_pos (by positivity)]; ring
        linarith
      apply le_antisymm
      · change dist (g y) (g z) ≤ dist y.1 z.1
        have hle1 := (embedR_lipschitz hn).dist_le_mul y.1 z.1
        simpa [g] using hle1
      · change dist y.1 z.1 ≤ dist (g y) (g z)
        rw [dist_pi_le_iff dist_nonneg]
        intro j
        have hle := dist_le_pi_dist (g y) (g z) ⟨j.val + 1, by omega⟩
        have hne : (⟨j.val + 1, by omega⟩ : Fin n).val ≠ 0 := by simp
        simpa [g, embedR, hne, hcoord j] using hle
    have hrange : Set.range g = embedR hn '' B := by
      ext p
      simp [g, Set.mem_range, Set.mem_image]
    have hdim_img : dimH (embedR hn '' B) = dimH B := by
      rw [← hrange, ← Set.image_univ, hg_iso.dimH_image]
      have hsub_iso : Isometry (Subtype.val : B → (Fin (n - 1) → ℝ)) := isometry_subtype_coe
      rw [← hsub_iso.dimH_image Set.univ, Set.image_univ, Subtype.range_coe]
    calc
      ((n - 1 : ℕ) : ENNReal) = dimH B := hB_dim.symm
      _ = dimH (embedR hn '' B) := hdim_img.symm
      _ ≤ dimH S := dimH_mono hsub

theorem OMA.solution : type_of% @OMA.S_mo_211499.main := by
  intro n hn
  have hn1 : 1 ≤ n := by omega
  let i0 : Fin n := ⟨0, hn1⟩
  let φ₁ : Torus n → ℝ := fun p => Real.cos_periodic.lift (p i0)
  let φ₂ : Torus n → ℝ := fun p => periodic_neg_cos_two.lift (p i0)
  refine ⟨φ₁, φ₂, 1, 4, by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · have hcomp : φ₁ ∘ proj n = fun x : Fin n → ℝ => Real.cos (x i0) := by
        ext x; simp [φ₁, proj, Function.Periodic.lift_coe]
      rw [hcomp]
      exact Real.contDiff_cos.comp (contDiff_apply ℝ ℝ i0)
    · refine ⟨proj n (fun _ => 0), ?_⟩
      change Real.cos_periodic.lift ((0 : ℝ) : AddCircle (2 * Real.pi)) ≠ 0
      rw [Function.Periodic.lift_coe]
      norm_num
    · intro x
      have hcomp : φ₁ ∘ proj n = fun y : Fin n → ℝ => Real.cos (y i0) := by
        ext y; simp [φ₁, proj, Function.Periodic.lift_coe]
      rw [hcomp]
      exact laplacian_cos_coord i0 x
  · refine ⟨?_, ?_, ?_⟩
    · have hcomp : φ₂ ∘ proj n = fun x : Fin n → ℝ => -Real.cos (2 * x i0) := by
        ext x; simp [φ₂, proj, Function.Periodic.lift_coe]
      rw [hcomp]
      exact (Real.contDiff_cos.comp (contDiff_const.mul (contDiff_apply ℝ ℝ i0))).neg
    · refine ⟨proj n (fun _ => 0), ?_⟩
      change periodic_neg_cos_two.lift ((0 : ℝ) : AddCircle (2 * Real.pi)) ≠ 0
      rw [Function.Periodic.lift_coe]
      norm_num
    · intro x
      have hcomp : φ₂ ∘ proj n = fun y : Fin n → ℝ => -Real.cos (2 * y i0) := by
        ext y; simp [φ₂, proj, Function.Periodic.lift_coe]
      rw [hcomp]
      exact laplacian_neg_cos_two_coord i0 x
  · refine ⟨proj n (fun _ => Real.pi / 2), ?_⟩
    simp only [φ₁, φ₂, proj, Function.Periodic.lift_coe]
    have h2 : 2 * (Real.pi / 2) = Real.pi := by ring
    rw [h2, Real.cos_pi_div_two, Real.cos_pi]
    norm_num
  · rw [singularSet_eq_slice i0]
    exact dimH_slice_eq hn1
  · rw [singularSet_eq_slice i0, dimH_slice_eq hn1]
    exact_mod_cast (show n - 2 < n - 1 by omega)
