import OMAStatements.S_mo_504412
import Mathlib

open MeasureTheory Filter Topology

namespace OMA_mo_504412

/-! ### 1D `C¹` cutoff function -/

private def clamp12 (s : ℝ) : ℝ := max 1 (min 2 s)

private def chiPos (s : ℝ) : ℝ := (2 - clamp12 s) ^ 2 * (2 * clamp12 s - 1)

private def chiPosDeriv (s : ℝ) : ℝ := 6 * (2 - clamp12 s) * (1 - clamp12 s)

private def chi (t : ℝ) : ℝ := chiPos |t|

private def chiDeriv (t : ℝ) : ℝ := chiPosDeriv t - chiPosDeriv (-t)

private lemma one_le_clamp12 (s : ℝ) : 1 ≤ clamp12 s := le_max_left _ _

private lemma clamp12_le_two (s : ℝ) : clamp12 s ≤ 2 :=
  max_le (by norm_num) (min_le_left _ _)

private lemma clamp12_of_le_one {s : ℝ} (hs : s ≤ 1) : clamp12 s = 1 := by
  unfold clamp12
  rw [min_eq_right (by linarith), max_eq_left hs]

private lemma clamp12_of_mem_Icc {s : ℝ} (h1 : 1 ≤ s) (h2 : s ≤ 2) : clamp12 s = s := by
  unfold clamp12
  rw [min_eq_right h2, max_eq_right h1]

private lemma clamp12_of_two_le {s : ℝ} (hs : 2 ≤ s) : clamp12 s = 2 := by
  unfold clamp12
  rw [min_eq_left hs, max_eq_right (by norm_num)]

private lemma chiPos_of_le_one {s : ℝ} (hs : s ≤ 1) : chiPos s = 1 := by
  unfold chiPos
  rw [clamp12_of_le_one hs]
  norm_num

private lemma chiPos_of_two_le {s : ℝ} (hs : 2 ≤ s) : chiPos s = 0 := by
  unfold chiPos
  rw [clamp12_of_two_le hs]
  norm_num

private lemma chiPosDeriv_of_le_one {s : ℝ} (hs : s ≤ 1) : chiPosDeriv s = 0 := by
  unfold chiPosDeriv
  rw [clamp12_of_le_one hs]
  norm_num

private lemma chiPosDeriv_of_two_le {s : ℝ} (hs : 2 ≤ s) : chiPosDeriv s = 0 := by
  unfold chiPosDeriv
  rw [clamp12_of_two_le hs]
  norm_num

private lemma chiPos_nonneg (s : ℝ) : 0 ≤ chiPos s := by
  unfold chiPos
  have h1 := one_le_clamp12 s
  have h2 := clamp12_le_two s
  nlinarith [sq_nonneg (2 - clamp12 s)]

private lemma chiPos_le_one (s : ℝ) : chiPos s ≤ 1 := by
  unfold chiPos
  have h1 := one_le_clamp12 s
  have h2 := clamp12_le_two s
  have hdiff : 1 - (2 - clamp12 s) ^ 2 * (2 * clamp12 s - 1) =
      (clamp12 s - 1) ^ 2 * (5 - 2 * clamp12 s) := by ring
  nlinarith [sq_nonneg (clamp12 s - 1)]

private lemma abs_chiPosDeriv_le (s : ℝ) : |chiPosDeriv s| ≤ 2 := by
  unfold chiPosDeriv
  have h1 := one_le_clamp12 s
  have h2 := clamp12_le_two s
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (2 * clamp12 s - 3)]

private lemma hasDerivAt_poly (s : ℝ) :
    HasDerivAt (fun x : ℝ => (2 - x) ^ 2 * (2 * x - 1)) (6 * (2 - s) * (1 - s)) s := by
  have ha : HasDerivAt (fun x : ℝ => 2 - x) (-1) s := by
    refine ((hasDerivAt_const s (2 : ℝ)).sub (hasDerivAt_id s)).congr_deriv ?_
    ring
  have h1 : HasDerivAt (fun x : ℝ => (2 - x) ^ 2) (2 * (2 - s) * (-1)) s := by
    have hsq : (fun x : ℝ => (2 - x) ^ 2) = fun x => (2 - x) * (2 - x) := by
      funext x; exact sq _
    rw [hsq]
    exact (ha.mul ha).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x : ℝ => 2 * x - 1) 2 s := by
    refine (((hasDerivAt_id s).const_mul (2 : ℝ)).sub (hasDerivAt_const s (1 : ℝ))).congr_deriv ?_
    ring
  exact (h1.mul h2).congr_deriv (by ring)

private lemma hasDerivAt_chiPos (s : ℝ) : HasDerivAt chiPos (chiPosDeriv s) s := by
  rcases lt_trichotomy s 1 with hlt1 | rfl | hgt1
  · have hmem : Set.Iio (1 : ℝ) ∈ 𝓝 s := Iio_mem_nhds hlt1
    have hconst : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 s := hasDerivAt_const s 1
    rw [chiPosDeriv_of_le_one hlt1.le]
    exact hconst.congr_of_eventuallyEq (Filter.eventually_of_mem hmem fun x hx =>
      chiPos_of_le_one (le_of_lt hx))
  · rw [chiPosDeriv_of_le_one le_rfl]
    have hL : HasDerivWithinAt chiPos 0 (Set.Iic (1 : ℝ)) 1 := by
      refine (hasDerivAt_const (1 : ℝ) (1 : ℝ)).hasDerivWithinAt.congr ?_ (chiPos_of_le_one le_rfl)
      intro x hx
      exact chiPos_of_le_one hx
    have hR : HasDerivWithinAt chiPos 0 (Set.Icc (1 : ℝ) 2) 1 := by
      have hp : HasDerivAt (fun x : ℝ => (2 - x) ^ 2 * (2 * x - 1)) 0 1 := by
        simpa using hasDerivAt_poly 1
      refine hp.hasDerivWithinAt.congr ?_ (by simp [chiPos, clamp12_of_le_one le_rfl])
      intro x hx
      unfold chiPos
      rw [clamp12_of_mem_Icc hx.1 hx.2]
    have hU : HasDerivWithinAt chiPos 0 (Set.Iic (1 : ℝ) ∪ Set.Icc 1 2) 1 := hL.union hR
    have hsub : Set.Iic (1 : ℝ) ∪ Set.Icc 1 2 = Set.Iic 2 := by
      ext x
      simp only [Set.mem_union, Set.mem_Iic, Set.mem_Icc]
      constructor
      · rintro (h | ⟨_, h⟩) <;> linarith
      · intro h; by_cases hx : x ≤ 1
        · exact Or.inl hx
        · exact Or.inr ⟨by linarith, h⟩
    rw [hsub] at hU
    exact hU.hasDerivAt (Iic_mem_nhds (by norm_num))
  · rcases lt_trichotomy s 2 with hlt2 | rfl | hgt2
    · have hmem : Set.Ioo (1 : ℝ) 2 ∈ 𝓝 s := Ioo_mem_nhds hgt1 hlt2
      have hp := hasDerivAt_poly s
      have hderiv : chiPosDeriv s = 6 * (2 - s) * (1 - s) := by
        unfold chiPosDeriv
        rw [clamp12_of_mem_Icc hgt1.le hlt2.le]
      rw [hderiv]
      exact hp.congr_of_eventuallyEq (Filter.eventually_of_mem hmem fun x hx => by
        unfold chiPos
        rw [clamp12_of_mem_Icc hx.1.le hx.2.le])
    · rw [chiPosDeriv_of_two_le le_rfl]
      have hL : HasDerivWithinAt chiPos 0 (Set.Icc (1 : ℝ) 2) 2 := by
        have hp : HasDerivAt (fun x : ℝ => (2 - x) ^ 2 * (2 * x - 1)) 0 2 := by
          simpa using hasDerivAt_poly 2
        refine hp.hasDerivWithinAt.congr ?_ (by simp [chiPos, clamp12_of_two_le le_rfl])
        intro x hx
        unfold chiPos
        rw [clamp12_of_mem_Icc hx.1 hx.2]
      have hR : HasDerivWithinAt chiPos 0 (Set.Ici (2 : ℝ)) 2 := by
        refine (hasDerivAt_const (2 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr ?_ (chiPos_of_two_le le_rfl)
        intro x hx
        exact chiPos_of_two_le hx
      have hU : HasDerivWithinAt chiPos 0 (Set.Icc (1 : ℝ) 2 ∪ Set.Ici 2) 2 := hL.union hR
      have hsub : Set.Icc (1 : ℝ) 2 ∪ Set.Ici 2 = Set.Ici 1 := by
        ext x
        simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ici]
        constructor
        · rintro (⟨h, _⟩ | h) <;> linarith
        · intro h; by_cases hx : x ≤ 2
          · exact Or.inl ⟨h, hx⟩
          · exact Or.inr (by linarith)
      rw [hsub] at hU
      exact hU.hasDerivAt (Ici_mem_nhds (by norm_num))
    · have hmem : Set.Ioi (2 : ℝ) ∈ 𝓝 s := Ioi_mem_nhds hgt2
      have hconst : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 s := hasDerivAt_const s 0
      rw [chiPosDeriv_of_two_le hgt2.le]
      exact hconst.congr_of_eventuallyEq (Filter.eventually_of_mem hmem fun x hx =>
        chiPos_of_two_le (le_of_lt hx))

private lemma chi_nonneg (t : ℝ) : 0 ≤ chi t := chiPos_nonneg |t|

private lemma chi_le_one (t : ℝ) : chi t ≤ 1 := chiPos_le_one |t|

private lemma chi_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) : chi t = 1 := chiPos_of_le_one ht

private lemma chi_of_two_le_abs {t : ℝ} (ht : 2 ≤ |t|) : chi t = 0 := chiPos_of_two_le ht

private lemma abs_chiDeriv_le (t : ℝ) : |chiDeriv t| ≤ 2 := by
  unfold chiDeriv
  by_cases ht : 0 ≤ t
  · rw [chiPosDeriv_of_le_one (s := -t) (by linarith), sub_zero]
    exact abs_chiPosDeriv_le t
  · rw [chiPosDeriv_of_le_one (s := t) (by linarith), zero_sub, abs_neg]
    exact abs_chiPosDeriv_le (-t)

private lemma continuous_chi : Continuous chi := by
  unfold chi chiPos clamp12
  fun_prop

private lemma continuous_chiDeriv : Continuous chiDeriv := by
  unfold chiDeriv chiPosDeriv clamp12
  fun_prop

private lemma hasDerivAt_chi (t : ℝ) : HasDerivAt chi (chiDeriv t) t := by
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have hmem : Set.Iio (0 : ℝ) ∈ 𝓝 t := Iio_mem_nhds hlt
    have hcomp : HasDerivAt (fun x : ℝ => chiPos (-x)) (chiPosDeriv (-t) * (-1)) t :=
      (hasDerivAt_chiPos (-t)).comp t (hasDerivAt_neg t)
    have hval : chiDeriv t = chiPosDeriv (-t) * (-1) := by
      unfold chiDeriv
      rw [chiPosDeriv_of_le_one (s := t) (by linarith)]
      ring
    rw [hval]
    exact hcomp.congr_of_eventuallyEq (Filter.eventually_of_mem hmem fun x hx => by
      unfold chi
      rw [abs_of_neg hx])
  · have hmem : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
    have hval : chiDeriv 0 = 0 := by simp [chiDeriv]
    rw [hval]
    exact (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem hmem fun x hx => chi_of_abs_le_one (abs_le.mpr ⟨hx.1.le, hx.2.le⟩))
  · have hmem : Set.Ioi (0 : ℝ) ∈ 𝓝 t := Ioi_mem_nhds hgt
    have hval : chiDeriv t = chiPosDeriv t := by
      unfold chiDeriv
      rw [chiPosDeriv_of_le_one (s := -t) (by linarith), sub_zero]
    rw [hval]
    exact (hasDerivAt_chiPos t).congr_of_eventuallyEq (Filter.eventually_of_mem hmem fun x hx => by
      unfold chi
      rw [abs_of_pos hx])

/-! ### Coordinates, product cutoff, Gaussian weight, and Fubini on boxes -/

section DimSucc

variable {m : ℕ}

private abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin (m + 1))

private noncomputable def eb (i : Fin (m + 1)) : E m :=
  EuclideanSpace.basisFun (Fin (m + 1)) ℝ i

private lemma toLp_insertNth_eq_add_smul (i : Fin (m + 1)) (t : ℝ) (y : Fin m → ℝ) :
    WithLp.toLp 2 (i.insertNth t y) = WithLp.toLp 2 (i.insertNth 0 y) + t • eb i := by
  ext j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, eb,
    EuclideanSpace.basisFun_apply]
  refine Fin.succAboveCases i ?_ ?_ j
  · simp
  · intro k
    have hne : i.succAbove k ≠ i := Fin.succAbove_ne i k
    simp [Fin.insertNth_apply_succAbove, hne]

private lemma hasDerivAt_toLp_insertNth (i : Fin (m + 1)) (y : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => WithLp.toLp 2 (i.insertNth s y)) (eb i) t := by
  have h : (fun s : ℝ => WithLp.toLp 2 (i.insertNth s y)) =
      fun s : ℝ => WithLp.toLp 2 (i.insertNth 0 y) + s • eb i := by
    funext s; exact toLp_insertNth_eq_add_smul i s y
  rw [h]
  simpa using ((hasDerivAt_id t).smul_const (eb i)).const_add (WithLp.toLp 2 (i.insertNth 0 y))

private lemma hasDerivAt_u_insertNth {u : E m → ℝ} (hu : ContDiff ℝ 2 u)
    (i : Fin (m + 1)) (y : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => u (WithLp.toLp 2 (i.insertNth s y)))
      (fderiv ℝ u (WithLp.toLp 2 (i.insertNth t y)) (eb i)) t := by
  have hdiff : DifferentiableAt ℝ u (WithLp.toLp 2 (i.insertNth t y)) :=
    (hu.differentiable (by norm_num)).differentiableAt
  exact hdiff.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_toLp_insertNth i y t)

private lemma hasDerivAt_du_insertNth {u : E m → ℝ} (hu : ContDiff ℝ 2 u)
    (i : Fin (m + 1)) (y : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => fderiv ℝ u (WithLp.toLp 2 (i.insertNth s y)) (eb i))
      (iteratedFDeriv ℝ 2 u (WithLp.toLp 2 (i.insertNth t y)) ![eb i, eb i]) t := by
  have hcd1 : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ u) (WithLp.toLp 2 (i.insertNth t y)) :=
    (hcd1.differentiable (by norm_num)).differentiableAt
  have h1 : HasFDerivAt (fun z : E m => fderiv ℝ u z (eb i))
      ((ContinuousLinearMap.apply ℝ ℝ (eb i)).comp
        (fderiv ℝ (fderiv ℝ u) (WithLp.toLp 2 (i.insertNth t y))))
      (WithLp.toLp 2 (i.insertNth t y)) :=
    (ContinuousLinearMap.apply ℝ ℝ (eb i)).hasFDerivAt.comp _ hdiff.hasFDerivAt
  have h2 := h1.comp_hasDerivAt t (hasDerivAt_toLp_insertNth i y t)
  exact h2.congr_deriv (by
    simp [ContinuousLinearMap.comp_apply, iteratedFDeriv_two_apply])

private lemma fderiv_apply_self_eq_sum (u : E m → ℝ) (x : Fin (m + 1) → ℝ) :
    fderiv ℝ u (WithLp.toLp 2 x) (WithLp.toLp 2 x) =
      ∑ i : Fin (m + 1), x i * fderiv ℝ u (WithLp.toLp 2 x) (eb i) := by
  have hx : WithLp.toLp 2 x = ∑ i : Fin (m + 1), x i • eb i := by
    simpa [eb, EuclideanSpace.basisFun_repr] using
      ((EuclideanSpace.basisFun (Fin (m + 1)) ℝ).sum_repr (WithLp.toLp 2 x)).symm
  conv_lhs => arg 2; rw [hx]
  simp [map_sum, map_smul, smul_eq_mul]

private lemma laplacian_eq_sum (u : E m → ℝ) (x : Fin (m + 1) → ℝ) :
    Laplacian.laplacian u (WithLp.toLp 2 x) =
      ∑ i : Fin (m + 1), iteratedFDeriv ℝ 2 u (WithLp.toLp 2 x) ![eb i, eb i] := by
  have h := InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (EuclideanSpace.basisFun (Fin (m + 1)) ℝ)
  exact congrFun h (WithLp.toLp 2 x)

private noncomputable def phi (R : ℝ) (x : Fin (m + 1) → ℝ) : ℝ :=
  ∏ j : Fin (m + 1), chi (x j / R)

private noncomputable def phiDeriv (R : ℝ) (i : Fin (m + 1)) (x : Fin (m + 1) → ℝ) : ℝ :=
  (chiDeriv (x i / R) / R) * ∏ k : Fin m, chi (x (i.succAbove k) / R)

private lemma continuous_phi (R : ℝ) : Continuous (phi (m := m) R) := by
  unfold phi
  refine continuous_finsetProd _ fun j _ => ?_
  exact continuous_chi.comp (((continuous_apply (A := fun _ : Fin (m + 1) => ℝ) j)).div_const R)

private lemma continuous_phiDeriv (R : ℝ) (i : Fin (m + 1)) :
    Continuous (phiDeriv (m := m) R i) := by
  unfold phiDeriv
  refine ((continuous_chiDeriv.comp
      (((continuous_apply (A := fun _ : Fin (m + 1) => ℝ) i)).div_const R)).div_const R).mul ?_
  refine continuous_finsetProd _ fun k _ => ?_
  exact continuous_chi.comp
    (((continuous_apply (A := fun _ : Fin (m + 1) => ℝ) (i.succAbove k))).div_const R)

private lemma phi_insertNth (R : ℝ) (i : Fin (m + 1)) (t : ℝ) (y : Fin m → ℝ) :
    phi R (i.insertNth t y) = chi (t / R) * ∏ k : Fin m, chi (y k / R) := by
  unfold phi
  rw [Fin.prod_univ_succAbove _ i]
  simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

private lemma hasDerivAt_phi_insertNth (R : ℝ) (i : Fin (m + 1)) (y : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => phi R (i.insertNth s y))
      (phiDeriv R i (i.insertNth t y)) t := by
  have hfn : (fun s : ℝ => phi R (i.insertNth s y)) =
      fun s : ℝ => chi (s / R) * ∏ k : Fin m, chi (y k / R) := by
    funext s; exact phi_insertNth R i s y
  rw [hfn]
  have hd : HasDerivAt (fun s : ℝ => s / R) (1 / R) t := (hasDerivAt_id t).div_const R
  have h1 : HasDerivAt (fun s : ℝ => chi (s / R)) (chiDeriv (t / R) / R) t := by
    refine ((hasDerivAt_chi (t / R)).comp t hd).congr_deriv ?_
    ring
  refine (h1.mul_const (∏ k : Fin m, chi (y k / R))).congr_deriv ?_
  unfold phiDeriv
  simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

private lemma abs_phiDeriv_le {R : ℝ} (hR : 0 < R) (i : Fin (m + 1)) (x : Fin (m + 1) → ℝ) :
    |phiDeriv R i x| ≤ 2 / R := by
  unfold phiDeriv
  rw [abs_mul, abs_div, abs_of_pos hR]
  have hprod_nonneg : 0 ≤ ∏ k : Fin m, chi (x (i.succAbove k) / R) :=
    Finset.prod_nonneg fun k _ => chi_nonneg _
  have hprod_le : ∏ k : Fin m, chi (x (i.succAbove k) / R) ≤ 1 :=
    Finset.prod_le_one (fun k _ => chi_nonneg _) (fun k _ => chi_le_one _)
  rw [abs_of_nonneg hprod_nonneg]
  calc |chiDeriv (x i / R)| / R * ∏ k : Fin m, chi (x (i.succAbove k) / R)
      ≤ |chiDeriv (x i / R)| / R * 1 := by
        exact mul_le_mul_of_nonneg_left hprod_le (div_nonneg (abs_nonneg _) hR.le)
    _ = |chiDeriv (x i / R)| / R := mul_one _
    _ ≤ 2 / R := div_le_div_of_nonneg_right (abs_chiDeriv_le _) hR.le

private lemma phi_eq_one_of_forall_abs_le {R : ℝ} (hR : 0 < R) {x : Fin (m + 1) → ℝ}
    (hx : ∀ j, |x j| ≤ R) : phi R x = 1 := by
  unfold phi
  refine Finset.prod_eq_one fun j _ => chi_of_abs_le_one ?_
  rw [abs_div, abs_of_pos hR, div_le_one hR]
  exact hx j

private lemma phi_insertNth_eq_zero {R : ℝ} (hR : 0 < R) (i : Fin (m + 1)) (t : ℝ)
    (y : Fin m → ℝ) (ht : 2 * R ≤ |t|) : phi R (i.insertNth t y) = 0 := by
  rw [phi_insertNth]
  have hchi : chi (t / R) = 0 := by
    apply chi_of_two_le_abs
    rw [abs_div, abs_of_pos hR, le_div_iff₀ hR]
    exact ht
  rw [hchi, zero_mul]

private noncomputable def weight (β : ℝ) (x : Fin (m + 1) → ℝ) : ℝ :=
  Real.exp (-(β / 2) * ∑ j : Fin (m + 1), (x j) ^ 2)

private lemma weight_pos (β : ℝ) (x : Fin (m + 1) → ℝ) : 0 < weight β x :=
  Real.exp_pos _

private lemma weight_le_one {β : ℝ} (hβ : 0 < β) (x : Fin (m + 1) → ℝ) : weight β x ≤ 1 := by
  unfold weight
  rw [Real.exp_le_one_iff]
  have hsum : 0 ≤ ∑ j : Fin (m + 1), (x j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  nlinarith

private lemma continuous_weight (β : ℝ) : Continuous (weight (m := m) β) := by
  unfold weight
  refine Real.continuous_exp.comp (continuous_const.mul ?_)
  exact continuous_finsetSum _ fun j _ => (continuous_apply j).pow 2

private lemma hasDerivAt_weight_insertNth (β : ℝ) (i : Fin (m + 1)) (y : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => weight β (i.insertNth s y))
      (-β * t * weight β (i.insertNth t y)) t := by
  have hsum : ∀ s : ℝ, ∑ j : Fin (m + 1), (i.insertNth s y j) ^ 2 =
      s ^ 2 + ∑ k : Fin m, (y k) ^ 2 := by
    intro s
    rw [Fin.sum_univ_succAbove _ i]
    simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  have h1 : HasDerivAt (fun s : ℝ => -(β / 2) * ∑ j : Fin (m + 1), (i.insertNth s y j) ^ 2)
      (-β * t) t := by
    simp_rw [hsum]
    have hsq : HasDerivAt (fun s : ℝ => s ^ 2 + ∑ k : Fin m, (y k) ^ 2) (2 * t) t :=
      (((hasDerivAt_id t).pow 2).add_const (∑ k : Fin m, (y k) ^ 2)).congr_deriv (by
        simp [pow_one])
    exact (hsq.const_mul (-(β / 2))).congr_deriv (by ring)
  exact h1.exp.congr_deriv (by simp [weight, mul_comm])

private def box (m : ℕ) (a : ℝ) : Set (Fin (m + 1) → ℝ) :=
  Set.Icc (fun _ => -a) (fun _ => a)

private lemma setIntegral_box_eq_zero_of_hasDerivAt {a : ℝ} (ha : 0 < a)
    (i : Fin (m + 1)) {F g : (Fin (m + 1) → ℝ) → ℝ}
    (hg : Continuous g)
    (hderiv : ∀ (y : Fin m → ℝ) (t : ℝ),
      HasDerivAt (fun s => F (i.insertNth s y)) (g (i.insertNth t y)) t)
    (hpos : ∀ y : Fin m → ℝ, F (i.insertNth a y) = 0)
    (hneg : ∀ y : Fin m → ℝ, F (i.insertNth (-a) y) = 0) :
    ∫ x in box m a, g x = 0 := by
  set e : ℝ × (Fin m → ℝ) ≃ᵐ (Fin (m + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
  have hem : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) i).symm _
  have heπ : e ⁻¹' box m a =
      Set.Icc (-a) a ×ˢ Set.Icc (fun _ : Fin m => -a) (fun _ : Fin m => a) := by
    ext ⟨t, y⟩
    simp only [Set.mem_preimage, box, Set.mem_Icc, Set.mem_prod, Pi.le_def,
      e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
      i.forall_iff_succAbove, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    tauto
  have hint : IntegrableOn g (box m a) volume :=
    hg.continuousOn.integrableOn_compact isCompact_Icc
  have hint' : IntegrableOn (g ∘ e)
      (Set.Icc (-a) a ×ˢ Set.Icc (fun _ : Fin m => -a) (fun _ : Fin m => a)) volume := by
    rw [← heπ]
    exact (hem.integrableOn_comp_preimage e.measurableEmbedding).mpr hint
  rw [← hem.map_eq, setIntegral_map_equiv, heπ, Measure.volume_eq_prod, ← Measure.prod_restrict]
  rw [integral_prod_symm (fun p => g (e p)) (by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hint')]
  have hinner : ∀ y : Fin m → ℝ, ∫ t in Set.Icc (-a) a, g (e (t, y)) = 0 := by
    intro y
    have hcont_t : Continuous (fun t : ℝ => g (i.insertNth t y)) := by
      have hins : Continuous (fun t : ℝ => (i.insertNth t y : Fin (m + 1) → ℝ)) :=
        (PiLp.continuous_ofLp 2 (fun _ : Fin (m + 1) => ℝ)).comp
          (continuous_iff_continuousAt.mpr fun t => (hasDerivAt_toLp_insertNth i y t).continuousAt)
      exact hg.comp hins
    have hftc : ∫ t in (-a)..a, g (i.insertNth t y) =
        F (i.insertNth a y) - F (i.insertNth (-a) y) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hderiv y t)
        (hcont_t.intervalIntegrable (-a) a)
    rw [hpos y, hneg y, sub_self] at hftc
    have hIcc : ∫ t in Set.Icc (-a) a, g (i.insertNth t y) =
        ∫ t in (-a)..a, g (i.insertNth t y) := by
      rw [intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]
    simpa [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv] using hIcc.trans hftc
  simp [hinner]

private lemma energy_bound {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {u : E m → ℝ} (hu : ContDiff ℝ 2 u) (hL2 : MemLp u 2)
    (hpde : ∀ x, -(Laplacian.laplacian u x) + α * u x + β * fderiv ℝ u x x = 0)
    {M R : ℝ} (hM : 1 ≤ M) (hMR : M ≤ R) :
    α * ∫ x in box m M, weight β x * (u (WithLp.toLp 2 x)) ^ 2 ≤
      (4 * ((m + 1 : ℕ) : ℝ) / R ^ 2) * ∫ x : Fin (m + 1) → ℝ, (u (WithLp.toLp 2 x)) ^ 2 := by
  have hR : 0 < R := by linarith
  have h2R : 0 < 2 * R := by linarith
  let U : (Fin (m + 1) → ℝ) → ℝ := fun x => u (WithLp.toLp 2 x)
  let DU : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ := fun i x => fderiv ℝ u (WithLp.toLp 2 x) (eb i)
  let D2U : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ :=
    fun i x => iteratedFDeriv ℝ 2 u (WithLp.toLp 2 x) ![eb i, eb i]
  have hcont_toLp : Continuous (WithLp.toLp 2 : (Fin (m + 1) → ℝ) → E m) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin (m + 1) => ℝ))
  have hcont_U : Continuous U := hu.continuous.comp hcont_toLp
  have hcont_DU : ∀ i, Continuous (DU i) := fun i => by
    have hcd1 : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
    exact ((ContinuousLinearMap.apply ℝ ℝ (eb i)).continuous.comp hcd1.continuous).comp hcont_toLp
  have hcont_D2U : ∀ i, Continuous (D2U i) := fun i => by
    have hc2 : Continuous (iteratedFDeriv ℝ 2 u) := hu.continuous_iteratedFDeriv le_rfl
    have hev : Continuous (fun f : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E m) ℝ =>
        f ![eb i, eb i]) := continuous_eval_const ![eb i, eb i]
    exact (hev.comp hc2).comp hcont_toLp
  let dF : Fin (m + 1) → (Fin (m + 1) → ℝ) → ℝ := fun i x =>
    2 * phi R x * phiDeriv R i x * weight β x * U x * DU i x +
      (phi R x) ^ 2 * (-β * x i * weight β x) * U x * DU i x +
      (phi R x) ^ 2 * weight β x * (DU i x) ^ 2 +
      (phi R x) ^ 2 * weight β x * U x * D2U i x
  have hcont_dF : ∀ i, Continuous (dF i) := fun i => by
    dsimp [dF]
    have hphi := continuous_phi (m := m) R
    have hphi' := continuous_phiDeriv (m := m) R i
    have hw := continuous_weight (m := m) β
    have hU := hcont_U
    have hDU := hcont_DU i
    have hD2U := hcont_D2U i
    fun_prop
  have hint_dF_zero : ∀ i : Fin (m + 1), ∫ x in box m (2 * R), dF i x = 0 := by
    intro i
    let F : (Fin (m + 1) → ℝ) → ℝ := fun x => (phi R x) ^ 2 * weight β x * U x * DU i x
    apply setIntegral_box_eq_zero_of_hasDerivAt h2R i (hcont_dF i) (F := F)
    · intro y t
      have hphi := hasDerivAt_phi_insertNth R i y t
      have hphi2 : HasDerivAt (fun s => (phi R (i.insertNth s y)) ^ 2)
          (2 * phi R (i.insertNth t y) * phiDeriv R i (i.insertNth t y)) t := by
        have hsq : (fun s => (phi R (i.insertNth s y)) ^ 2) =
            fun s => phi R (i.insertNth s y) * phi R (i.insertNth s y) := by
          funext s; exact sq _
        rw [hsq]
        exact (hphi.mul hphi).congr_deriv (by ring)
      have hw := hasDerivAt_weight_insertNth β i y t
      have hU := hasDerivAt_u_insertNth hu i y t
      have hDU := hasDerivAt_du_insertNth hu i y t
      exact (((hphi2.mul hw).mul hU).mul hDU).congr_deriv (by
        simp only [dF, U, DU, D2U, Pi.mul_apply, Fin.insertNth_apply_same]
        ring)
    · intro y
      dsimp [F]
      rw [phi_insertNth_eq_zero hR i (2 * R) y (by rw [abs_of_pos h2R])]
      ring
    · intro y
      dsimp [F]
      rw [phi_insertNth_eq_zero hR i (-(2 * R)) y (by rw [abs_neg, abs_of_pos h2R])]
      ring
  have hsum_zero : ∫ x in box m (2 * R), ∑ i : Fin (m + 1), dF i x = 0 := by
    rw [integral_finsetSum]
    · simp [hint_dF_zero]
    · intro i _
      exact (hcont_dF i).continuousOn.integrableOn_compact isCompact_Icc
  have hpointwise : ∀ x : Fin (m + 1) → ℝ,
      α * (phi R x) ^ 2 * weight β x * (U x) ^ 2 -
        (∑ i : Fin (m + 1), (phiDeriv R i x) ^ 2) * weight β x * (U x) ^ 2 ≤
      ∑ i : Fin (m + 1), dF i x := by
    intro x
    have hpde_x : ∑ i : Fin (m + 1), (D2U i x - β * x i * DU i x) = α * U x := by
      have h0 := hpde (WithLp.toLp 2 x)
      rw [laplacian_eq_sum, fderiv_apply_self_eq_sum] at h0
      rw [Finset.sum_sub_distrib]
      have hβsum : ∑ i : Fin (m + 1), β * x i * DU i x =
          β * ∑ i : Fin (m + 1), x i * DU i x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hβsum]
      dsimp [U, DU, D2U] at *
      linarith
    have hident : ∑ i : Fin (m + 1), dF i x =
        (phi R x) ^ 2 * weight β x * U x * (∑ i : Fin (m + 1), (D2U i x - β * x i * DU i x)) +
        ∑ i : Fin (m + 1), weight β x *
          ((phi R x * DU i x + phiDeriv R i x * U x) ^ 2 - (phiDeriv R i x) ^ 2 * (U x) ^ 2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [dF]
      ring
    rw [hident, hpde_x]
    have hsq : ∑ i : Fin (m + 1), (-(phiDeriv R i x) ^ 2 * (U x) ^ 2 * weight β x) ≤
        ∑ i : Fin (m + 1), weight β x *
          ((phi R x * DU i x + phiDeriv R i x * U x) ^ 2 - (phiDeriv R i x) ^ 2 * (U x) ^ 2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hw : 0 < weight β x := weight_pos β x
      nlinarith [sq_nonneg (phi R x * DU i x + phiDeriv R i x * U x)]
    have hsum_neg : ∑ i : Fin (m + 1), (-(phiDeriv R i x) ^ 2 * (U x) ^ 2 * weight β x) =
        -((∑ i : Fin (m + 1), (phiDeriv R i x) ^ 2) * weight β x * (U x) ^ 2) := by
      simp only [Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    linarith
  let lhsFn : (Fin (m + 1) → ℝ) → ℝ := fun x => (phi R x) ^ 2 * weight β x * (U x) ^ 2
  let rhsFn : (Fin (m + 1) → ℝ) → ℝ :=
    fun x => (∑ i : Fin (m + 1), (phiDeriv R i x) ^ 2) * weight β x * (U x) ^ 2
  have hcont_lhs : Continuous lhsFn := by
    dsimp [lhsFn]
    have hphi := continuous_phi (m := m) R
    have hw := continuous_weight (m := m) β
    fun_prop
  have hcont_rhs : Continuous rhsFn := by
    dsimp [rhsFn]
    have hw := continuous_weight (m := m) β
    have hsum : Continuous (fun x => ∑ i : Fin (m + 1), (phiDeriv (m := m) R i x) ^ 2) :=
      continuous_finsetSum _ fun i _ => (continuous_phiDeriv (m := m) R i).pow 2
    fun_prop
  have hint_lhs : IntegrableOn lhsFn (box m (2 * R)) volume :=
    hcont_lhs.continuousOn.integrableOn_compact isCompact_Icc
  have hint_rhs : IntegrableOn rhsFn (box m (2 * R)) volume :=
    hcont_rhs.continuousOn.integrableOn_compact isCompact_Icc
  have hint_sum_dF : IntegrableOn (fun x => ∑ i : Fin (m + 1), dF i x) (box m (2 * R)) volume :=
    (continuous_finsetSum _ fun i _ => hcont_dF i).continuousOn.integrableOn_compact isCompact_Icc
  have hstep1 : α * ∫ x in box m (2 * R), lhsFn x ≤ ∫ x in box m (2 * R), rhsFn x := by
    have hle : ∫ x in box m (2 * R), (α * lhsFn x - rhsFn x) ≤
        ∫ x in box m (2 * R), ∑ i : Fin (m + 1), dF i x := by
      refine setIntegral_mono_on ((hint_lhs.const_mul α).sub hint_rhs) hint_sum_dF
        measurableSet_Icc fun x _ => ?_
      simpa [lhsFn, rhsFn, mul_assoc] using hpointwise x
    rw [hsum_zero, integral_sub (hint_lhs.const_mul α) hint_rhs, integral_const_mul] at hle
    linarith
  have hstep2 : ∫ x in box m (2 * R), rhsFn x ≤
      (4 * ((m + 1 : ℕ) : ℝ) / R ^ 2) * ∫ x in box m (2 * R), (U x) ^ 2 := by
    have hint_Usq : IntegrableOn (fun x => (U x) ^ 2) (box m (2 * R)) volume :=
      (hcont_U.pow 2).continuousOn.integrableOn_compact isCompact_Icc
    rw [← integral_const_mul]
    refine setIntegral_mono_on hint_rhs (hint_Usq.const_mul _) measurableSet_Icc fun x _ => ?_
    dsimp [rhsFn]
    have hsum_le : ∑ i : Fin (m + 1), (phiDeriv R i x) ^ 2 ≤ 4 * ((m + 1 : ℕ) : ℝ) / R ^ 2 := by
      calc ∑ i : Fin (m + 1), (phiDeriv R i x) ^ 2
          ≤ ∑ _i : Fin (m + 1), (4 / R ^ 2) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h1 := abs_phiDeriv_le hR i x
            have h2 : (phiDeriv R i x) ^ 2 = |phiDeriv R i x| ^ 2 := (sq_abs _).symm
            rw [h2]
            calc |phiDeriv R i x| ^ 2 ≤ (2 / R) ^ 2 := by
                  nlinarith [abs_nonneg (phiDeriv R i x)]
              _ = 4 / R ^ 2 := by ring
        _ = ((m + 1 : ℕ) : ℝ) * (4 / R ^ 2) := by simp
        _ = 4 * ((m + 1 : ℕ) : ℝ) / R ^ 2 := by ring
    have hw_pos : 0 < weight β x := weight_pos β x
    have hw_le : weight β x ≤ 1 := weight_le_one hβ x
    have hU2 : 0 ≤ (U x) ^ 2 := sq_nonneg _
    have hsum_nonneg : 0 ≤ ∑ i : Fin (m + 1), (phiDeriv R i x) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc (∑ i : Fin (m + 1), (phiDeriv R i x) ^ 2) * weight β x * (U x) ^ 2
        ≤ (∑ i : Fin (m + 1), (phiDeriv R i x) ^ 2) * 1 * (U x) ^ 2 := by
          gcongr
      _ = (∑ i : Fin (m + 1), (phiDeriv R i x) ^ 2) * (U x) ^ 2 := by rw [mul_one]
      _ ≤ (4 * ((m + 1 : ℕ) : ℝ) / R ^ 2) * (U x) ^ 2 := by
          gcongr
  have hint_Usq_all : Integrable (fun x : Fin (m + 1) → ℝ => (U x) ^ 2) volume := by
    have hsqE : Integrable (fun z : E m => (u z) ^ 2) volume := hL2.integrable_sq
    exact (PiLp.volume_preserving_toLp (Fin (m + 1))).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin (m + 1) → ℝ)).measurableEmbedding |>.mpr hsqE
  have hstep3 : ∫ x in box m (2 * R), (U x) ^ 2 ≤ ∫ x : Fin (m + 1) → ℝ, (U x) ^ 2 :=
    setIntegral_le_integral hint_Usq_all (Filter.Eventually.of_forall fun _ => sq_nonneg _)
  have hsub : box m M ⊆ box m (2 * R) := by
    intro x hx
    exact ⟨fun j => by have := hx.1 j; linarith, fun j => by have := hx.2 j; linarith⟩
  have hstep0 : ∫ x in box m M, weight β x * (U x) ^ 2 ≤ ∫ x in box m (2 * R), lhsFn x := by
    have heq : ∫ x in box m M, weight β x * (U x) ^ 2 = ∫ x in box m M, lhsFn x := by
      refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
      have hphi1 : phi R x = 1 := phi_eq_one_of_forall_abs_le hR fun j => by
        rw [abs_le]
        exact ⟨by have := hx.1 j; linarith, by have := hx.2 j; linarith⟩
      simp [lhsFn, hphi1]
    rw [heq]
    exact setIntegral_mono_set hint_lhs
      (Filter.Eventually.of_forall fun x => by
        dsimp [lhsFn]
        have := weight_pos β x
        positivity)
      hsub.eventuallyLE
  have hC_nonneg : 0 ≤ 4 * ((m + 1 : ℕ) : ℝ) / R ^ 2 := by positivity
  calc α * ∫ x in box m M, weight β x * (U x) ^ 2
      ≤ α * ∫ x in box m (2 * R), lhsFn x := mul_le_mul_of_nonneg_left hstep0 hα.le
    _ ≤ ∫ x in box m (2 * R), rhsFn x := hstep1
    _ ≤ (4 * ((m + 1 : ℕ) : ℝ) / R ^ 2) * ∫ x in box m (2 * R), (U x) ^ 2 := hstep2
    _ ≤ (4 * ((m + 1 : ℕ) : ℝ) / R ^ 2) * ∫ x : Fin (m + 1) → ℝ, (U x) ^ 2 :=
        mul_le_mul_of_nonneg_left hstep3 hC_nonneg

private lemma main_succ {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {u : E m → ℝ} (hu : ContDiff ℝ 2 u) (hL2 : MemLp u 2)
    (hpde : ∀ x, -(Laplacian.laplacian u x) + α * u x + β * fderiv ℝ u x x = 0) :
    u = 0 := by
  have hbox_le_zero : ∀ M : ℝ, 1 ≤ M →
      ∫ x in box m M, weight β x * (u (WithLp.toLp 2 x)) ^ 2 ≤ 0 := by
    intro M hM
    by_contra hpos
    push Not at hpos
    set I : ℝ := ∫ x in box m M, weight β x * (u (WithLp.toLp 2 x)) ^ 2
    set J : ℝ := ∫ x : Fin (m + 1) → ℝ, (u (WithLp.toLp 2 x)) ^ 2
    have hJ : 0 ≤ J := integral_nonneg fun _ => sq_nonneg _
    set C : ℝ := 4 * ((m + 1 : ℕ) : ℝ) * J
    have hαI : 0 < α * I := mul_pos hα hpos
    set R : ℝ := max M (C / (α * I) + 1)
    have hMR : M ≤ R := le_max_left _ _
    have hR1 : 1 ≤ R := le_trans hM hMR
    have hRgt : C / (α * I) < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hbound := energy_bound hα hβ hu hL2 hpde hM hMR
    have hbound' : α * I ≤ C / R ^ 2 := by
      simpa [I, J, C, mul_div_right_comm] using hbound
    have hR2_pos : 0 < R ^ 2 := by positivity
    have hmul : α * I * R ^ 2 ≤ C := (le_div_iff₀ hR2_pos).mp hbound'
    have hC_lt : C < α * I * R := by
      have := (div_lt_iff₀ hαI).mp hRgt
      linarith
    have hR_le_R2 : R ≤ R ^ 2 := by nlinarith
    nlinarith
  ext z
  change u z = 0
  set x₀ : Fin (m + 1) → ℝ := WithLp.ofLp z
  have hz : WithLp.toLp 2 x₀ = z := rfl
  rw [← hz]
  by_contra hne
  let g : (Fin (m + 1) → ℝ) → ℝ := fun x => weight β x * (u (WithLp.toLp 2 x)) ^ 2
  have hcont_g : Continuous g := by
    dsimp [g]
    have hw := continuous_weight (m := m) β
    have hU : Continuous (fun x : Fin (m + 1) → ℝ => u (WithLp.toLp 2 x)) :=
      hu.continuous.comp (PiLp.continuous_toLp 2 (fun _ : Fin (m + 1) => ℝ))
    fun_prop
  have hg_nonneg : ∀ x, 0 ≤ g x := fun x => by
    dsimp [g]
    have := weight_pos β x
    positivity
  have hg_pos : 0 < g x₀ := mul_pos (weight_pos β x₀) (sq_pos_of_ne_zero hne)
  set M : ℝ := ‖x₀‖ + 1
  have hM : 1 ≤ M := by linarith [norm_nonneg x₀]
  have hle0 : ∫ x in box m M, g x ≤ 0 := hbox_le_zero M hM
  have hint_g : IntegrableOn g (box m M) volume :=
    hcont_g.continuousOn.integrableOn_compact isCompact_Icc
  have hopen : IsOpen (Function.support g ∩ Set.pi Set.univ (fun _ : Fin (m + 1) => Set.Ioo (-M) M)) := by
    refine IsOpen.inter ?_ (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo)
    exact isOpen_ne_fun hcont_g continuous_const
  have hx0_mem : x₀ ∈ Function.support g ∩ Set.pi Set.univ (fun _ : Fin (m + 1) => Set.Ioo (-M) M) := by
    refine ⟨ne_of_gt hg_pos, fun j _ => ?_⟩
    have hj : |x₀ j| ≤ ‖x₀‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm x₀ j
    rw [abs_le] at hj
    exact ⟨by linarith, by linarith⟩
  have hsub : Function.support g ∩ Set.pi Set.univ (fun _ : Fin (m + 1) => Set.Ioo (-M) M) ⊆
      Function.support g ∩ box m M := by
    rintro x ⟨h1, h2⟩
    refine ⟨h1, ⟨fun j => (h2 j (Set.mem_univ j)).1.le, fun j => (h2 j (Set.mem_univ j)).2.le⟩⟩
  have hmeas_pos : 0 < volume (Function.support g ∩ box m M) :=
    lt_of_lt_of_le (hopen.measure_pos volume ⟨x₀, hx0_mem⟩) (measure_mono hsub)
  have hint_pos : 0 < ∫ x in box m M, g x := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae (Filter.Eventually.of_forall hg_nonneg) hint_g]
    exact hmeas_pos
  linarith

end DimSucc

end OMA_mo_504412

theorem OMA.solution : type_of% @OMA.S_mo_504412.main := by
  intro n α β hα hβ u hu hL2 hpde
  cases n with
  | zero =>
    ext x
    change u x = 0
    have hx0 : x = 0 := by
      ext i
      exact Fin.elim0 i
    have hlap : Laplacian.laplacian u x = 0 := by
      have h := InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
        (EuclideanSpace.basisFun (Fin 0) ℝ)
      simpa using congrFun h x
    have hp := hpde x
    rw [hlap, hx0, map_zero] at hp
    have hu0 : α * u 0 = 0 := by linarith
    have : u 0 = 0 := (mul_eq_zero.mp hu0).resolve_left (ne_of_gt hα)
    simpa [hx0] using this
  | succ m =>
    exact OMA_mo_504412.main_succ hα hβ hu hL2 hpde
