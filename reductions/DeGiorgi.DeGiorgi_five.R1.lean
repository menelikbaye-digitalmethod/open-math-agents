import FormalConjectures.Paper.DeGiorgi
import Mathlib.Analysis.Calculus.DerivativeTest

-- Reduction DeGiorgi.DeGiorgi_five.R1 of De Giorgi's conjecture — DeGiorgi five
-- Credit: @mucoucah
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Helper lemmas adapted from proofs/DeGiorgi.DeGiorgi_five.lean (see credits there).

namespace OMA.R_DeGiorgi_DeGiorgi_five_R1

open ContDiff EuclideanGeometry InnerProductSpace MeasureTheory Metric Filter Set Finset
open scoped Gradient Laplacian Topology

/- ### Section 1: Monotonicity and limits along (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)) -/

theorem strictMono_line {u : (ℝ^5) → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u) (x : (ℝ^5)) :
    StrictMono (fun t : ℝ => u (x + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)))) := by
  apply strictMono_of_deriv_pos
  intro t
  have hderiv : HasDerivAt (fun s : ℝ => u (x + s • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))))
      (fderiv ℝ u (x + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) t :=
    (hu.regular.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t
      (by simpa using (((hasDerivAt_id t).smul_const (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))).const_add x))
  rw [hderiv.deriv, ← (hu.regular.differentiable (by norm_num) _).lineDeriv_eq_fderiv]
  exact hpos (x + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)))

theorem bddAbove_line {u : (ℝ^5) → ℝ} (hu : DeGiorgi.IsBoundedSolution u) (x : (ℝ^5)) :
    BddAbove (Set.range (fun t : ℝ => u (x + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))))) := by
  obtain ⟨C, hC⟩ := hu.bounded
  refine ⟨C, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact (abs_le.mp (hC (x + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))))).2

theorem bddBelow_line {u : (ℝ^5) → ℝ} (hu : DeGiorgi.IsBoundedSolution u) (x : (ℝ^5)) :
    BddBelow (Set.range (fun t : ℝ => u (x + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))))) := by
  obtain ⟨C, hC⟩ := hu.bounded
  refine ⟨-C, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact (abs_le.mp (hC (x + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))))).1

theorem tendsto_line_atTop {u : (ℝ^5) → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u) (x : (ℝ^5)) :
    Tendsto (fun t : ℝ => u (x + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)))) atTop (𝓝 (⨆ t : ℝ, u (x + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))))) :=
  tendsto_atTop_ciSup (strictMono_line hu hpos x).monotone (bddAbove_line hu x)

theorem tendsto_line_atBot {u : (ℝ^5) → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u) (x : (ℝ^5)) :
    Tendsto (fun t : ℝ => u (x + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)))) atBot (𝓝 (⨅ t : ℝ, u (x + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))))) :=
  tendsto_atBot_ciInf (strictMono_line hu hpos x).monotone (bddBelow_line hu x)

theorem iSup_line_shift (u : (ℝ^5) → ℝ) (x : (ℝ^5)) (s : ℝ) :
    (⨆ t : ℝ, u ((x + s • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)))) = ⨆ t : ℝ, u (x + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) := by
  have h : (fun t : ℝ => u ((x + s • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)))) =
      (fun r : ℝ => u (x + r • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)))) ∘ (fun t : ℝ => s + t) := by
    funext t
    simp [add_assoc, add_smul]
  rw [h]
  exact (add_left_surjective s).iSup_comp (fun r : ℝ => u (x + r • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))))

theorem iInf_line_shift (u : (ℝ^5) → ℝ) (x : (ℝ^5)) (s : ℝ) :
    (⨅ t : ℝ, u ((x + s • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)))) = ⨅ t : ℝ, u (x + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) := by
  have h : (fun t : ℝ => u ((x + s • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)))) =
      (fun r : ℝ => u (x + r • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)))) ∘ (fun t : ℝ => s + t) := by
    funext t
    simp [add_assoc, add_smul]
  rw [h]
  exact (add_left_surjective s).iInf_comp (fun r : ℝ => u (x + r • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))))

/- ### Section 2: Trace formula, reflection symmetry, and weak maximum principle -/

theorem trace_lines {n : ℕ} {f : ℝ^n → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ^n) :
    (Δ f) x = ∑ i, deriv (deriv (fun t : ℝ => f (x + t • (EuclideanSpace.basisFun (Fin n) ℝ i)))) 0 := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis f (EuclideanSpace.basisFun (Fin n) ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  let d := EuclideanSpace.basisFun (Fin n) ℝ i
  have hl (t : ℝ) : HasDerivAt (fun s : ℝ => x + s • d) d t := by
    simpa using (((hasDerivAt_id t).smul_const d).const_add x)
  have h1 (t : ℝ) := (hf.differentiable (by norm_num) (x + t • d)).hasFDerivAt.comp_hasDerivAt t (hl t)
  have h2 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have h3 := ((h2.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt 0 (hl 0)).clm_apply
    (hasDerivAt_const (0 : ℝ) d)
  have he : deriv (fun t : ℝ => f (x + t • d)) = fun t => fderiv ℝ f (x + t • d) d :=
    funext fun t => (h1 t).deriv
  change iteratedFDeriv ℝ 2 f x ![d, d] = deriv (deriv (fun t : ℝ => f (x + t • d))) 0
  rw [he, iteratedFDeriv_two_apply]
  simpa using h3.deriv.symm

theorem negCLM_apply (x : (ℝ^5)) : (-ContinuousLinearMap.id ℝ (ℝ^5)) x = -x := rfl

theorem laplacian_comp_neg {u : (ℝ^5) → ℝ} (hu : ContDiff ℝ 2 u) (x : (ℝ^5)) :
    (Δ (u ∘ (-ContinuousLinearMap.id ℝ (ℝ^5))) x) = Δ u (-x) := by
  have hL1 := laplacian_eq_iteratedFDeriv_orthonormalBasis (u ∘ (-ContinuousLinearMap.id ℝ (ℝ^5)))
    (EuclideanSpace.basisFun (Fin 5) ℝ)
  have hL2 := laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (EuclideanSpace.basisFun (Fin 5) ℝ)
  rw [congrFun hL1 x, congrFun hL2 (-x)]
  have hcomp : ∀ w : Fin 2 → (ℝ^5),
      iteratedFDeriv ℝ 2 (u ∘ (-ContinuousLinearMap.id ℝ (ℝ^5))) x w =
        iteratedFDeriv ℝ 2 u (-x) ((-ContinuousLinearMap.id ℝ (ℝ^5)) ∘ w) := by
    intro w
    have h := (-ContinuousLinearMap.id ℝ (ℝ^5)).iteratedFDeriv_comp_right (i := 2) hu x (by norm_num)
    simpa [ContinuousMultilinearMap.compContinuousLinearMap_apply, Function.comp_def, negCLM_apply]
      using congrFun (congrArg DFunLike.coe h) w
  simp_rw [hcomp]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hvec : ((-ContinuousLinearMap.id ℝ (ℝ^5)) ∘ ![EuclideanSpace.basisFun (Fin 5) ℝ i,
      EuclideanSpace.basisFun (Fin 5) ℝ i]) =
      ![-(EuclideanSpace.basisFun (Fin 5) ℝ i), -(EuclideanSpace.basisFun (Fin 5) ℝ i)] := by
    ext k
    fin_cases k <;> simp [negCLM_apply]
  rw [hvec, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  simp

theorem laplacian_neg_fun {f : (ℝ^5) → ℝ} (hf : ContDiff ℝ 2 f) (x : (ℝ^5)) :
    (Δ (fun y => -f y)) x = -(Δ f) x := by
  rw [trace_lines hf.neg, trace_lines hf, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : deriv (fun t : ℝ => -f (x + t • EuclideanSpace.basisFun (Fin 5) ℝ i)) =
      fun t => -deriv (fun s : ℝ => f (x + s • EuclideanSpace.basisFun (Fin 5) ℝ i)) t := by
    funext t
    exact deriv.neg
  rw [h1]
  exact deriv.neg

theorem laplacian_const_sub {f : (ℝ^5) → ℝ} (hf : ContDiff ℝ 2 f) (c : ℝ) (x : (ℝ^5)) :
    (Δ (fun y => c - f y)) x = -(Δ f) x := by
  rw [trace_lines (contDiff_const.sub hf), trace_lines hf, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : deriv (fun t : ℝ => c - f (x + t • EuclideanSpace.basisFun (Fin 5) ℝ i)) =
      fun t => -deriv (fun s : ℝ => f (x + s • EuclideanSpace.basisFun (Fin 5) ℝ i)) t := by
    funext t
    exact deriv_const_sub c
  rw [h1]
  exact deriv.neg

theorem reflect_solution {u : (ℝ^5) → ℝ} (hu : DeGiorgi.IsBoundedSolution u) :
    DeGiorgi.IsBoundedSolution (fun x => -u (-x)) := by
  have hcomp : ContDiff ℝ 2 (u ∘ (-ContinuousLinearMap.id ℝ (ℝ^5))) := hu.regular.comp (-ContinuousLinearMap.id ℝ (ℝ^5)).contDiff
  refine ⟨hcomp.neg, ?_, ?_⟩
  · obtain ⟨C, hC⟩ := hu.bounded
    exact ⟨C, fun x => by simpa using hC (-x)⟩
  · intro x
    have hL : (Δ (fun y => -u (-y))) x = -(Δ u) (-x) := by
      change (Δ (fun y => -(u ∘ (-ContinuousLinearMap.id ℝ (ℝ^5))) y)) x = -(Δ u) (-x)
      rw [laplacian_neg_fun hcomp x, laplacian_comp_neg hu.regular x]
    rw [hL]
    have hsol := hu.solution (-x)
    linarith [show (-u (-x)) ^ 3 = -(u (-x)) ^ 3 by ring]

theorem reflect_pos {u : (ℝ^5) → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u) :
    DeGiorgi.HasPositiveDeriv (fun x => -u (-x)) := by
  intro x
  have hcomp : ContDiff ℝ 2 (u ∘ (-ContinuousLinearMap.id ℝ (ℝ^5))) := hu.regular.comp (-ContinuousLinearMap.id ℝ (ℝ^5)).contDiff
  have hvd : DifferentiableAt ℝ (fun y => -u (-y)) x :=
    (hcomp.neg.differentiable (by norm_num)) x
  rw [hvd.lineDeriv_eq_fderiv]
  have h1 : HasDerivAt (fun s : ℝ => x + s • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))).const_add x)
  have hlin : HasDerivAt (fun s : ℝ => -(x + s • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)))) (-(EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) 0 := h1.neg
  have hu_at : HasFDerivAt u (fderiv ℝ u (-x)) (-(x + (0 : ℝ) • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)))) := by
    simpa using (hu.regular.differentiable (by norm_num) (-x)).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ => -u (-(x + s • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))))) (fderiv ℝ u (-x) (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) 0 :=
    ((hu_at.comp_hasDerivAt (0 : ℝ) hlin).neg).congr_deriv (by simp)
  have hline2 : HasDerivAt (fun s : ℝ => -u (-(x + s • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)))))
      (fderiv ℝ (fun y => -u (-y)) x (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) 0 := by
    have hvd' : HasFDerivAt (fun y => -u (-y)) (fderiv ℝ (fun y => -u (-y)) x)
        (x + (0 : ℝ) • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) := by
      simpa using hvd.hasFDerivAt
    exact hvd'.comp_hasDerivAt (0 : ℝ) h1
  rw [hline2.unique hline, ← (hu.regular.differentiable (by norm_num) (-x)).lineDeriv_eq_fderiv]
  exact hpos (-x)

theorem laplacian_min {n : ℕ} {f : ℝ^n → ℝ} (hf : ContDiff ℝ 2 f) {x : ℝ^n}
    (hm : ∀ y, f x ≤ f y) : 0 ≤ (Δ f) x := by
  rw [trace_lines hf]
  refine Finset.sum_nonneg fun i _ => ?_
  let g (t : ℝ) := f (x + t • (EuclideanSpace.basisFun (Fin n) ℝ i))
  have hmin : IsLocalMin g 0 :=
    Filter.Eventually.of_forall fun t => by simpa [g] using hm (x + t • _)
  by_contra! h
  have hc : Continuous g := hf.continuous.comp (by fun_prop)
  have hmax := isLocalMax_of_deriv_deriv_neg h hmin.deriv_eq_zero hc.continuousAt
  have eq : g =ᶠ[𝓝 0] fun _ => g 0 :=
    (hmin.and hmax).mono fun t ht => le_antisymm ht.2 ht.1
  have hz : deriv (deriv g) 0 = 0 := by simpa using eq.deriv.deriv_eq
  exact (not_lt_of_ge hz.ge) h

theorem radial_laplacian {n : ℕ} {g d dd : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (h1 : ∀ z, HasDerivAt g (d z) z) (h2 : ∀ z, HasDerivAt d (dd z) z) (x : ℝ^n) :
    (Δ (fun y : ℝ^n => g (‖y‖ ^ 2))) x = 4 * ‖x‖ ^ 2 * dd (‖x‖ ^ 2) + 2 * n * d (‖x‖ ^ 2) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hf : ContDiff ℝ 2 (fun y : ℝ^n => g (‖y‖ ^ 2)) := hg.comp (contDiff_norm_sq ℝ)
  rw [trace_lines hf]
  have term (i : Fin n) : deriv (deriv (fun t : ℝ => g (‖x + t • b i‖ ^ 2))) 0 =
      4 * (inner ℝ x (b i)) ^ 2 * dd (‖x‖ ^ 2) + 2 * d (‖x‖ ^ 2) := by
    let q (t : ℝ) := ‖x‖ ^ 2 + 2 * inner ℝ x (b i) * t + t ^ 2
    have eq (t : ℝ) : ‖x + t • b i‖ ^ 2 = q t := by
      rw [norm_add_sq_real, norm_smul, b.orthonormal.norm_eq_one, mul_one, Real.norm_eq_abs,
        sq_abs, real_inner_smul_right]
      dsimp [q]; ring
    have dq (t : ℝ) : HasDerivAt q (2 * inner ℝ x (b i) + 2 * t) t := by
      apply ((((hasDerivAt_id t).const_mul (2 * inner ℝ x (b i))).const_add (‖x‖ ^ 2)).add
        (hasDerivAt_pow 2 t)).congr_deriv
      simp
    have hfirst : deriv (fun t => g (q t)) = fun t => d (q t) * (2 * inner ℝ x (b i) + 2 * t) :=
      funext fun t => ((h1 _).comp t (dq t)).deriv
    simp_rw [eq]; rw [hfirst]
    have h := ((h2 _).comp 0 (dq 0)).mul
      (((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add (2 * inner ℝ x (b i)))
    exact h.deriv.trans (by simp [q]; ring)
  change (∑ i, deriv (deriv (fun t : ℝ => g (‖x + t • b i‖ ^ 2))) 0) = _
  simp_rw [term]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, b.sum_sq_inner_left]
  simp; ring

theorem weak_maximum {n : ℕ} {v : ℝ^n → ℝ} (hv : ContDiff ℝ 2 v) {B c : ℝ}
    (hB : ∀ x, B ≤ v x) (hc : 0 < c) (hΔ : ∀ x, v x < 0 → (Δ v) x ≤ c * v x) :
    ∀ x, 0 ≤ v x := by
  intro x
  by_contra! hx
  let ε := -(c * v x) / (2 * n + c * ‖x‖ ^ 2 + 1)
  have hden : 0 < 2 * (n : ℝ) + c * ‖x‖ ^ 2 + 1 := by positivity
  have hε : 0 < ε := div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg hc hx)) hden
  have heq : ε * (2 * n + c * ‖x‖ ^ 2 + 1) = -(c * v x) := div_mul_cancel₀ _ hden.ne'
  let P (z : ℝ^n) := ε * ‖z‖ ^ 2
  have hP : ContDiff ℝ 2 P := contDiff_const.mul (contDiff_norm_sq ℝ)
  have hp : ∀ z, (Δ P) z = 2 * n * ε := by
    intro z
    have h := radial_laplacian (g := fun t => ε * t) (d := fun _ => ε) (dd := fun _ => 0)
      (contDiff_const.mul contDiff_id) (fun t => by simpa using (hasDerivAt_id t).const_mul ε)
      (fun t => hasDerivAt_const t ε) z
    simpa only [mul_zero, zero_add] using h
  obtain ⟨y, hm⟩ := (hv.add hP).continuous.exists_forall_le' x (by
    have hlim : Tendsto (fun z : ℝ^n => ε * ‖z‖ ^ 2) (cocompact _) atTop :=
      (tendsto_norm_cocompact_atTop.atTop_mul_atTop₀ tendsto_norm_cocompact_atTop |>.const_mul_atTop hε).congr
        (fun _ => by rw [pow_two])
    filter_upwards [hlim.eventually_ge_atTop (v x + P x - B)] with z hz
    change v x + P x ≤ v z + P z
    change _ ≤ P z at hz
    linarith [hB z])
  have hmin := laplacian_min (hv.add hP) hm
  change 0 ≤ (Δ (v + P)) y at hmin
  rw [hv.contDiffAt.laplacian_add hP.contDiffAt, hp] at hmin
  have hy : v y ≤ v x + ε * ‖x‖ ^ 2 := by
    have h := hm x
    change v y + ε * ‖y‖ ^ 2 ≤ v x + ε * ‖x‖ ^ 2 at h
    linarith [mul_nonneg hε.le (sq_nonneg ‖y‖)]
  have hs : c * (v x + ε * ‖x‖ ^ 2) + 2 * n * ε < 0 := by nlinarith only [heq, hε]
  have hneg : v y < 0 := by
    by_contra! h
    nlinarith only [mul_nonneg hc.le (h.trans hy), hs,
      mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hε.le]
  linarith [hΔ y hneg, mul_le_mul_of_nonneg_left hy hc.le]

/- ### Section 3: Sharp pointwise bounds |u(x)| <= 1 and |u(x)| < 1 -/

theorem le_one_of_isBoundedSolution {u : (ℝ^5) → ℝ} (hu : DeGiorgi.IsBoundedSolution u) :
    ∀ x, u x ≤ 1 := by
  obtain ⟨C, hC⟩ := hu.bounded
  let v : (ℝ^5) → ℝ := fun x => 1 - u x
  have hv : ContDiff ℝ 2 v := contDiff_const.sub hu.regular
  have hB : ∀ x, 1 - C ≤ v x := fun x => by
    dsimp [v]; linarith [(abs_le.mp (hC x)).2]
  have hΔ : ∀ x, v x < 0 → (Δ v) x ≤ 2 * v x := by
    intro x hneg
    have hux : 1 < u x := by dsimp [v] at hneg; linarith
    have hL : (Δ v) x = -(Δ u) x := laplacian_const_sub hu.regular 1 x
    have hsol := hu.solution x
    dsimp [v]
    nlinarith [sq_nonneg (u x - 1)]
  intro x
  have h0 := weak_maximum hv hB (by norm_num : (0 : ℝ) < 2) hΔ x
  dsimp [v] at h0
  linarith

theorem abs_le_one_of_isBoundedSolution {u : (ℝ^5) → ℝ} (hu : DeGiorgi.IsBoundedSolution u) :
    ∀ x, |u x| ≤ 1 := by
  intro x
  rw [abs_le]
  refine ⟨?_, le_one_of_isBoundedSolution hu x⟩
  have h := le_one_of_isBoundedSolution (reflect_solution hu) (-x)
  simp only [neg_neg] at h
  linarith

theorem abs_lt_one_of_posDeriv {u : (ℝ^5) → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u) : ∀ x, |u x| < 1 := by
  intro x
  rw [abs_lt]
  have hmono := strictMono_line hu hpos x
  have h1 : u (x + (0 : ℝ) • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) < u (x + (1 : ℝ) • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) := hmono (by norm_num)
  have h2 : u (x + (-1 : ℝ) • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) < u (x + (0 : ℝ) • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) := hmono (by norm_num)
  simp only [zero_smul, add_zero] at h1 h2
  have hb1 := (abs_le.mp (abs_le_one_of_isBoundedSolution hu (x + (1 : ℝ) • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))))).2
  have hb2 := (abs_le.mp (abs_le_one_of_isBoundedSolution hu (x + (-1 : ℝ) • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))))).1
  exact ⟨by linarith, by linarith⟩

theorem sup_bounds {u : (ℝ^5) → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u) (x : (ℝ^5)) :
    u x < (⨆ t : ℝ, u (x + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)))) ∧ (⨆ t : ℝ, u (x + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)))) ≤ 1 := by
  constructor
  · have h1 : u x < u (x + (1 : ℝ) • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) := by
      simpa using strictMono_line hu hpos x (by norm_num : (0 : ℝ) < 1)
    exact lt_of_lt_of_le h1 (le_ciSup (bddAbove_line hu x) (1 : ℝ))
  · exact ciSup_le fun t => (abs_le.mp (abs_le_one_of_isBoundedSolution hu (x + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))))).2

theorem inf_bounds {u : (ℝ^5) → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u) (x : (ℝ^5)) :
    -1 ≤ (⨅ t : ℝ, u (x + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)))) ∧ (⨅ t : ℝ, u (x + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)))) < u x := by
  constructor
  · exact le_ciInf fun t => (abs_le.mp (abs_le_one_of_isBoundedSolution hu (x + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))))).1
  · have h1 : u (x + (-1 : ℝ) • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) < u x := by
      simpa using strictMono_line hu hpos x (by norm_num : (-1 : ℝ) < 0)
    exact lt_of_le_of_lt (ciInf_le (bddBelow_line hu x) (-1 : ℝ)) h1

/- ### Section 4: Universal global gradient bound ||fderiv R u x|| <= 12 on R^5 -/

private theorem line_deriv {u : (ℝ^5) → ℝ} (hu : ContDiff ℝ 2 u) (x d : (ℝ^5)) (t : ℝ) :
    HasDerivAt (fun s : ℝ => u (x + s • d)) (fderiv ℝ u (x + t • d) d) t :=
  (hu.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t
    (by simpa using (((hasDerivAt_id t).smul_const d).const_add x))

private theorem line_second {u : (ℝ^5) → ℝ} (hu : ContDiff ℝ 2 u) (x d : (ℝ^5)) :
    HasDerivAt (fun t : ℝ => fderiv ℝ u (x + t • d) d) (((fderiv ℝ (fderiv ℝ u) x d) d)) 0 := by
  have hF : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  have hl : HasDerivAt (fun t : ℝ => x + t • d) d 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x)
  have h := (hF.differentiable one_ne_zero (x + (0 : ℝ) • d)).hasFDerivAt.comp_hasDerivAt 0 hl
  have he := h.clm_apply (hasDerivAt_const (0 : ℝ) d)
  simpa using he

private theorem second_neg_dir (u : (ℝ^5) → ℝ) (x d : (ℝ^5)) :
    ((fderiv ℝ (fderiv ℝ u) x (-d)) (-d)) = ((fderiv ℝ (fderiv ℝ u) x d) d) := by simp

private theorem sum_second {u : (ℝ^5) → ℝ} (b : OrthonormalBasis (Fin 5) ℝ (ℝ^5)) (x : (ℝ^5)) :
    (Δ u) x = ∑ i : Fin 5, ((fderiv ℝ (fderiv ℝ u) x (b i)) (b i)) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis u b]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply]
  rfl

private theorem quadratic_deriv (a b c t : ℝ) :
    HasDerivAt (fun s : ℝ => a + b * s + c * s ^ 2) (b + 2 * c * t) t := by
  have h := (((hasDerivAt_id t).const_mul b).const_add a).add
    ((hasDerivAt_pow 2 t).const_mul c)
  change HasDerivAt (fun s : ℝ => a + b * s + c * s ^ 2) _ t at h
  simpa [mul_comm c, mul_assoc, mul_left_comm] using h

private theorem affine_deriv (a b t : ℝ) :
    HasDerivAt (fun s : ℝ => a + b * s) b t := by
  simpa using (((hasDerivAt_id t).const_mul b).const_add a)

private theorem local_max_second_nonpos {f g : ℝ → ℝ} {s : ℝ}
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : HasDerivAt g s 0)
    (hm : IsLocalMax f 0) : s ≤ 0 := by
  by_contra! hs
  let p (t : ℝ) := f t - (0 + 0 * t + (s / 4) * t ^ 2)
  let d (t : ℝ) := g t - (0 + 2 * (s / 4) * t)
  have hp (t : ℝ) : HasDerivAt p (d t) t := (hf t).sub (quadratic_deriv 0 0 (s / 4) t)
  have hd : HasDerivAt d (s - 2 * (s / 4)) 0 :=
    hg.sub (affine_deriv 0 (2 * (s / 4)) 0)
  have hpd : deriv p = d := funext fun t => (hp t).deriv
  have hg0 : g 0 = 0 := (hf 0).deriv.symm.trans hm.deriv_eq_zero
  have hd0 : deriv p 0 = 0 := by simp [hpd, d, hg0]
  have hpmin : IsLocalMin p 0 := by
    apply isLocalMin_of_deriv_deriv_pos _ hd0 (hp 0).continuousAt
    rw [hpd, hd.deriv]
    linarith
  have hs' : ∀ᶠ t in 𝓝[≠] (0 : ℝ), p 0 ≤ p t ∧ f t ≤ f 0 ∧ t ≠ 0 :=
    (hpmin.filter_mono nhdsWithin_le_nhds).and
      ((hm.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)
  obtain ⟨t, ht₁, ht₂, ht₃⟩ := hs'.exists
  have hpos : 0 < (s / 4) * t ^ 2 := mul_pos (by positivity) (sq_pos_of_ne_zero ht₃)
  dsimp [p] at ht₁
  linarith

private theorem basis_with_first (d : (ℝ^5)) (hd : ‖d‖ = 1) :
    ∃ b : OrthonormalBasis (Fin 5) ℝ (ℝ^5), b 0 = d := by
  let v : Fin 5 → (ℝ^5) := fun _ => d
  let s : Set (Fin 5) := {0}
  have hs : Orthonormal ℝ (s.domRestrict v) := by
    let : Subsingleton s := ⟨fun i j => Subtype.ext
      (Set.subsingleton_singleton (a := (0 : Fin 5)) i.property j.property)⟩
    rw [orthonormal_subsingleton_iff]
    exact fun _ => hd
  obtain ⟨b, hb⟩ := hs.exists_orthonormalBasis_extension_of_card_eq
    (by simp)
  exact ⟨b, hb 0 (by simp [s])⟩

section GapSec

variable {gap : ((ℝ^5) → ℝ) → ℝ → ℝ → (ℝ^5) × (ℝ^5) → ℝ}
  (hgap : ∀ u L ε p, gap u L ε p = u p.2 - u p.1 - (L * (2 * (‖p.2 - p.1‖) - (‖p.2 - p.1‖) ^ 2)) - ε * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))
include hgap

private theorem gap_continuous {u : (ℝ^5) → ℝ} (hu : Continuous u) (L ε : ℝ) :
    Continuous (gap u L ε) := by
  have hfun : gap u L ε = fun p => u p.2 - u p.1 - (L * (2 * (‖p.2 - p.1‖) - (‖p.2 - p.1‖) ^ 2)) - ε * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := funext (hgap u L ε)
  rw [hfun]
  fun_prop

private theorem line_inequality {u : (ℝ^5) → ℝ} (hu : ContDiff ℝ 2 u)
    (L ε : ℝ) (x y d e : (ℝ^5)) (hd : ‖d‖ = 1) (he : ‖e‖ = 1)
    (k : ℝ)
    (hr : ∀ᶠ t : ℝ in 𝓝 0, ‖(y + t • e) - (x + t • d)‖ = ‖y - x‖ + k * t)
    (hm : IsLocalMax (fun t : ℝ => gap u L ε (x + t • d, y + t • e)) 0) :
    ((fderiv ℝ (fderiv ℝ u) y e) e) - ((fderiv ℝ (fderiv ℝ u) x d) d) ≤ 4 * ε - 2 * L * k ^ 2 := by
  let r := ‖y - x‖
  let a := (L * (2 * r - r ^ 2)) + ε * (‖x‖ ^ 2 + ‖y‖ ^ 2)
  let b := L * (2 * k - 2 * r * k) + ε * (2 * inner ℝ x d + 2 * inner ℝ y e)
  let c := 2 * ε - L * k ^ 2
  let F (t : ℝ) := u (y + t • e) - u (x + t • d) - (a + b * t + c * t ^ 2)
  let D (t : ℝ) := fderiv ℝ u (y + t • e) e - fderiv ℝ u (x + t • d) d - (b + 2 * c * t)
  have heq : (fun t : ℝ => gap u L ε (x + t • d, y + t • e)) =ᶠ[𝓝 0] F := by
    filter_upwards [hr] with t ht
    rw [hgap]
    change u (y + t • e) - u (x + t • d) - (L * (2 * (‖(y + t • e) - (x + t • d)‖) - (‖(y + t • e) - (x + t • d)‖) ^ 2)) -
      ε * (‖x + t • d‖ ^ 2 + ‖y + t • e‖ ^ 2) = F t
    rw [ht, norm_add_sq_real, norm_add_sq_real]
    simp only [norm_smul, hd, he, mul_one, Real.norm_eq_abs, sq_abs, real_inner_smul_right]
    simp only [F, a, b, c, r]
    ring
  have hmF : IsLocalMax F 0 := hm.congr heq
  have hF (t : ℝ) : HasDerivAt F (D t) t :=
    ((line_deriv hu y e t).sub (line_deriv hu x d t)).sub (quadratic_deriv a b c t)
  have hD : HasDerivAt D (((fderiv ℝ (fderiv ℝ u) y e) e) - ((fderiv ℝ (fderiv ℝ u) x d) d) - 2 * c) 0 :=
    ((line_second hu y e).sub (line_second hu x d)).sub
      (affine_deriv b (2 * c) 0)
  have hn := local_max_second_nonpos hF hD hmF
  dsimp [c] at hn
  linarith

private theorem gap_nonpos {u : (ℝ^5) → ℝ} (hu : ContDiff ℝ 2 u)
    {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hBound : ∀ x, |u x| ≤ C) (hLap : ∀ x, |(Δ u) x| ≤ M)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (p : (ℝ^5) × (ℝ^5)) (hp : ‖p.2 - p.1‖ ≤ 1) :
    gap u (2 * C + M + 3) ε p ≤ 0 := by
  let L := 2 * C + M + 3
  have hL : 0 < L := by dsimp [L]; linarith
  by_contra! hpos
  let S : Set ((ℝ^5) × (ℝ^5)) := {p | ‖p.2 - p.1‖ ≤ 1 ∧ 0 ≤ gap u L ε p}
  have hmem : p ∈ S := ⟨hp, hpos.le⟩
  have hdiff (x y : (ℝ^5)) : u y - u x ≤ 2 * C := by
    linarith [(abs_le.mp (hBound x)).1, (abs_le.mp (hBound y)).2]
  have hSclosed : IsClosed S :=
    (isClosed_le (continuous_snd.sub continuous_fst).norm continuous_const).inter
      (isClosed_le continuous_const (gap_continuous hgap hu.continuous L ε))
  let R := Real.sqrt (2 * C / ε)
  have hS : IsCompact S := by
    have hballs : IsCompact (closedBall (0 : (ℝ^5)) R ×ˢ closedBall (0 : (ℝ^5)) R) :=
      (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    apply hballs.of_isClosed_subset hSclosed
    intro q hq
    rcases hq with ⟨hqd, hqg⟩
    have hr : 0 ≤ ‖q.2 - q.1‖ := norm_nonneg _
    have hmod : 0 ≤ (L * (2 * (‖q.2 - q.1‖) - (‖q.2 - q.1‖) ^ 2)) :=
      mul_nonneg hL.le (by nlinarith)
    have hsum : ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 ≤ 2 * C / ε := by
      apply (le_div_iff₀ hε).2
      rw [hgap] at hqg
      linarith [hdiff q.1 q.2]
    change q.1 ∈ closedBall 0 R ∧ q.2 ∈ closedBall 0 R
    constructor <;> rw [mem_closedBall, dist_zero_right] <;>
      apply Real.le_sqrt_of_sq_le <;> linarith [sq_nonneg ‖q.1‖, sq_nonneg ‖q.2‖]
  obtain ⟨⟨x, y⟩, ⟨hxy, _⟩, hmax⟩ := hS.exists_isMaxOn ⟨p, hmem⟩
    (gap_continuous hgap hu.continuous L ε).continuousOn
  have hpmax : 0 < gap u L ε (x, y) := hpos.trans_le (isMaxOn_iff.mp hmax p hmem)
  let r := ‖y - x‖
  have hr0 : 0 < r := by
    by_contra! hn
    have heq : y = x := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hn (norm_nonneg _)))
    subst y
    have hpen : 0 ≤ ε * (‖x‖ ^ 2 + ‖x‖ ^ 2) := by positivity
    simp [hgap, not_lt_of_ge hpen] at hpmax
  have hr1 : r < 1 := by
    by_contra! hn
    have hr1 : r = 1 := le_antisymm hxy hn
    have hmod : (L * (2 * (‖y - x‖) - (‖y - x‖) ^ 2)) = L := by
      change (L * (2 * r - r ^ 2)) = L
      norm_num [hr1]
    have hp' : 0 < u y - u x - L - ε * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
      simpa only [hgap, hmod] using hpmax
    have hpen : 0 ≤ ε * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by positivity
    dsimp [L] at hp'
    linarith [hdiff x y]
  have hlocal (d e : (ℝ^5)) :
      IsLocalMax (fun t : ℝ => gap u L ε (x + t • d, y + t • e)) 0 := by
    have hc : ContinuousAt (fun t : ℝ => ‖(y + t • e) - (x + t • d)‖) 0 := by fun_prop
    have hzero : ‖(y + (0 : ℝ) • e) - (x + (0 : ℝ) • d)‖ < 1 := by simpa using hr1
    have hnear : ∀ᶠ t : ℝ in 𝓝 0, ‖(y + t • e) - (x + t • d)‖ < 1 :=
      hc (gt_mem_nhds hzero)
    change ∀ᶠ t : ℝ in 𝓝 0, gap u L ε (x + t • d, y + t • e) ≤
      gap u L ε (x + (0 : ℝ) • d, y + (0 : ℝ) • e)
    filter_upwards [hnear] with t ht
    simp only [zero_smul, add_zero]
    by_cases hg : 0 ≤ gap u L ε (x + t • d, y + t • e)
    · exact isMaxOn_iff.mp hmax _ ⟨ht.le, hg⟩
    · exact (lt_of_not_ge hg).le.trans hpmax.le
  let v : (ℝ^5) := r⁻¹ • (y - x)
  have hnv : ‖v‖ = 1 := by
    rw [show v = r⁻¹ • (y - x) by rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr0)]
    exact inv_mul_cancel₀ hr0.ne'
  have hvec : y - x = r • v := by
    simp [v, smul_smul, mul_inv_cancel₀ hr0.ne']
  obtain ⟨b, hb⟩ := basis_with_first v hnv
  have hrad : ∀ᶠ t : ℝ in 𝓝 0, ‖(y + t • v) - (x + t • (-v))‖ = r + 2 * t := by
    have hC' : ContinuousAt (fun t : ℝ => r + 2 * t) 0 := by fun_prop
    have hpos0 : 0 < r + 2 * (0 : ℝ) := by simpa using hr0
    filter_upwards [hC' (lt_mem_nhds hpos0)] with t ht
    have he : (y + t • v) - (x + t • (-v)) = (y - x) + (2 * t) • v := by module
    rw [he, hvec, ← add_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ht, hnv, mul_one]
  have hL0 := line_inequality hgap hu L ε x y (-v) v (by simpa using hnv) hnv
    2 hrad (hlocal (-v) v)
  rw [second_neg_dir, ← hb] at hL0
  have hLi (i : Fin 5) : ((fderiv ℝ (fderiv ℝ u) y (b i)) (b i)) - ((fderiv ℝ (fderiv ℝ u) x (b i)) (b i)) ≤ 4 * ε := by
    have hnormB : ‖b i‖ = 1 := b.orthonormal.norm_eq_one i
    have hparallel : ∀ᶠ t : ℝ in 𝓝 0, ‖(y + t • b i) - (x + t • b i)‖ = ‖y - x‖ + 0 * t :=
      Eventually.of_forall fun t => by simp [add_sub_add_right_eq_sub]
    have h := line_inequality hgap hu L ε x y (b i) (b i) hnormB hnormB 0 hparallel (hlocal (b i) (b i))
    linarith
  have hsum : (∑ i : Fin 5, (((fderiv ℝ (fderiv ℝ u) y (b i)) (b i)) - ((fderiv ℝ (fderiv ℝ u) x (b i)) (b i)))) ≤ 20 * ε - 8 * L := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 5))]
    have hrest : (∑ i ∈ Finset.univ.erase (0 : Fin 5), (((fderiv ℝ (fderiv ℝ u) y (b i)) (b i)) - ((fderiv ℝ (fderiv ℝ u) x (b i)) (b i)))) ≤
        ∑ _i ∈ Finset.univ.erase (0 : Fin 5), (4 * ε) :=
      Finset.sum_le_sum fun i _ => hLi i
    have hcard : (Finset.univ.erase (0 : Fin 5)).card = 4 := by decide
    rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_ofNat] at hrest
    norm_num at hL0
    linarith
  have htrace : (Δ u) y - (Δ u) x = ∑ i : Fin 5, (((fderiv ℝ (fderiv ℝ u) y (b i)) (b i)) - ((fderiv ℝ (fderiv ℝ u) x (b i)) (b i))) := by
    rw [sum_second b y, sum_second b x, Finset.sum_sub_distrib]
  have htraceLower : -2 * M ≤ (Δ u) y - (Δ u) x := by
    linarith [(abs_le.mp (hLap y)).1, (abs_le.mp (hLap x)).2]
  dsimp only [L] at hsum
  linarith

end GapSec

private theorem modulus_bound {u : (ℝ^5) → ℝ} (hu : ContDiff ℝ 2 u)
    {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hBound : ∀ x, |u x| ≤ C) (hLap : ∀ x, |(Δ u) x| ≤ M)
    (x y : (ℝ^5)) (hxy : ‖y - x‖ ≤ 1) :
    u y - u x ≤ (2 * (2 * C + M + 3)) * ‖y - x‖ := by
  let L := 2 * C + M + 3
  have hL : 0 ≤ L := by dsimp [L]; linarith
  suffices h : u y - u x ≤ (L * (2 * (‖y - x‖) - (‖y - x‖) ^ 2)) by
    have hs : 0 ≤ L * ‖y - x‖ ^ 2 := by positivity
    beta_reduce at h
    change u y - u x ≤ 2 * L * ‖y - x‖
    linarith
  by_contra! hh
  let δ := u y - u x - (L * (2 * (‖y - x‖) - (‖y - x‖) ^ 2))
  let E := ‖x‖ ^ 2 + ‖y‖ ^ 2
  have hδ : 0 < δ := sub_pos.mpr hh
  have hE : 0 ≤ E := by dsimp [E]; positivity
  let ε := min 1 (δ / (E + 1) / 2)
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hεE : ε * E ≤ δ / 2 := by
    calc
      _ ≤ ε * (E + 1) := mul_le_mul_of_nonneg_left (by linarith) hε.le
      _ ≤ (δ / (E + 1) / 2) * (E + 1) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = _ := by field_simp
  have h := gap_nonpos (gap := fun u L ε p => u p.2 - u p.1 - (L * (2 * (‖p.2 - p.1‖) - (‖p.2 - p.1‖) ^ 2)) - ε * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2)) (fun _ _ _ _ => rfl) hu hC hM hBound hLap hε (min_le_left _ _) (x, y) hxy
  change δ - ε * E ≤ 0 at h
  linarith

theorem global_fderiv_bound {u : (ℝ^5) → ℝ} (hu : DeGiorgi.IsBoundedSolution u) :
    ∀ x, ‖fderiv ℝ u x‖ ≤ 12 := by
  have hC : ∀ x, |u x| ≤ 1 := abs_le_one_of_isBoundedSolution hu
  have hΔ : ∀ x, |(Δ u) x| ≤ 1 := by
    intro x
    have hPDE : (Δ u) x = u x ^ 3 - u x := by linarith [hu.solution x]
    rw [hPDE]
    have hx := abs_le.mp (hC x)
    have hsq : 0 ≤ 1 - u x ^ 2 := by nlinarith [hx.1, hx.2]
    have hfac : u x ^ 3 - u x = -(u x * (1 - u x ^ 2)) := by ring
    rw [hfac, abs_neg, abs_mul, abs_of_nonneg hsq]
    nlinarith [hC x, abs_nonneg (u x), sq_nonneg (u x)]
  intro x
  have h12 : (0 : ℝ) ≤ 12 := by norm_num
  apply norm_fderiv_le_of_lip' ℝ h12
  filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1)] with y hy
  have hyx : ‖y - x‖ ≤ 1 := by
    rw [Metric.mem_ball, dist_eq_norm] at hy
    exact hy.le
  have hxy : ‖x - y‖ ≤ 1 := by rwa [norm_sub_rev]
  have hp := modulus_bound hu.regular (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1)
    hC hΔ x y hyx
  have hn := modulus_bound hu.regular (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1)
    hC hΔ y x hxy
  rw [norm_sub_rev x y] at hn
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith, by linarith⟩

theorem global_partial_bound {u : (ℝ^5) → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (i : Fin 5) (x : (ℝ^5)) :
    |fderiv ℝ u x (EuclideanSpace.single i 1)| ≤ 12 := by
  calc
    |fderiv ℝ u x (EuclideanSpace.single i 1)|
        = ‖fderiv ℝ u x (EuclideanSpace.single i 1)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖fderiv ℝ u x‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ := (fderiv ℝ u x).le_opNorm _
    _ ≤ 12 := by simpa using global_fderiv_bound hu x

/- ### Section 5: Weak linearized PDE, quotient equation, and stability inequality -/

private theorem partial_continuous {u : (ℝ^5) → ℝ} (h : ContDiff ℝ 1 u) (e : (ℝ^5)) :
    Continuous ((fun (x_ : (ℝ^5)) => (fderiv ℝ u x_ e))) :=
  (h.continuous_fderiv one_ne_zero).clm_apply continuous_const

private theorem partial_contDiff {u : (ℝ^5) → ℝ} (h : ContDiff ℝ 2 u) (e : (ℝ^5)) :
    ContDiff ℝ 1 ((fun (x_ : (ℝ^5)) => (fderiv ℝ u x_ e))) :=
  (h.fderiv_right (by norm_num)).clm_apply contDiff_const

private theorem partial_compact {u : (ℝ^5) → ℝ} (h : HasCompactSupport u) (e : (ℝ^5)) :
    HasCompactSupport ((fun (x_ : (ℝ^5)) => (fderiv ℝ u x_ e))) :=
  h.fderiv_apply ℝ e

private theorem integrate_compact_mul {a b : (ℝ^5) → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hs : HasCompactSupport a) :
    Integrable (fun x => a x * b x) :=
  (ha.mul hb).integrable_of_hasCompactSupport (hs.mul_right (f' := b))

private theorem translated_deriv {f : (ℝ^5) → ℝ} (hf : ContDiff ℝ 1 f)
    (x e : (ℝ^5)) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (x + s • e)) ((fderiv ℝ f (x + t • e) e)) t :=
  (hf.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t
    (by simpa using (((hasDerivAt_id t).smul_const e).const_add x))

private theorem shifted_integral_deriv {a f : (ℝ^5) → ℝ}
    (ha : Continuous a) (hc : HasCompactSupport a) (hf : ContDiff ℝ 1 f) (e : (ℝ^5)) :
    HasDerivAt (fun t : ℝ => ∫ x, a x * f (x + t • e))
      (∫ x, a x * (fderiv ℝ f x e)) 0 := by
  let F := fun (t : ℝ) (x : (ℝ^5)) => a x * f (x + t • e)
  let D := fun (t : ℝ) (x : (ℝ^5)) => a x * (fderiv ℝ f (x + t • e) e)
  let S := tsupport a
  let T : Set ℝ := Set.Icc (-1) 1
  have hT : T ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have hS : MeasurableSet S := (isClosed_tsupport a).measurableSet
  have hjoint : Continuous (fun p : ℝ × (ℝ^5) => D p.1 p.2) :=
    (ha.comp continuous_snd).mul
      ((partial_continuous hf e).comp (continuous_snd.add (continuous_fst.smul continuous_const)))
  have hTC : IsCompact T := isCompact_Icc
  obtain ⟨M, hM⟩ := (hTC.prod hc).exists_bound_of_continuousOn hjoint.continuousOn
  let bound := S.indicator fun _ => M
  have hBound : Integrable bound :=
    (integrableOn_const (μ := volume) (C := M)
      (hs := hc.measure_lt_top.ne)).integrable_indicator hS
  have hDom : ∀ᵐ x : (ℝ^5) ∂volume, ∀ t ∈ T, ‖D t x‖ ≤ bound x := by
    refine ae_of_all _ fun x t ht => ?_
    by_cases hx : x ∈ S
    · rw [show bound x = M from indicator_of_mem hx _]
      exact hM (t, x) ⟨ht, hx⟩
    · have he : a x = 0 := by
        by_contra h
        exact hx (subset_closure h)
      rw [show bound x = 0 from indicator_of_notMem hx _]
      simp [D, he]
  have hF (t : ℝ) : Continuous (F t) :=
    ha.mul (hf.continuous.comp (continuous_id.add continuous_const))
  have hD (t : ℝ) : Continuous (D t) :=
    ha.mul ((partial_continuous hf e).comp (continuous_id.add continuous_const))
  have hFint : Integrable (F 0) := integrate_compact_mul ha
    (hf.continuous.comp (continuous_id.add continuous_const)) hc
  have hd (x : (ℝ^5)) (t : ℝ) : HasDerivAt (F · x) (D t x) t :=
    (translated_deriv hf x e t).const_mul _
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hT
    (Eventually.of_forall fun t => (hF t).aestronglyMeasurable) hFint
    (hD 0).aestronglyMeasurable hDom hBound
    (ae_of_all _ fun x t _ => hd x t)).2
  simpa only [F, D, zero_smul, add_zero] using h

private theorem derivative_of_partial {u : (ℝ^5) → ℝ} (hu : ContDiff ℝ 2 u)
    (e d x : (ℝ^5)) :
    (fderiv ℝ ((fun (x_ : (ℝ^5)) => (fderiv ℝ u x_ e))) x d) =
      (fderiv ℝ (fderiv ℝ u) x d) e := by
  have hF : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by norm_num)
  beta_reduce
  rw [fderiv_clm_apply (hF.differentiable one_ne_zero x) (differentiableAt_const e)]
  simp

private theorem partial_comm {u : (ℝ^5) → ℝ} (hu : ContDiff ℝ 2 u)
    (x e d : (ℝ^5)) :
    (fderiv ℝ ((fun (x_ : (ℝ^5)) => (fderiv ℝ u x_ e))) x d) =
      (fderiv ℝ ((fun (x_ : (ℝ^5)) => (fderiv ℝ u x_ d))) x e) := by
  rw [derivative_of_partial hu, derivative_of_partial hu]
  exact (hu.contDiffAt.isSymmSndFDerivAt (by simp)) d e

private theorem laplacian_as_partials {u : (ℝ^5) → ℝ} (hu : ContDiff ℝ 2 u)
    (b : OrthonormalBasis (Fin 5) ℝ (ℝ^5)) (x : (ℝ^5)) :
    (Δ u) x = ∑ i, (fderiv ℝ ((fun (x_ : (ℝ^5)) => (fderiv ℝ u x_ (b i)))) x (b i)) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis u b]
  exact sum_congr rfl fun i _ => by
    rw [iteratedFDeriv_two_apply, derivative_of_partial hu]
    simp

private theorem inner_gradient_as_partials (u v : (ℝ^5) → ℝ)
    (b : OrthonormalBasis (Fin 5) ℝ (ℝ^5)) (x : (ℝ^5)) :
    inner ℝ (∇ u x) (∇ v x) =
      ∑ i, (fderiv ℝ u x (b i)) * (fderiv ℝ v x (b i)) := by
  rw [← b.sum_inner_mul_inner]
  apply sum_congr rfl
  intro i _
  have h (f : (ℝ^5) → ℝ) : inner ℝ (∇ f x) (b i) = (fderiv ℝ f x (b i)) := by
    rw [← toDual_apply_apply, toDual_gradient]
    try rfl
  rw [h u, real_inner_comm (∇ v x) (b i), h v]

private theorem shifted_partial {g : (ℝ^5) → ℝ} (hg : ContDiff ℝ 1 g)
    (s d x : (ℝ^5)) :
    (fderiv ℝ (fun y => g (y + s)) x d) = (fderiv ℝ g (x + s) d) := by
  have hh := ((hg.differentiable one_ne_zero (x + s)).hasFDerivAt.comp x
    ((hasFDerivAt_id x).add_const s)).fderiv
  change fderiv ℝ (fun y : (ℝ^5) => g (y + s)) x =
    (fderiv ℝ g (x + s)).comp (ContinuousLinearMap.id ℝ (ℝ^5)) at hh
  rw [ContinuousLinearMap.comp_id] at hh
  exact congrArg (fun L : (ℝ^5) →L[ℝ] ℝ => L d) hh

private theorem integrate_shifted_by_parts {g η : (ℝ^5) → ℝ} (hg : ContDiff ℝ 1 g)
    (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) (s e : (ℝ^5)) :
    (∫ x, (fderiv ℝ η x e) * g (x + s)) =
      -∫ x, η x * (fderiv ℝ g (x + s) e) := by
  let g' := fun x => g (x + s)
  have hg' : ContDiff ℝ 1 g' := hg.comp (contDiff_id.add contDiff_const)
  have h1 := integrate_compact_mul hη.continuous (partial_continuous hg' e) hηc
  have h2 := integrate_compact_mul (partial_continuous hη e) hg'.continuous (partial_compact hηc e)
  have h3 := integrate_compact_mul hη.continuous hg'.continuous hηc
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h2 h1 h3
    (fun x _ => hη.differentiable one_ne_zero x)
    (fun x _ => hg'.differentiable one_ne_zero x)
  change (∫ x, η x * (fderiv ℝ g' x e)) =
    -∫ x, (fderiv ℝ η x e) * g' x at h
  simp only [g', shifted_partial hg] at h ⊢
  linarith

private theorem reaction_derivative {u : (ℝ^5) → ℝ} (hu : ContDiff ℝ 2 u)
    (e x : (ℝ^5)) :
    (fderiv ℝ (fun y => u y ^ 3 - u y) x e) =
      (3 * (u x) ^ 2 - 1) * (fderiv ℝ u x e) := by
  have h := (hu.differentiable (by norm_num) x).hasFDerivAt
  have he := congrArg (fun L : (ℝ^5) →L[ℝ] ℝ => L e) ((h.pow 3).sub h).fderiv
  beta_reduce
  simp only [sub_apply, smul_apply, smul_eq_mul] at he
  change (fderiv ℝ (fun y => u y ^ 3 - u y) x) e =
    3 • u x ^ (3 - 1) * (fderiv ℝ u x) e - (fderiv ℝ u x) e at he
  rw [he]
  norm_num
  ring

theorem weak_partial {u : (ℝ^5) → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (e : (ℝ^5)) {η : (ℝ^5) → ℝ} (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) :
    (∫ x, inner ℝ (∇ ((fun (x_ : (ℝ^5)) => (fderiv ℝ u x_ e))) x) (∇ η x)) +
      (∫ x, η x * ((3 * (u x) ^ 2 - 1) * (fderiv ℝ u x e))) = 0 := by
  let b := EuclideanSpace.basisFun (Fin 5) ℝ
  let g (i : Fin 5) := (fun (x_ : (ℝ^5)) => (fderiv ℝ u x_ (b i)))
  let a (i : Fin 5) := (fun (x_ : (ℝ^5)) => (fderiv ℝ η x_ (b i)))
  let F (x : (ℝ^5)) := u x ^ 3 - u x
  let W (t : ℝ) := (∑ i, ∫ x, a i x * g i (x + t • e)) + ∫ x, η x * F (x + t • e)
  have hg (i : Fin 5) : ContDiff ℝ 1 (g i) := partial_contDiff hu.regular (b i)
  have ha (i : Fin 5) : Continuous (a i) := partial_continuous hη (b i)
  have hac (i : Fin 5) : HasCompactSupport (a i) := partial_compact hηc (b i)
  have hU : ContDiff ℝ 1 u := hu.regular.of_le (by norm_num)
  have hF : ContDiff ℝ 1 F := (hU.pow 3).sub hU
  have hW : W = fun _ => 0 := by
    funext t
    have hLi (i : Fin 5) : Integrable
        (fun x => η x * (fderiv ℝ (g i) (x + t • e) (b i))) :=
      integrate_compact_mul hη.continuous
        ((partial_continuous (hg i) (b i)).comp (continuous_id.add continuous_const)) hηc
    have hsum : (∑ i, ∫ x, a i x * g i (x + t • e)) = -(∫ x, η x * F (x + t • e)) := by
      calc
        _ = ∑ i, -(∫ x, η x * (fderiv ℝ (g i) (x + t • e) (b i))) :=
          sum_congr rfl fun i _ => integrate_shifted_by_parts (hg i) hη hηc _ _
        _ = -(∫ x, ∑ i, η x * (fderiv ℝ (g i) (x + t • e) (b i))) := by
          rw [sum_neg_distrib, integral_finsetSum _ (fun i _ => hLi i)]
        _ = _ := by
          congr 1
          apply integral_congr_ae
          filter_upwards [] with x
          rw [← mul_sum]
          change η x * (∑ i, (fun (x_ : (ℝ^5)) => (fderiv ℝ ((fun (x_ : (ℝ^5)) => (fderiv ℝ u x_ (b i)))) x_ (b i)))
            (x + t • e)) = η x * F (x + t • e)
          rw [← laplacian_as_partials hu.regular b]
          congr 1
          have hpde := hu.solution (x + t • e)
          dsimp [F]
          linarith
    change (∑ i, ∫ x, a i x * g i (x + t • e)) + (∫ x, η x * F (x + t • e)) = 0
    rw [hsum, neg_add_cancel]
  have hsumdiff := HasDerivAt.fun_sum (u := (univ : Finset (Fin 5)))
    (fun i _ => shifted_integral_deriv (ha i) (hac i) (hg i) e)
  have hD : HasDerivAt W ((∑ i, ∫ x, a i x * (fderiv ℝ (g i) x e)) +
      ∫ x, η x * (fderiv ℝ F x e)) 0 :=
    hsumdiff.add (shifted_integral_deriv hη.continuous hηc hF e)
  have hz := hD.deriv
  rw [hW, deriv_const] at hz
  calc
    _ = (∑ i, ∫ x, a i x * (fderiv ℝ (g i) x e)) +
        (∫ x, η x * (fderiv ℝ F x e)) := ?_
    _ = 0 := hz.symm
  congr 1
  · have hIi (i : Fin 5) : Integrable
        (fun x => a i x * (fderiv ℝ (g i) x e)) :=
      integrate_compact_mul (ha i) (partial_continuous (hg i) e) (hac i)
    rw [← integral_finsetSum _ (fun i _ => hIi i)]
    apply integral_congr_ae
    filter_upwards [] with x
    rw [inner_gradient_as_partials _ _ b]
    apply sum_congr rfl
    intro i _
    change (fderiv ℝ ((fun (x_ : (ℝ^5)) => (fderiv ℝ u x_ e))) x (b i)) * a i x =
      a i x * (fderiv ℝ ((fun (x_ : (ℝ^5)) => (fderiv ℝ u x_ (b i)))) x e)
    rw [partial_comm hu.regular, mul_comm]
  · apply integral_congr_ae
    filter_upwards [] with x
    change η x * ((3 * u x ^ 2 - 1) * (fderiv ℝ u x e)) =
      η x * (fderiv ℝ (fun y => u y ^ 3 - u y) x e)
    rw [reaction_derivative hu.regular]

private theorem gradient_product {f g : (ℝ^5) → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (x : (ℝ^5)) :
    ∇ (fun y => f y * g y) x = f x • ∇ g x + g x • ∇ f x := by
  unfold gradient
  rw [fderiv_fun_mul (hf.differentiable one_ne_zero x) (hg.differentiable one_ne_zero x)]
  simp only [map_add, map_smul]

private theorem gradient_continuous {h : (ℝ^5) → ℝ} (hh : ContDiff ℝ 1 h) :
    Continuous (∇ h) :=
  (InnerProductSpace.toDual ℝ (ℝ^5)).symm.continuous.comp (hh.continuous_fderiv one_ne_zero)

private theorem inner_gradient_integrable {f g : (ℝ^5) → ℝ} (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) :
    Integrable (fun x => inner ℝ (∇ f x) (∇ g x)) := by
  apply ((gradient_continuous hf).inner (gradient_continuous hg)).integrable_of_hasCompactSupport
  apply hgc.mono'
  intro x hx
  apply support_fderiv_subset ℝ
  change fderiv ℝ g x ≠ 0
  intro he
  exact hx (by simp [gradient, he])

private theorem quotient_flux {v w η : (ℝ^5) → ℝ} (hv : ContDiff ℝ 1 v)
    (hw : ContDiff ℝ 1 w) (hη : ContDiff ℝ 1 η) (hne : ∀ x, v x ≠ 0) (x : (ℝ^5)) :
    (v x) ^ 2 * inner ℝ (∇ (fun y => w y / v y) x) (∇ η x) =
      inner ℝ (∇ w x) (∇ (fun y => v y * η y) x) -
      inner ℝ (∇ v x) (∇ (fun y => w y * η y) x) := by
  let q := fun y => w y / v y
  have hq : ContDiff ℝ 1 q := hw.div hv hne
  have hqv (y : (ℝ^5)) : v y * q y = w y := by
    dsimp [q]
    field_simp [hne y]
  have hwq : (fun y => v y * q y) = w := funext hqv
  have hgw := gradient_product hv hq x
  rw [hwq] at hgw
  change (v x) ^ 2 * inner ℝ (∇ q x) (∇ η x) = _
  rw [gradient_product hv hη, gradient_product hw hη]
  simp only [inner_add_right, real_inner_smul_right]
  rw [real_inner_comm (∇ w x) (∇ v x)]
  rw [hgw]
  simp only [inner_add_left, real_inner_smul_left]
  rw [← hqv x]
  ring

set_option maxHeartbeats 600000 in
theorem quotient_weak_eq {u : (ℝ^5) → ℝ} (i : Fin 5) (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u) :
    let v := (fun (x_ : (ℝ^5)) => (fderiv ℝ u x_ (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))))
    let w := (fun (x_ : (ℝ^5)) => (fderiv ℝ u x_ (EuclideanSpace.single i 1)))
    ∀ η : (ℝ^5) → ℝ, ContDiff ℝ 1 η → HasCompactSupport η →
      (∫ x, (v x) ^ 2 * inner ℝ (∇ (fun y => w y / v y) x) (∇ η x)) = 0 := by
  intro v w η hη hηc
  have hv : ContDiff ℝ 1 v := partial_contDiff hu.regular _
  have hw : ContDiff ℝ 1 w := partial_contDiff hu.regular _
  have hv0 (x : (ℝ^5)) : v x ≠ 0 := by
    have h := hpos x
    rw [(hu.regular.differentiable (by norm_num) x).lineDeriv_eq_fderiv] at h
    exact h.ne'
  have hvη : ContDiff ℝ 1 (fun x => v x * η x) := hv.mul hη
  have hwη : ContDiff ℝ 1 (fun x => w x * η x) := hw.mul hη
  have hvηc : HasCompactSupport (fun x => v x * η x) := hηc.mul_left (f := v)
  have hwηc : HasCompactSupport (fun x => w x * η x) := hηc.mul_left (f := w)
  have hweakW := weak_partial hu (EuclideanSpace.single i 1) hvη hvηc
  have hweakV := weak_partial hu (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)) hwη hwηc
  let reaction := fun x => 3 * (u x) ^ 2 - 1
  have hcancel : (∫ x, (v x * η x) * (reaction x * w x)) =
      (∫ x, (w x * η x) * (reaction x * v x)) :=
    integral_congr_ae (ae_of_all _ fun x => by ring)
  change (∫ x, inner ℝ (∇ w x) (∇ (fun y => v y * η y) x)) +
    (∫ x, (v x * η x) * (reaction x * w x)) = 0 at hweakW
  change (∫ x, inner ℝ (∇ v x) (∇ (fun y => w y * η y) x)) +
    (∫ x, (w x * η x) * (reaction x * v x)) = 0 at hweakV
  have hdiff : (∫ x, inner ℝ (∇ w x) (∇ (fun y => v y * η y) x)) =
      (∫ x, inner ℝ (∇ v x) (∇ (fun y => w y * η y) x)) := by
    rw [hcancel] at hweakW
    linarith
  calc
    _ = ∫ x, (inner ℝ (∇ w x) (∇ (fun y => v y * η y) x) -
        inner ℝ (∇ v x) (∇ (fun y => w y * η y) x)) :=
      integral_congr_ae (ae_of_all _ (quotient_flux hv hw hη hv0))
    _ = 0 := by
      rw [integral_sub (inner_gradient_integrable hw hvη hvηc)
        (inner_gradient_integrable hv hwη hwηc), hdiff, sub_self]

theorem stability_ineq {u : (ℝ^5) → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u)
    {φ : (ℝ^5) → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    0 ≤ ∫ x, (‖∇ φ x‖ ^ 2 + (3 * (u x) ^ 2 - 1) * (φ x) ^ 2) := by
  let v := (fun (x_ : (ℝ^5)) => (fderiv ℝ u x_ (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))))
  have hv : ContDiff ℝ 1 v := partial_contDiff hu.regular (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))
  have hv_pos (x : (ℝ^5)) : 0 < v x := by
    have h := hpos x
    rw [(hu.regular.differentiable (by norm_num) x).lineDeriv_eq_fderiv] at h
    exact h
  let η : (ℝ^5) → ℝ := fun x => (φ x) ^ 2 / v x
  have hη : ContDiff ℝ 1 η := (hφ.pow 2).div hv (fun x => (hv_pos x).ne')
  have hηc : HasCompactSupport η := by
    have heq : η = fun x => φ x * (φ x / v x) := by
      funext x; dsimp [η]; ring
    rw [heq]
    exact hφc.mul_right (f' := fun x => φ x / v x)
  have hweak := weak_partial hu (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)) hη hηc
  change (∫ x, inner ℝ (∇ v x) (∇ η x)) +
    (∫ x, η x * ((3 * (u x) ^ 2 - 1) * v x)) = 0 at hweak
  have hpt_grad (x : (ℝ^5)) : inner ℝ (∇ v x) (∇ η x) ≤ ‖∇ φ x‖ ^ 2 := by
    have hmul : (fun y => v y * η y) = (fun y => φ y * φ y) := by
      funext y
      dsimp [η]
      field_simp [(hv_pos y).ne']
    have hg1 := gradient_product hv hη x
    have hg2 := gradient_product hφ hφ x
    rw [hmul] at hg1
    have hge : v x • ∇ η x + η x • ∇ v x = φ x • ∇ φ x + φ x • ∇ φ x := hg1.symm.trans hg2
    have hinner := congrArg (fun z => inner ℝ (∇ v x) z) hge
    simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq] at hinner
    have hsq : 0 ≤ ‖∇ φ x - (φ x / v x) • ∇ v x‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, real_inner_comm (∇ v x) (∇ φ x)] at hsq
    have hvx : 0 < v x := hv_pos x
    have hvn : v x ≠ 0 := hvx.ne'
    have hηeq : η x = (φ x) ^ 2 / v x := rfl
    have hmul_sq : 0 ≤ v x * (‖∇ φ x‖ ^ 2 - inner ℝ (∇ v x) (∇ η x)) := by
      have hid : v x * (‖∇ φ x‖ ^ 2 - inner ℝ (∇ v x) (∇ η x)) =
          v x * (‖∇ φ x‖ ^ 2 - 2 * (φ x / v x * inner ℝ (∇ v x) (∇ φ x)) +
            (φ x / v x) ^ 2 * ‖∇ v x‖ ^ 2) := by
        rw [hηeq] at hinner
        field_simp [hvn] at hinner ⊢
        linarith
      rw [hid]
      exact mul_nonneg hvx.le hsq
    have hsub : 0 ≤ ‖∇ φ x‖ ^ 2 - inner ℝ (∇ v x) (∇ η x) :=
      nonneg_of_mul_nonneg_right hmul_sq hvx
    linarith
  have hpt_react (x : (ℝ^5)) : η x * ((3 * (u x) ^ 2 - 1) * v x) =
      (3 * (u x) ^ 2 - 1) * (φ x) ^ 2 := by
    dsimp [η]
    field_simp [(hv_pos x).ne']
  have hint1 : Integrable (fun x => inner ℝ (∇ v x) (∇ η x)) :=
    inner_gradient_integrable hv hη hηc
  have hint2 : Integrable (fun x => η x * ((3 * (u x) ^ 2 - 1) * v x)) :=
    integrate_compact_mul hη.continuous
      (((continuous_const.mul (hu.regular.continuous.pow 2)).sub continuous_const).mul hv.continuous)
      hηc
  have hint3 : Integrable (fun x => ‖∇ φ x‖ ^ 2) := by
    have h := inner_gradient_integrable hφ hφ hφc
    exact h.congr (ae_of_all _ fun x => real_inner_self_eq_norm_sq _)
  have hint4 : Integrable (fun x => (3 * (u x) ^ 2 - 1) * (φ x) ^ 2) :=
    hint2.congr (ae_of_all _ hpt_react)
  have hle : (∫ x, (inner ℝ (∇ v x) (∇ η x) + η x * ((3 * (u x) ^ 2 - 1) * v x))) ≤
      ∫ x, (‖∇ φ x‖ ^ 2 + (3 * (u x) ^ 2 - 1) * (φ x) ^ 2) := by
    apply integral_mono (hint1.add hint2) (hint3.add hint4)
    intro x
    change inner ℝ (∇ v x) (∇ η x) + η x * ((3 * (u x) ^ 2 - 1) * v x) ≤
      ‖∇ φ x‖ ^ 2 + (3 * (u x) ^ 2 - 1) * (φ x) ^ 2
    rw [hpt_react x]
    linarith [hpt_grad x]
  rw [integral_add hint1 hint2, hweak] at hle
  exact hle

/- ### Section 6: Constant derivative quotients imply hyperplane level sets in R^5 -/

theorem hyperplanes_of_constant_quotient (u : (ℝ^5) → ℝ)
    (hu : Differentiable ℝ u)
    (hv : ∀ x, 0 < fderiv ℝ u x (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)))
    (c : Fin 5 → ℝ)
    (hw : ∀ i x, fderiv ℝ u x (EuclideanSpace.single i 1) = c i * fderiv ℝ u x (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) :
    DeGiorgi.HasHyperplaneLevelSets u := by
  have hc0 : c 0 = 1 := by
    have h := hw 0 0
    change fderiv ℝ u 0 (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)) = c 0 * fderiv ℝ u 0 (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)) at h
    nlinarith [hv 0]
  let b := (EuclideanSpace.basisFun (Fin 5) ℝ).toBasis
  let L : (ℝ^5) →ₗ[ℝ] ℝ := ∑ i : Fin 5, c i • b.coord i
  have hL (d : (ℝ^5)) : L d = ∑ i : Fin 5, c i * d i := by
    simp [L, b, LinearMap.sum_apply, Module.Basis.coord_apply, EuclideanSpace.basisFun_repr]
  have hL0 : L (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)) = 1 := by
    rw [hL, Finset.sum_eq_single (0 : Fin 5)]
    · simp [hc0]
    · intro i _ hi
      simp [hi]
    · intro h; exact absurd (Finset.mem_univ 0) h
  have hbasis (d : (ℝ^5)) : d = ∑ i : Fin 5, d i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hgradient (x d : (ℝ^5)) : fderiv ℝ u x d = fderiv ℝ u x (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)) * L d := by
    conv_lhs => rw [hbasis d]
    rw [map_sum, hL, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, hw i x]
    ring
  have hline (x d : (ℝ^5)) (t : ℝ) :
      HasDerivAt (fun s : ℝ => u (x + s • d)) (fderiv ℝ u (x + t • d) d) t :=
    (hu _).hasFDerivAt.comp_hasDerivAt t
      (by simpa using (((hasDerivAt_id t).smul_const d).const_add x))
  have hsame (x z : (ℝ^5)) (h : L x = L z) : u x = u z := by
    have hd : L (z - x) = 0 := by rw [map_sub, h, sub_self]
    have hconst (t : ℝ) : deriv (fun s : ℝ => u (x + s • (z - x))) t = 0 := by
      rw [(hline x (z - x) t).deriv, hgradient, hd, mul_zero]
    have h01 := is_const_of_deriv_eq_zero
      (fun t => (hline x (z - x) t).differentiableAt) hconst 0 1
    simpa [add_comm] using h01
  have hdifferent (x z : (ℝ^5)) (h : u x = u z) : L x = L z := by
    let t := L x - L z
    have hLz : L (z + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) = L x := by
      rw [map_add, map_smul, hL0]
      simp [t]
    have hu0 : u (z + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) = u z := (hsame _ _ hLz).trans h
    have hinj : Function.Injective (fun s : ℝ => u (z + s • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)))) := by
      apply StrictMono.injective
      apply strictMono_of_deriv_pos
      intro s
      rw [(hline z (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)) s).deriv]
      exact hv _
    have ht : t = 0 := hinj (by simpa using hu0)
    exact sub_eq_zero.mp ht
  intro y hy
  obtain ⟨x, rfl⟩ := hy
  refine ⟨AffineSubspace.mk' x L.ker, ?_, ?_⟩
  · ext z
    change u z = u x ↔ z ∈ AffineSubspace.mk' x L.ker
    rw [AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact ⟨hdifferent z x, hsame z x⟩
  · have hsurj : Function.Surjective L := fun r => ⟨r • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)), by simp [hL0]⟩
    have hdim := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hdim
    have hdim5 : Module.finrank ℝ (ℝ^5) = 5 := by
      simp
    rw [hdim5, Module.finrank_self, ← AffineSubspace.direction_mk' x L.ker] at hdim
    exact Nat.eq_sub_of_add_eq' hdim

/- ### Section 6b: Limit profile (fun (u_ : (ℝ^5) → ℝ) (x_ : (ℝ^5)) => (⨆ t_ : ℝ, u_ (x_ + t_ • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))))): Lipschitz regularity, weak PDE, stability, and constancy => 1 -/

theorem global_lipschitz {u : (ℝ^5) → ℝ} (hu : DeGiorgi.IsBoundedSolution u) (x y : (ℝ^5)) :
    |u x - u y| ≤ 12 * ‖x - y‖ := by
  have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hu.regular.differentiable (by norm_num) z)
    (fun z _ => global_fderiv_bound hu z)
    (Set.mem_univ y) (Set.mem_univ x)
  simpa [Real.norm_eq_abs] using h

theorem uPlus_lipschitz {u : (ℝ^5) → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u) (x y : (ℝ^5)) :
    |(⨆ t_ : ℝ, u (x + t_ • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)))) - (⨆ t_ : ℝ, u (y + t_ • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))))| ≤ 12 * ‖x - y‖ := by
  have ht : Tendsto (fun t : ℝ => |u (x + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) - u (y + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)))|) atTop
      (𝓝 |(⨆ t_ : ℝ, u (x + t_ • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)))) - (⨆ t_ : ℝ, u (y + t_ • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))))|) :=
    ((tendsto_line_atTop hu hpos x).sub (tendsto_line_atTop hu hpos y)).abs
  refine le_of_tendsto ht (Eventually.of_forall fun t => ?_)
  have h := global_lipschitz hu (x + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) (y + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)))
  simpa [add_sub_add_right_eq_sub] using h

theorem uPlus_continuous {u : (ℝ^5) → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u) : Continuous ((fun (x_ : (ℝ^5)) => (⨆ t_ : ℝ, u (x_ + t_ • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)))))) := by
  have hlip : LipschitzWith 12 ((fun (x_ : (ℝ^5)) => (⨆ t_ : ℝ, u (x_ + t_ • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)))))) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      simpa [Real.dist_eq, dist_eq_norm] using uPlus_lipschitz hu hpos x y
  exact hlip.continuous

theorem laplacian_comp_add {f : (ℝ^5) → ℝ} (hf : ContDiff ℝ 2 f) (s x : (ℝ^5)) :
    (Δ (fun y => f (y + s))) x = (Δ f) (x + s) := by
  have hfs : ContDiff ℝ 2 (fun y : (ℝ^5) => f (y + s)) :=
    hf.comp (contDiff_id.add contDiff_const)
  rw [trace_lines hfs, trace_lines hf]
  refine Finset.sum_congr rfl fun i _ => ?_
  have heq : (fun t : ℝ => f (x + t • EuclideanSpace.basisFun (Fin 5) ℝ i + s)) =
      (fun t : ℝ => f (x + s + t • EuclideanSpace.basisFun (Fin 5) ℝ i)) := by
    funext t
    rw [add_right_comm]
  rw [heq]

theorem shift_solution {u : (ℝ^5) → ℝ} (hu : DeGiorgi.IsBoundedSolution u) (s : (ℝ^5)) :
    DeGiorgi.IsBoundedSolution (fun x => u (x + s)) := by
  refine ⟨hu.regular.comp (contDiff_id.add contDiff_const), ?_, ?_⟩
  · obtain ⟨C, hC⟩ := hu.bounded
    exact ⟨C, fun x => hC (x + s)⟩
  · intro x
    rw [laplacian_comp_add hu.regular s x]
    exact hu.solution (x + s)

theorem shift_pos {u : (ℝ^5) → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u) (s : (ℝ^5)) :
    DeGiorgi.HasPositiveDeriv (fun x => u (x + s)) := by
  intro x
  have hU : ContDiff ℝ 1 u := hu.regular.of_le (by norm_num)
  have hUs : ContDiff ℝ 1 (fun y => u (y + s)) := hU.comp (contDiff_id.add contDiff_const)
  rw [(hUs.differentiable one_ne_zero x).lineDeriv_eq_fderiv]
  change 0 < (fderiv ℝ (fun y => u (y + s)) x (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)))
  rw [shifted_partial hU s (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)) x]
  change 0 < fderiv ℝ u (x + s) (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))
  rw [← (hu.regular.differentiable (by norm_num) (x + s)).lineDeriv_eq_fderiv]
  exact hpos (x + s)

private theorem laplacian_continuous {φ : (ℝ^5) → ℝ} (hφ : ContDiff ℝ 2 φ) :
    Continuous (Δ φ) := by
  let b := EuclideanSpace.basisFun (Fin 5) ℝ
  have h : (Δ φ) = fun x => ∑ i : Fin 5, (fderiv ℝ ((fun (x_ : (ℝ^5)) => (fderiv ℝ φ x_ (b i)))) x (b i)) :=
    funext (laplacian_as_partials hφ b)
  rw [h]
  exact continuous_finsetSum _ fun i _ => partial_continuous (partial_contDiff hφ (b i)) (b i)

private theorem laplacian_compact {φ : (ℝ^5) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) : HasCompactSupport (Δ φ) := by
  let b := EuclideanSpace.basisFun (Fin 5) ℝ
  have h : (Δ φ) = ∑ i : Fin 5, (fun (x_ : (ℝ^5)) => (fderiv ℝ ((fun (x_ : (ℝ^5)) => (fderiv ℝ φ x_ (b i)))) x_ (b i))) := by
    funext x
    rw [laplacian_as_partials hφ b x, Finset.sum_apply]
  rw [h]
  exact HasCompactSupport.finset_sum fun i _ => partial_compact (partial_compact hφc (b i)) (b i)

theorem uPlus_weak_solution {u : (ℝ^5) → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u)
    {φ : (ℝ^5) → ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    ∫ x, ((Δ φ) x * (⨆ t_ : ℝ, u (x + t_ • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)))) + φ x * ((⨆ t_ : ℝ, u (x + t_ • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)))) - ((⨆ t_ : ℝ, u (x + t_ • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))))) ^ 3)) = 0 := by
  let b := EuclideanSpace.basisFun (Fin 5) ℝ
  have hstep (t : ℝ) :
      ∫ x, ((Δ φ) x * u (x + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) + φ x * (u (x + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) - u (x + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) ^ 3)) = 0 := by
    have hU1 : ContDiff ℝ 1 u := hu.regular.of_le (by norm_num)
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
    have hIbP (i : Fin 5) :
        (∫ x, (fderiv ℝ ((fun (x_ : (ℝ^5)) => (fderiv ℝ φ x_ (b i)))) x (b i)) * u (x + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)))) =
          ∫ x, φ x * (fderiv ℝ ((fun (x_ : (ℝ^5)) => (fderiv ℝ u x_ (b i)))) (x + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) (b i)) := by
      have h1 := integrate_shifted_by_parts hU1 (partial_contDiff hφ (b i))
        (partial_compact hφc (b i)) (t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) (b i)
      have h2 := integrate_shifted_by_parts (partial_contDiff hu.regular (b i)) hφ1 hφc
        (t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) (b i)
      rw [h1, h2, neg_neg]
    have hintL (i : Fin 5) : Integrable
        (fun x => (fderiv ℝ ((fun (x_ : (ℝ^5)) => (fderiv ℝ φ x_ (b i)))) x (b i)) * u (x + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)))) :=
      integrate_compact_mul
        (partial_continuous (partial_contDiff hφ (b i)) (b i))
        (hu.regular.continuous.comp (continuous_id.add continuous_const))
        (partial_compact (partial_compact hφc (b i)) (b i))
    have hintR (i : Fin 5) : Integrable
        (fun x => φ x * (fderiv ℝ ((fun (x_ : (ℝ^5)) => (fderiv ℝ u x_ (b i)))) (x + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) (b i))) :=
      integrate_compact_mul hφ.continuous
        ((partial_continuous (partial_contDiff hu.regular (b i)) (b i)).comp
          (continuous_id.add continuous_const)) hφc
    have hΔeq : (∫ x, (Δ φ) x * u (x + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)))) = ∫ x, φ x * (Δ u) (x + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) := by
      calc
        (∫ x, (Δ φ) x * u (x + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))))
            = ∫ x, ∑ i : Fin 5,
                (fderiv ℝ ((fun (x_ : (ℝ^5)) => (fderiv ℝ φ x_ (b i)))) x (b i)) * u (x + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) := by
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          dsimp only
          rw [laplacian_as_partials hφ b x, Finset.sum_mul]
        _ = ∑ i : Fin 5,
              ∫ x, (fderiv ℝ ((fun (x_ : (ℝ^5)) => (fderiv ℝ φ x_ (b i)))) x (b i)) * u (x + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) :=
          integral_finsetSum _ fun i _ => hintL i
        _ = ∑ i : Fin 5,
              ∫ x, φ x * (fderiv ℝ ((fun (x_ : (ℝ^5)) => (fderiv ℝ u x_ (b i)))) (x + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) (b i)) :=
          Finset.sum_congr rfl fun i _ => hIbP i
        _ = ∫ x, ∑ i : Fin 5,
              φ x * (fderiv ℝ ((fun (x_ : (ℝ^5)) => (fderiv ℝ u x_ (b i)))) (x + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) (b i)) :=
          (integral_finsetSum _ fun i _ => hintR i).symm
        _ = ∫ x, φ x * (Δ u) (x + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) := by
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          dsimp only
          rw [laplacian_as_partials hu.regular b (x + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))), Finset.mul_sum]
    have hA : Integrable (fun x => (Δ φ) x * u (x + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)))) :=
      integrate_compact_mul (laplacian_continuous hφ)
        (hu.regular.continuous.comp (continuous_id.add continuous_const))
        (laplacian_compact hφ hφc)
    have hB : Integrable (fun x => φ x * (u (x + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) - u (x + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) ^ 3)) :=
      integrate_compact_mul hφ.continuous
        ((hu.regular.continuous.comp (continuous_id.add continuous_const)).sub
          ((hu.regular.continuous.comp (continuous_id.add continuous_const)).pow 3)) hφc
    rw [integral_add hA hB, hΔeq]
    have hC : Integrable (fun x => φ x * (Δ u) (x + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)))) :=
      integrate_compact_mul hφ.continuous
        ((laplacian_continuous hu.regular).comp (continuous_id.add continuous_const)) hφc
    rw [← integral_add hC hB]
    have hzero : (fun x => φ x * (Δ u) (x + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) +
        φ x * (u (x + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) - u (x + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) ^ 3)) = fun _ => 0 := by
      funext x
      have hsol := hu.solution (x + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)))
      calc
        φ x * (Δ u) (x + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) + φ x * (u (x + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) - u (x + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) ^ 3)
            = φ x * ((Δ u) (x + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) + u (x + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) - u (x + t • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) ^ 3) := by ring
        _ = 0 := by rw [hsol, mul_zero]
    rw [hzero, integral_zero]
  let F : ℕ → (ℝ^5) → ℝ := fun n x =>
    (Δ φ) x * u (x + (n : ℝ) • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) + φ x * (u (x + (n : ℝ) • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) - u (x + (n : ℝ) • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) ^ 3)
  let G : (ℝ^5) → ℝ := fun x => (Δ φ) x * (⨆ t_ : ℝ, u (x + t_ • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)))) + φ x * ((⨆ t_ : ℝ, u (x + t_ • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)))) - ((⨆ t_ : ℝ, u (x + t_ • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))))) ^ 3)
  let bound : (ℝ^5) → ℝ := fun x => |(Δ φ) x| + 2 * |φ x|
  have hFmeas (n : ℕ) : AEStronglyMeasurable (F n) volume := by
    have hcont : Continuous (F n) :=
      ((laplacian_continuous hφ).mul
        (hu.regular.continuous.comp (continuous_id.add continuous_const))).add
        (hφ.continuous.mul
          ((hu.regular.continuous.comp (continuous_id.add continuous_const)).sub
            ((hu.regular.continuous.comp (continuous_id.add continuous_const)).pow 3)))
    exact hcont.aestronglyMeasurable
  have hbound : Integrable bound volume := by
    have h1 : Integrable (fun x => |(Δ φ) x|) volume :=
      (laplacian_continuous hφ).abs.integrable_of_hasCompactSupport
        ((laplacian_compact hφ hφc).comp_left abs_zero)
    have h2 : Integrable (fun x => 2 * |φ x|) volume :=
      (continuous_const.mul hφ.continuous.abs).integrable_of_hasCompactSupport
        ((hφc.comp_left abs_zero).mul_left)
    exact h1.add h2
  have hdom (n : ℕ) : ∀ᵐ x ∂volume, ‖F n x‖ ≤ bound x := by
    refine ae_of_all _ fun x => ?_
    have hux := abs_le_one_of_isBoundedSolution hu (x + (n : ℝ) • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)))
    have h1 : |u (x + (n : ℝ) • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) - u (x + (n : ℝ) • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) ^ 3| ≤ 2 := by
      have h3 : |u (x + (n : ℝ) • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) ^ 3| ≤ 1 := by
        rw [abs_pow]
        calc |u (x + (n : ℝ) • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)))| ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hux 3
          _ = 1 := one_pow 3
      calc |u (x + (n : ℝ) • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) - u (x + (n : ℝ) • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) ^ 3|
          ≤ |u (x + (n : ℝ) • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)))| + |u (x + (n : ℝ) • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) ^ 3| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add hux h3
        _ = 2 := by norm_num
    rw [Real.norm_eq_abs]
    calc |F n x|
        ≤ |(Δ φ) x * u (x + (n : ℝ) • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)))| +
            |φ x * (u (x + (n : ℝ) • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) - u (x + (n : ℝ) • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) ^ 3)| := abs_add_le _ _
      _ = |(Δ φ) x| * |u (x + (n : ℝ) • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)))| +
            |φ x| * |u (x + (n : ℝ) • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) - u (x + (n : ℝ) • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) ^ 3| := by rw [abs_mul, abs_mul]
      _ ≤ |(Δ φ) x| * 1 + |φ x| * 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hux (abs_nonneg _))
            (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
      _ = bound x := by dsimp [bound]; ring
  have hlim : ∀ᵐ x ∂volume, Tendsto (fun n : ℕ => F n x) atTop (𝓝 (G x)) := by
    refine ae_of_all _ fun x => ?_
    have hux : Tendsto (fun n : ℕ => u (x + (n : ℝ) • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)))) atTop (𝓝 ((⨆ t_ : ℝ, u (x + t_ • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)))))) :=
      (tendsto_line_atTop hu hpos x).comp tendsto_natCast_atTop_atTop
    exact (tendsto_const_nhds.mul hux).add (tendsto_const_nhds.mul (hux.sub (hux.pow 3)))
  have hT := tendsto_integral_of_dominated_convergence bound hFmeas hbound hdom hlim
  have h0 : Tendsto (fun n : ℕ => ∫ x, F n x) atTop (𝓝 0) := by
    have heq : (fun n : ℕ => ∫ x, F n x) = fun _ => 0 := funext fun n => hstep (n : ℝ)
    rw [heq]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hT h0

theorem uPlus_stability {u : (ℝ^5) → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u)
    {φ : (ℝ^5) → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    0 ≤ ∫ x, (‖∇ φ x‖ ^ 2 + (3 * ((⨆ t_ : ℝ, u (x + t_ • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))))) ^ 2 - 1) * (φ x) ^ 2) := by
  let F : ℕ → (ℝ^5) → ℝ := fun n x =>
    ‖∇ φ x‖ ^ 2 + (3 * (u (x + (n : ℝ) • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)))) ^ 2 - 1) * (φ x) ^ 2
  let G : (ℝ^5) → ℝ := fun x => ‖∇ φ x‖ ^ 2 + (3 * ((⨆ t_ : ℝ, u (x + t_ • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))))) ^ 2 - 1) * (φ x) ^ 2
  let bound : (ℝ^5) → ℝ := fun x => ‖∇ φ x‖ ^ 2 + 2 * (φ x) ^ 2
  have hstep (n : ℕ) : 0 ≤ ∫ x, F n x :=
    stability_ineq (shift_solution hu ((n : ℝ) • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)))) (shift_pos hu hpos ((n : ℝ) • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)))) hφ hφc
  have hFmeas (n : ℕ) : AEStronglyMeasurable (F n) volume := by
    have hcont : Continuous (F n) :=
      ((gradient_continuous hφ).norm.pow 2).add
        (((continuous_const.mul
          ((hu.regular.continuous.comp (continuous_id.add continuous_const)).pow 2)).sub
          continuous_const).mul (hφ.continuous.pow 2))
    exact hcont.aestronglyMeasurable
  have hbound : Integrable bound volume := by
    have h1 : Integrable (fun x => ‖∇ φ x‖ ^ 2) volume :=
      (inner_gradient_integrable hφ hφ hφc).congr (ae_of_all _ fun x => real_inner_self_eq_norm_sq _)
    have hφsqc : HasCompactSupport (fun x => (φ x) ^ 2) :=
      HasCompactSupport.comp_left (g := fun t : ℝ => t ^ 2) hφc (by norm_num)
    have h2 : Integrable (fun x => 2 * (φ x) ^ 2) volume :=
      (continuous_const.mul (hφ.continuous.pow 2)).integrable_of_hasCompactSupport hφsqc.mul_left
    exact h1.add h2
  have hdom (n : ℕ) : ∀ᵐ x ∂volume, ‖F n x‖ ≤ bound x := by
    refine ae_of_all _ fun x => ?_
    have hux := abs_le.mp (abs_le_one_of_isBoundedSolution hu (x + (n : ℝ) • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))))
    have hsq : u (x + (n : ℝ) • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) ^ 2 ≤ 1 := by nlinarith [hux.1, hux.2]
    have h3 : |3 * u (x + (n : ℝ) • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) ^ 2 - 1| ≤ 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (u (x + (n : ℝ) • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))))]
    rw [Real.norm_eq_abs]
    calc |F n x|
        ≤ |‖∇ φ x‖ ^ 2| + |(3 * u (x + (n : ℝ) • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) ^ 2 - 1) * (φ x) ^ 2| := abs_add_le _ _
      _ = ‖∇ φ x‖ ^ 2 + |3 * u (x + (n : ℝ) • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) ^ 2 - 1| * (φ x) ^ 2 := by
          rw [abs_of_nonneg (sq_nonneg ‖∇ φ x‖), abs_mul, abs_of_nonneg (sq_nonneg (φ x))]
      _ ≤ ‖∇ φ x‖ ^ 2 + 2 * (φ x) ^ 2 :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right h3 (sq_nonneg (φ x)))
  have hlim : ∀ᵐ x ∂volume, Tendsto (fun n : ℕ => F n x) atTop (𝓝 (G x)) := by
    refine ae_of_all _ fun x => ?_
    have hux : Tendsto (fun n : ℕ => u (x + (n : ℝ) • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)))) atTop (𝓝 ((⨆ t_ : ℝ, u (x + t_ • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)))))) :=
      (tendsto_line_atTop hu hpos x).comp tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.add (((tendsto_const_nhds.mul (hux.pow 2)).sub tendsto_const_nhds).mul
      tendsto_const_nhds)
  have hT := tendsto_integral_of_dominated_convergence bound hFmeas hbound hdom hlim
  exact ge_of_tendsto hT (Eventually.of_forall hstep)

theorem integral_partial_eq_zero {g : (ℝ^5) → ℝ} (hg : ContDiff ℝ 1 g)
    (hgc : HasCompactSupport g) (e : (ℝ^5)) :
    ∫ x, (fderiv ℝ g x e) = 0 := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (0 : (ℝ^5)) |>.mp hgc.isBounded
  let R' : ℝ := max R 0 + 1
  have hR'pos : 0 < R' := by dsimp [R']; linarith [le_max_right R 0]
  let χ : ContDiffBump (0 : (ℝ^5)) := ⟨R', R' + 1, hR'pos, by linarith⟩
  have hχ1 : ContDiff ℝ 1 (χ : (ℝ^5) → ℝ) := χ.contDiff
  have hIbP := integrate_shifted_by_parts hg hχ1 χ.hasCompactSupport 0 e
  have hlhs : (fun x => (fderiv ℝ χ x e) * g (x + 0)) = fun _ => 0 := by
    funext x
    simp only [add_zero]
    by_cases hx : x ∈ tsupport g
    · have hball : x ∈ Metric.ball (0 : (ℝ^5)) R' := by
        have hmem := hR hx
        rw [Metric.mem_closedBall] at hmem
        rw [Metric.mem_ball]
        dsimp [R']
        linarith [le_max_left R 0]
      have hev : (χ : (ℝ^5) → ℝ) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hball] with y hy
        exact χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
      have hfd : fderiv ℝ (χ : (ℝ^5) → ℝ) x = 0 := by
        rw [hev.fderiv_eq, fderiv_const_apply]
      simp [hfd]
    · have hgx : g x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [hgx]
  have hrhs : (fun x => χ x * (fderiv ℝ g (x + 0) e)) = fun x => (fderiv ℝ g x e) := by
    funext x
    simp only [add_zero]
    by_cases hx : x ∈ tsupport g
    · have hcb : x ∈ Metric.closedBall (0 : (ℝ^5)) R' := by
        have hmem := hR hx
        rw [Metric.mem_closedBall] at hmem ⊢
        dsimp [R']
        linarith [le_max_left R 0]
      rw [χ.one_of_mem_closedBall hcb, one_mul]
    · have hev : g =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hx] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have hfd : fderiv ℝ g x = 0 := by
        rw [hev.fderiv_eq, fderiv_const_apply]
      simp [hfd]
  rw [hlhs, hrhs, integral_zero] at hIbP
  linarith

theorem integral_laplacian_eq_zero {φ : (ℝ^5) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) : ∫ x, (Δ φ) x = 0 := by
  let b := EuclideanSpace.basisFun (Fin 5) ℝ
  have hint (i : Fin 5) : Integrable ((fun (x_ : (ℝ^5)) => (fderiv ℝ ((fun (x_ : (ℝ^5)) => (fderiv ℝ φ x_ (b i)))) x_ (b i)))) volume :=
    (partial_continuous (partial_contDiff hφ (b i)) (b i)).integrable_of_hasCompactSupport
      (partial_compact (partial_compact hφc (b i)) (b i))
  have hfun : (Δ φ) = fun x => ∑ i : Fin 5, (fderiv ℝ ((fun (x_ : (ℝ^5)) => (fderiv ℝ φ x_ (b i)))) x (b i)) :=
    funext (laplacian_as_partials hφ b)
  rw [hfun, integral_finsetSum _ fun i _ => hint i]
  calc
    ∑ i : Fin 5, ∫ x, (fderiv ℝ ((fun (x_ : (ℝ^5)) => (fderiv ℝ φ x_ (b i)))) x (b i))
        = ∑ _i : Fin 5, (0 : ℝ) :=
      Finset.sum_congr rfl fun i _ =>
        integral_partial_eq_zero (partial_contDiff hφ (b i)) (partial_compact hφc (b i)) (b i)
    _ = 0 := Finset.sum_const_zero

theorem sup_value_of_uPlus_const {u : (ℝ^5) → ℝ} (hu : DeGiorgi.IsBoundedSolution u)
    (hpos : DeGiorgi.HasPositiveDeriv u)
    (hconst : ∃ c : ℝ, ∀ x : (ℝ^5), (⨆ t_ : ℝ, u (x + t_ • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)))) = c) :
    ∀ x : (ℝ^5), (⨆ t_ : ℝ, u (x + t_ • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)))) = 1 := by
  obtain ⟨c, hc⟩ := hconst
  let B : ContDiffBump (0 : (ℝ^5)) := ⟨1, 2, by norm_num, by norm_num⟩
  have hB2 : ContDiff ℝ 2 (B : (ℝ^5) → ℝ) := B.contDiff
  have hB1 : ContDiff ℝ 1 (B : (ℝ^5) → ℝ) := B.contDiff
  have hBc : HasCompactSupport (B : (ℝ^5) → ℝ) := B.hasCompactSupport
  have hB0 : B 0 = 1 := B.one_of_mem_closedBall (by simp [B])
  have hBint : Integrable (B : (ℝ^5) → ℝ) volume :=
    B.continuous.integrable_of_hasCompactSupport hBc
  have hBpos : 0 < ∫ x, B x :=
    integral_pos_of_integrable_nonneg_nonzero (x := (0 : (ℝ^5))) B.continuous hBint
      (fun _ => B.nonneg) (by simp [hB0])
  have hBsqc : HasCompactSupport (fun x => (B x) ^ 2) :=
    HasCompactSupport.comp_left (g := fun t : ℝ => t ^ 2) hBc (by norm_num)
  have hBsq_int : Integrable (fun x => (B x) ^ 2) volume :=
    (B.continuous.pow 2).integrable_of_hasCompactSupport hBsqc
  have hBsq_pos : 0 < ∫ x, (B x) ^ 2 :=
    integral_pos_of_integrable_nonneg_nonzero (x := (0 : (ℝ^5))) (B.continuous.pow 2) hBsq_int
      (fun _ => sq_nonneg _) (by simp [hB0])
  have hweak := uPlus_weak_solution hu hpos hB2 hBc
  have hweak_c : (∫ x, (Δ (B : (ℝ^5) → ℝ)) x * c) + (∫ x, B x * (c - c ^ 3)) = 0 := by
    have h1 : Integrable (fun x => (Δ (B : (ℝ^5) → ℝ)) x * c) volume :=
      ((laplacian_continuous hB2).mul continuous_const).integrable_of_hasCompactSupport
        ((laplacian_compact hB2 hBc).mul_right)
    have h2 : Integrable (fun x => B x * (c - c ^ 3)) volume :=
      (B.continuous.mul continuous_const).integrable_of_hasCompactSupport (hBc.mul_right)
    rw [← integral_add h1 h2]
    exact (integral_congr_ae (ae_of_all _ fun x => by rw [hc x])).symm.trans hweak
  rw [integral_mul_const, integral_laplacian_eq_zero hB2 hBc, zero_mul, zero_add,
    integral_mul_const] at hweak_c
  have hc_cubic : c - c ^ 3 = 0 := by
    rcases mul_eq_zero.mp hweak_c with h | h
    · exact absurd h hBpos.ne'
    · exact h
  have hc_gt : -1 < c := by
    have h1 := (abs_lt.mp (abs_lt_one_of_posDeriv hu hpos 0)).1
    have h2 := (sup_bounds hu hpos 0).1
    have h3 : (⨆ t_ : ℝ, u (0 + t_ • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)))) = c := hc 0
    beta_reduce at h3
    linarith
  have hc_ne_zero : c ≠ 0 := by
    intro hc0
    let Igrad : ℝ := ∫ y : (ℝ^5), ‖∇ (B : (ℝ^5) → ℝ) y‖ ^ 2
    let IL2 : ℝ := ∫ y : (ℝ^5), (B y) ^ 2
    have hIgrad_nn : 0 ≤ Igrad := integral_nonneg fun y => sq_nonneg _
    let r : ℝ := Igrad / IL2 + 1
    have hr_gt1 : 1 ≤ r := by dsimp [r]; linarith [div_nonneg hIgrad_nn hBsq_pos.le]
    have hr_pos : 0 < r := by linarith
    let ψ : (ℝ^5) → ℝ := fun x => B (r⁻¹ • x)
    have hψ : ContDiff ℝ 1 ψ := hB1.comp (contDiff_id.const_smul r⁻¹)
    have hψc : HasCompactSupport ψ :=
      hBc.comp_homeomorph (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr_pos.ne'))
    have hstab := uPlus_stability hu hpos hψ hψc
    have hgrad_ψ (x : (ℝ^5)) : ‖∇ ψ x‖ ^ 2 = (r⁻¹) ^ 2 * ‖∇ (B : (ℝ^5) → ℝ) (r⁻¹ • x)‖ ^ 2 := by
      have hf : fderiv ℝ ψ x = r⁻¹ • fderiv ℝ (B : (ℝ^5) → ℝ) (r⁻¹ • x) := by
        have hcomp := (hB1.differentiable one_ne_zero (r⁻¹ • x)).hasFDerivAt.comp x
          ((hasFDerivAt_id x).const_smul r⁻¹)
        have hf' := hcomp.fderiv
        ext v
        change fderiv ℝ ((B : (ℝ^5) → ℝ) ∘ HSMul.hSMul r⁻¹) x v =
          (r⁻¹ • fderiv ℝ (B : (ℝ^5) → ℝ) (r⁻¹ • x)) v
        rw [hf']
        simp
      have hgv : ∇ ψ x = r⁻¹ • ∇ (B : (ℝ^5) → ℝ) (r⁻¹ • x) := by
        simp [gradient, hf]
      rw [hgv, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hdim5 : Module.finrank ℝ (ℝ^5) = 5 := by simp
    have hcov1 : (∫ x : (ℝ^5), ‖∇ (B : (ℝ^5) → ℝ) (r⁻¹ • x)‖ ^ 2) = r ^ 5 * Igrad := by
      rw [Measure.integral_comp_smul volume (fun y : (ℝ^5) => ‖∇ (B : (ℝ^5) → ℝ) y‖ ^ 2) r⁻¹]
      simp [hdim5, abs_of_pos hr_pos, smul_eq_mul, Igrad]
    have hcov2 : (∫ x : (ℝ^5), (B (r⁻¹ • x)) ^ 2) = r ^ 5 * IL2 := by
      rw [Measure.integral_comp_smul volume (fun y : (ℝ^5) => (B y) ^ 2) r⁻¹]
      simp [hdim5, abs_of_pos hr_pos, smul_eq_mul, IL2]
    have hstab' : 0 ≤ (r⁻¹) ^ 2 * (r ^ 5 * Igrad) - r ^ 5 * IL2 := by
      have h1 : Integrable (fun x => ‖∇ ψ x‖ ^ 2) volume :=
        (inner_gradient_integrable hψ hψ hψc).congr (ae_of_all _ fun x => real_inner_self_eq_norm_sq _)
      have h2 : Integrable (fun x => (3 * ((⨆ t_ : ℝ, u (x + t_ • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))))) ^ 2 - 1) * (ψ x) ^ 2) volume := by
        have heq : (fun x => (3 * ((⨆ t_ : ℝ, u (x + t_ • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))))) ^ 2 - 1) * (ψ x) ^ 2) = fun x => -(ψ x) ^ 2 := by
          funext x; rw [hc x, hc0]; ring
        rw [heq]
        have hψsqc : HasCompactSupport (fun x => (ψ x) ^ 2) :=
          HasCompactSupport.comp_left (g := fun t : ℝ => t ^ 2) hψc (by norm_num)
        exact ((hψ.continuous.pow 2).neg).integrable_of_hasCompactSupport hψsqc.neg
      rw [integral_add h1 h2] at hstab
      have hi1 : (∫ x : (ℝ^5), ‖∇ ψ x‖ ^ 2) = (r⁻¹) ^ 2 * (r ^ 5 * Igrad) := by
        calc
          (∫ x : (ℝ^5), ‖∇ ψ x‖ ^ 2)
              = ∫ x : (ℝ^5), (r⁻¹) ^ 2 * ‖∇ (B : (ℝ^5) → ℝ) (r⁻¹ • x)‖ ^ 2 :=
            integral_congr_ae (ae_of_all _ hgrad_ψ)
          _ = (r⁻¹) ^ 2 * ∫ x : (ℝ^5), ‖∇ (B : (ℝ^5) → ℝ) (r⁻¹ • x)‖ ^ 2 :=
            integral_const_mul _ _
          _ = (r⁻¹) ^ 2 * (r ^ 5 * Igrad) := by rw [hcov1]
      have hi2 : (∫ x : (ℝ^5), (3 * ((⨆ t_ : ℝ, u (x + t_ • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))))) ^ 2 - 1) * (ψ x) ^ 2) = -(r ^ 5 * IL2) := by
        have heq : (fun x => (3 * ((⨆ t_ : ℝ, u (x + t_ • (EuclideanSpace.single (0 : Fin 5) (1 : ℝ))))) ^ 2 - 1) * (ψ x) ^ 2) = fun x => -(B (r⁻¹ • x)) ^ 2 := by
          funext x; rw [hc x, hc0]; dsimp [ψ]; ring
        rw [heq, integral_neg, hcov2]
      linarith
    have hsimp : (r⁻¹) ^ 2 * (r ^ 5 * Igrad) - r ^ 5 * IL2 = r ^ 3 * (Igrad - r ^ 2 * IL2) := by
      field_simp [hr_pos.ne']
    rw [hsimp] at hstab'
    have hdiff : 0 ≤ Igrad - r ^ 2 * IL2 := nonneg_of_mul_nonneg_right hstab' (pow_pos hr_pos 3)
    have hr_sq : r ≤ r ^ 2 := by nlinarith
    have hcontra : Igrad < r ^ 2 * IL2 := by
      have h1 : Igrad < r * IL2 := by
        dsimp [r]
        rw [add_mul, div_mul_cancel₀ _ hBsq_pos.ne', one_mul]
        linarith
      nlinarith [hBsq_pos]
    linarith
  have hc_eq_one : c = 1 := by
    have hfac : c * (c - 1) * (c + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · rcases mul_eq_zero.mp h1 with h0 | h1'
      · exact absurd h0 hc_ne_zero
      · linarith
    · linarith
  intro x
  rw [hc x, hc_eq_one]

/- ### Section 6c: Alberti-Ambrosio-Cabre (2001) exact calibration, minimality, and energy growth -/


/-- Open core: the upper limit profile of a bounded monotone Allen-Cahn solution on R^5 is constant. -/
def H1 : Prop :=
  ∀ u : EuclideanSpace ℝ (Fin 5) → ℝ,
    ContDiff ℝ 2 u → (∃ C, ∀ x, |u x| ≤ C) →
    (∀ x, Δ u x + u x - u x ^ 3 = 0) →
    (∀ x, 0 < lineDeriv ℝ u x (EuclideanSpace.single 0 1)) →
    ∃ c : ℝ, ∀ x, (⨆ t : ℝ, u (x + t • EuclideanSpace.single 0 1)) = c

/-- Savin 2009 in dimension 5: monotone solutions with limits +-1 along e0 have constant
derivative quotients. -/
def H2 : Prop :=
  ∀ u : EuclideanSpace ℝ (Fin 5) → ℝ,
    ContDiff ℝ 2 u → (∃ C, ∀ x, |u x| ≤ C) →
    (∀ x, Δ u x + u x - u x ^ 3 = 0) →
    (∀ x, 0 < lineDeriv ℝ u x (EuclideanSpace.single 0 1)) →
    (∀ x, Tendsto (fun t : ℝ => u (x + t • EuclideanSpace.single 0 1)) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ => u (x + t • EuclideanSpace.single 0 1)) atBot (𝓝 (-1))) →
    ∃ c : Fin 5 → ℝ, ∀ i x,
      fderiv ℝ u x (EuclideanSpace.single i 1) = c i * fderiv ℝ u x (EuclideanSpace.single 0 1)

theorem main : H1 → H2 → type_of% @DeGiorgi.DeGiorgi_five := by
  intro h1 h2 u ⟨hu, hpos⟩
  have htop : ∀ v : EuclideanSpace ℝ (Fin 5) → ℝ, DeGiorgi.IsBoundedSolution v →
      DeGiorgi.HasPositiveDeriv v → ∀ x,
      Tendsto (fun t : ℝ => v (x + t • EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) atTop (𝓝 1) := by
    intro v hv hvpos x
    have hsup := sup_value_of_uPlus_const hv hvpos (h1 v hv.regular hv.bounded hv.solution hvpos) x
    have hl := tendsto_line_atTop hv hvpos x
    rwa [hsup] at hl
  have hbot : ∀ x,
      Tendsto (fun t : ℝ => u (x + t • EuclideanSpace.single (0 : Fin 5) (1 : ℝ))) atBot (𝓝 (-1)) := by
    intro x
    have ht := htop _ (reflect_solution hu) (reflect_pos hu hpos) (-x)
    have hcomp := ht.neg.comp tendsto_neg_atBot_atTop
    refine hcomp.congr fun s => ?_
    simp only [Function.comp_def, neg_neg]
    congr 1
    rw [neg_add, neg_neg, neg_smul, neg_neg]
  obtain ⟨c, hc⟩ := h2 u hu.regular hu.bounded hu.solution hpos fun x => ⟨htop u hu hpos x, hbot x⟩
  have hud : Differentiable ℝ u := hu.regular.differentiable (by norm_num)
  have hv : ∀ x, 0 < fderiv ℝ u x (EuclideanSpace.single (0 : Fin 5) (1 : ℝ)) := fun x => by
    simpa only [(hud x).lineDeriv_eq_fderiv] using hpos x
  exact hyperplanes_of_constant_quotient u hud hv c hc

end OMA.R_DeGiorgi_DeGiorgi_five_R1
