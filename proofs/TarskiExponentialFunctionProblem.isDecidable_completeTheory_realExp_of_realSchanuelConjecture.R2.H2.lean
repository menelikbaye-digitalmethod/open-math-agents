import OMAReductions.R_TarskiExponentialFunctionProblem_isDecidable_completeTheory_realExp_of_realSchanuelConjecture_R2
import Mathlib

/-!
# A regular square system through a zero of an exponential polynomial

The list representation and theorem statement come from reduction #22094
by @yuka30240. See
https://github.com/lefttosolve2/open-math-agents/pull/22094.

The geometric statement is used in the study of the real exponential field.
Compare Berarducci and Gallinaro, arXiv:2603.08365v3, Proposition 7.5.
The proof here uses a maximal Jacobian and the identity principle for real
analytic functions.
-/

/-
# Analytic evaluation of integer exponential polynomials

The two tags of a variable distinguish a coordinate from its exponential.
The resulting evaluation is analytic and its Fréchet derivative is given by
evaluating formal partial derivatives with the exponential chain rule.
-/

open scoped BigOperators

namespace TarskiRegularZero

abbrev Poly (n : ℕ) := MvPolynomial (Bool × Fin n) ℤ

abbrev Vec (n : ℕ) := Fin n → ℝ

noncomputable def evalAt {n : ℕ} (x : Vec n) : Poly n →+* ℝ :=
  MvPolynomial.eval₂Hom (Int.castRingHom ℝ)
    (fun v => if v.1 then Real.exp (x v.2) else x v.2)

noncomputable abbrev eval {n : ℕ} (p : Poly n) (x : Vec n) : ℝ := evalAt x p

/-- The formal derivative for the coordinate `j`, including the exponential chain rule. -/
noncomputable def expDerivative {n : ℕ} (j : Fin n) (p : Poly n) : Poly n :=
  MvPolynomial.pderiv (false, j) p +
    MvPolynomial.X (true, j) * MvPolynomial.pderiv (true, j) p

variable {n : ℕ}

@[simp] theorem eval_C (c : ℤ) (x : Vec n) : eval (MvPolynomial.C c) x = (c : ℝ) := by
  exact MvPolynomial.eval₂Hom_C ..

@[simp] theorem eval_X (v : Bool × Fin n) (x : Vec n) :
    eval (MvPolynomial.X v) x = if v.1 then Real.exp (x v.2) else x v.2 := by
  exact MvPolynomial.eval₂Hom_X' ..

@[simp] theorem expDerivative_C (j : Fin n) (c : ℤ) :
    expDerivative j (MvPolynomial.C c) = 0 := by
  simp [expDerivative]

theorem expDerivative_add (j : Fin n) (p q : Poly n) :
    expDerivative j (p + q) = expDerivative j p + expDerivative j q := by
  simp [expDerivative, mul_add, add_add_add_comm]

theorem expDerivative_sub (j : Fin n) (p q : Poly n) :
    expDerivative j (p - q) = expDerivative j p - expDerivative j q := by
  simp only [expDerivative, map_sub, mul_sub]
  abel

theorem expDerivative_mul (j : Fin n) (p q : Poly n) :
    expDerivative j (p * q) = expDerivative j p * q + p * expDerivative j q := by
  simp only [expDerivative, MvPolynomial.pderiv_mul]
  ring

theorem expDerivative_C_mul (j : Fin n) (c : ℤ) (p : Poly n) :
    expDerivative j (MvPolynomial.C c * p) = MvPolynomial.C c * expDerivative j p := by
  rw [expDerivative_mul, expDerivative_C, zero_mul, zero_add]

@[simp] theorem expDerivative_X_false (j i : Fin n) :
    expDerivative j (MvPolynomial.X (false, i)) = if j = i then 1 else 0 := by
  simp [expDerivative, Pi.single_apply, eq_comm]

@[simp] theorem expDerivative_X_true (j i : Fin n) :
    expDerivative j (MvPolynomial.X (true, i)) =
      if j = i then MvPolynomial.X (true, i) else 0 := by
  by_cases h : j = i
  · subst j
    simp [expDerivative]
  · simp [expDerivative, h, Ne.symm h]

/-- Evaluation of an integer exponential polynomial is real analytic. -/
theorem eval_analyticAt (p : Poly n) (x : Vec n) : AnalyticAt ℝ (eval p) x := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [show eval (MvPolynomial.C c : Poly n) = fun _ => (c : ℝ) from funext (eval_C c)]
    exact analyticAt_const
  | add p q hp hq =>
    change AnalyticAt ℝ (fun y => evalAt y (p + q)) x
    simp_rw [map_add]
    exact hp.add hq
  | mul_X p a hp =>
    change AnalyticAt ℝ (fun y => evalAt y (p * MvPolynomial.X a)) x
    simp_rw [map_mul]
    have h (i : Fin n) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).analyticAt x
    obtain ⟨b, i⟩ := a
    have heval : eval (MvPolynomial.X (b, i)) = fun y => if b then Real.exp (y i) else y i :=
      funext (eval_X (b, i))
    change AnalyticAt ℝ (fun y => eval p y * eval (MvPolynomial.X (b, i)) y) x
    rw [heval]
    cases b
    · exact hp.mul (h i)
    · exact hp.mul (h i).rexp'

private theorem fderiv_eval_X_apply (a : Bool × Fin n) (x v : Vec n) :
    fderiv ℝ (eval (MvPolynomial.X a)) x v =
      ∑ j, eval (expDerivative j (MvPolynomial.X a)) x * v j := by
  obtain ⟨b, i⟩ := a
  let proj := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i
  have h : HasFDerivAt (fun y : Vec n => y i) proj x := proj.hasFDerivAt
  have heval : eval (MvPolynomial.X (b, i)) = fun y => if b then Real.exp (y i) else y i :=
    funext (eval_X (b, i))
  rw [heval]
  cases b
  · change fderiv ℝ (fun y : Vec n => y i) x v = _
    rw [h.fderiv]
    simp [proj, apply_ite, ite_mul]
  · change fderiv ℝ (fun y : Vec n => Real.exp (y i)) x v = _
    rw [h.exp.fderiv]
    simp [proj, apply_ite, ite_mul]

/-- Evaluated formal derivatives are the coefficients of the Fréchet derivative. -/
theorem fderiv_eval_apply (p : Poly n) (x v : Vec n) :
    fderiv ℝ (eval p) x v = ∑ j, eval (expDerivative j p) x * v j := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [show eval (MvPolynomial.C c : Poly n) = fun _ => (c : ℝ) from funext (eval_C c)]
    simp only [fderiv_const_apply, zero_apply, expDerivative_C, map_zero,
      zero_mul, Finset.sum_const_zero]
  | add p q hp hq =>
    have h : eval (p + q) = fun y => eval p y + eval q y :=
      funext fun y => map_add (evalAt y) p q
    rw [h, fderiv_fun_add (eval_analyticAt p x).differentiableAt
      (eval_analyticAt q x).differentiableAt, add_apply, hp, hq]
    simp only [expDerivative_add, map_add, add_mul, Finset.sum_add_distrib]
  | mul_X p a hp =>
    have h : eval (p * MvPolynomial.X a) = fun y => eval p y * eval (MvPolynomial.X a) y :=
      funext fun y => map_mul (evalAt y) p (MvPolynomial.X a)
    rw [h, fderiv_fun_mul (eval_analyticAt p x).differentiableAt
      (eval_analyticAt (MvPolynomial.X a) x).differentiableAt,
      add_apply, smul_apply, smul_apply, hp, fderiv_eval_X_apply]
    simp only [expDerivative_mul, smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib,
      Finset.mul_sum]
    rw [add_comm]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro j _ <;> ring

end TarskiRegularZero

open Filter
open scoped Topology BigOperators

namespace TarskiRegularZero

private theorem le_analyticOrderAt_finset_sum {ι : Type*} (f : ι → ℝ → ℝ) (s : Finset ι)
    {r : ℕ∞} (h : ∀ i, r ≤ analyticOrderAt (f i) 0) :
    r ≤ analyticOrderAt (fun t => ∑ i ∈ s, f i t) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have hz : analyticOrderAt (fun _ : ℝ => (0 : ℝ)) 0 = ⊤ :=
        analyticOrderAt_eq_top.2 (Eventually.of_forall fun _ => rfl)
      simp only [Finset.sum_empty, hz, le_top]
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (le_min (h i) ih).trans
        (le_analyticOrderAt_add (f := f i) (g := fun t => ∑ j ∈ s, f j t))

/-- A family of analytic germs that vanishes at the base point and is closed under a
weighted differential system with an invertible leading coefficient vanishes locally. -/
theorem eventually_zero_of_closed_derivative {A ι : Type*} [Fintype ι]
    (S : Set A) (φ : A → ℝ → ℝ) (T : ι → A → A) (v : ι → ℝ) (D : ℝ → ℝ)
    (hD : AnalyticAt ℝ D 0) (hD0 : D 0 ≠ 0)
    (hφ : ∀ a ∈ S, AnalyticAt ℝ (φ a) 0) (hz : ∀ a ∈ S, φ a 0 = 0)
    (hT : ∀ i a, a ∈ S → T i a ∈ S)
    (hderiv : ∀ a ∈ S, (fun t => D t * deriv (φ a) t) =ᶠ[𝓝 0]
      (fun t => ∑ i, v i * φ (T i a) t)) :
    ∀ a ∈ S, ∀ᶠ t in 𝓝 0, φ a t = 0 := by
  have all_orders (n : ℕ) : ∀ a ∈ S, (n : ℕ∞) ≤ analyticOrderAt (φ a) 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
        intro a ha
        rw [Nat.cast_succ]
        apply (analyticOrderAt_deriv_ge_iff (hφ a ha) (hz a ha)).mp
        have horder : analyticOrderAt (deriv (φ a)) 0 =
            analyticOrderAt (fun t => ∑ i, v i * φ (T i a) t) 0 := by
          calc
            _ = analyticOrderAt (D * deriv (φ a)) 0 := by
              rw [analyticOrderAt_mul hD (hφ a ha).deriv, hD.analyticOrderAt_eq_zero.2 hD0,
                zero_add]
            _ = _ := analyticOrderAt_congr (hderiv a ha)
        rw [horder]
        apply le_analyticOrderAt_finset_sum (fun i t => v i * φ (T i a) t) Finset.univ
        intro i
        have hTi := hT i a ha
        change (n : ℕ∞) ≤ analyticOrderAt ((fun _ : ℝ => v i) * φ (T i a)) 0
        rw [analyticOrderAt_mul analyticAt_const (hφ _ hTi)]
        exact (ih _ hTi).trans le_add_self
  intro a ha
  exact analyticOrderAt_eq_top.1 (ENat.eq_top_iff_forall_ge.2 fun n => all_orders n a ha)

end TarskiRegularZero

open scoped BigOperators Matrix

namespace TarskiRegularZero

/-- Expand a row replacement using the corresponding column of the adjugate. -/
theorem det_updateRow_adj {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R) (i : ι) (row : ι → R) :
    (M.updateRow i row).det = ∑ j, row j * M.adjugate j i := by
  rw [← Matrix.cramer_transpose_apply, Matrix.cramer_eq_adjugate_mulVec,
    ← Matrix.adjugate_transpose, Matrix.mulVec_transpose, Matrix.vecMul_apply_eq_sum]

/-- An endomorphism acting by a real matrix is invertible exactly when its determinant is nonzero. -/
theorem isUnit_iff_det_ne_zero_of_mulVec {n : ℕ}
    (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (M : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ v, A v = M *ᵥ v) : IsUnit A ↔ M.det ≠ 0 := by
  have hA : A.toLinearMap = M.toLin' := LinearMap.ext h
  rw [ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap, hA, Matrix.isUnit_toLin'_iff,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- Pairing a preimage with a row gives the adjugate pairing after scaling by the determinant. -/
theorem det_mul_sum_of_mulVec_eq {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (M : Matrix ι ι R) (row w v : ι → R) (h : M *ᵥ w = v) :
    M.det * (∑ j, row j * w j) = ∑ i, v i * (∑ j, row j * M.adjugate j i) := by
  change M.det * (row ⬝ᵥ w) = v ⬝ᵥ (row ᵥ* M.adjugate)
  rw [dotProduct_comm v, ← Matrix.dotProduct_mulVec, ← h, Matrix.mulVec_mulVec,
    Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]

end TarskiRegularZero

namespace TarskiRegularZero

open Filter Metric Set
open scoped Topology

/-- An analytic coordinate chart turns a derivative-closed family into equations
on the slice parallel to the free coordinates. Rational values suffice on that slice. -/
theorem rationalSlice {n : ℕ} {A : Type*}
    (F : Vec n → Vec n) (φ : A → Vec n → ℝ) (D : Vec n → ℝ)
    (S : Finset (Fin n)) (T : Fin n → A → A) (x : Vec n)
    (hF : ∀ z, AnalyticAt ℝ F z) (hφ : ∀ a z, AnalyticAt ℝ (φ a) z)
    (hD : ∀ z, AnalyticAt ℝ D z) (hD₀ : D x ≠ 0)
    (hInv : IsUnit (fderiv ℝ F x))
    (hT : ∀ i ∉ S, ∀ a, φ a x = 0 → φ (T i a) x = 0)
    (hBalance : ∀ a z w, D z * fderiv ℝ (φ a) z w =
      ∑ i, (fderiv ℝ F z w) i * φ (T i a) z) :
    ∃ (z : Vec n) (q : Fin n → ℚ), IsUnit (fderiv ℝ F z) ∧
      (∀ i ∈ S, F z i = F x i) ∧ (∀ i ∉ S, F z i = (q i : ℝ)) ∧
      ∀ a, φ a x = 0 → φ a z = 0 := by
  classical
  let e := ContinuousLinearEquiv.ofBijective (fderiv ℝ F x)
    (LinearMap.ker_eq_bot.mpr (ContinuousLinearMap.isUnit_iff_bijective.mp hInv).1)
    (LinearMap.range_eq_top.mpr (ContinuousLinearMap.isUnit_iff_bijective.mp hInv).2)
  have hxderiv : HasStrictFDerivAt F (e : Vec n →L[ℝ] Vec n) x :=
    (hF x).hasStrictFDerivAt
  let chart := hxderiv.toOpenPartialHomeomorph F
  have hxsource : x ∈ chart.source := hxderiv.mem_toOpenPartialHomeomorph_source
  have hxtarget : F x ∈ chart.target := hxderiv.image_mem_toOpenPartialHomeomorph_target
  have hback : chart.symm (F x) = x := chart.left_inv hxsource
  have hF' : ContDiff ℝ 1 F :=
    (show AnalyticOnNhd ℝ F univ from fun z _ => hF z).contDiff
  have hregular : ∀ᶠ z in 𝓝 x, IsUnit (fderiv ℝ F z) :=
    (hF'.continuous_fderiv (by norm_num)).continuousAt (Units.isOpen.mem_nhds hInv)
  have hnear : ∀ᶠ u in 𝓝 (F x), u ∈ chart.target ∧ IsUnit (fderiv ℝ F (chart.symm u)) := by
    have ht : ∀ᶠ u in 𝓝 (F x), u ∈ chart.target :=
      chart.open_target.mem_nhds hxtarget
    refine ht.and ?_
    have hc := (chart.continuousAt_symm hxtarget).tendsto
    rw [hback] at hc
    exact hc.eventually hregular
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hnear
  have hright (u : Vec n) (hu : u ∈ ball (F x) r) : F (chart.symm u) = u :=
    chart.right_inv (hball hu).1
  have hinverse (u : Vec n) (hu : u ∈ ball (F x) r) : AnalyticAt ℝ chart.symm u := by
    let L := fderiv ℝ F (chart.symm u)
    have hb := ContinuousLinearMap.isUnit_iff_bijective.mp (hball hu).2
    let i := ContinuousLinearEquiv.ofBijective L
      (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)
    exact chart.analyticAt_symm (i := i) (hball hu).1 (hF _) rfl
  let restrict (u : Vec n) : Vec n := fun i => if i ∈ S then F x i else u i
  have hrestrict : Continuous restrict := by
    refine continuous_pi fun i => ?_
    by_cases hi : i ∈ S
    · simpa [restrict, hi] using (continuous_const : Continuous (fun _ : Vec n => F x i))
    · simpa [restrict, hi] using (continuous_apply i : Continuous (fun u : Vec n => u i))
  have href : restrict (F x) = F x := by ext i; simp [restrict]
  have hdense : DenseRange (fun q : Fin n → ℚ => fun i => (q i : ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  have hpre : restrict ⁻¹' ball (F x) r ∈ 𝓝 (F x) :=
    hrestrict.continuousAt (isOpen_ball.mem_nhds (by rw [href]; exact mem_ball_self hr))
  obtain ⟨q, hq⟩ := hdense.mem_nhds hpre
  let b := restrict (fun i => (q i : ℝ))
  have hb : b ∈ ball (F x) r := hq
  let v := b - F x
  let line (t : ℝ) := F x + t • v
  have hline₀ : line 0 = F x := by simp [line]
  have hline₁ : line 1 = b := by simp [line, v]
  have hlineA (t : ℝ) : AnalyticAt ℝ line t := by
    exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hlineD (t : ℝ) : HasDerivAt line v t := by
    change HasDerivAt (fun u : ℝ => F x + u • v) v t
    simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const v).const_add (F x)
  have hlineBall (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : line t ∈ ball (F x) r := by
    have hcomb := (convex_ball (F x) r) (mem_ball_self hr) hb
      (show 0 ≤ 1 - t by linarith [ht.2]) ht.1 (show 1 - t + t = 1 by ring)
    convert hcomb using 1
    simp only [line, v, smul_sub, sub_smul, one_smul]
    abel
  let path (t : ℝ) := chart.symm (line t)
  have hpath₀ : path 0 = x := by simpa only [path, hline₀] using hback
  have hpath₁ : path 1 = chart.symm b := by simp [path, hline₁]
  have hpathA (t : ℝ) (ht : line t ∈ ball (F x) r) : AnalyticAt ℝ path t :=
    (hinverse _ ht).comp (hlineA t)
  have hlineBallNear (t : ℝ) (ht : line t ∈ ball (F x) r) :
      ∀ᶠ u in 𝓝 t, line u ∈ ball (F x) r :=
    (hlineA t).continuousAt (isOpen_ball.mem_nhds ht)
  have hchain (t : ℝ) (ht : line t ∈ ball (F x) r) :
      fderiv ℝ F (path t) (deriv path t) = v := by
    have heq : F ∘ path =ᶠ[𝓝 t] line :=
      (hlineBallNear t ht).mono fun u hu => hright _ hu
    have h := (hF (path t)).differentiableAt.hasFDerivAt.comp_hasDerivAt t
      (hpathA t ht).differentiableAt.hasDerivAt
    exact (h.congr_of_eventuallyEq heq.symm).deriv.symm.trans (hlineD t).deriv
  have hvzero (i : Fin n) (hi : i ∈ S) : v i = 0 := by
    simp [v, b, restrict, hi]
  let s : Set A := {a | φ a x = 0}
  let move (i : Fin n) (a : A) := if i ∈ S then a else T i a
  let f (a : A) (t : ℝ) := φ a (path t)
  let d (t : ℝ) := D (path t)
  have hpathBall₀ : line 0 ∈ ball (F x) r := hline₀ ▸ mem_ball_self hr
  have hclosed (i : Fin n) (a : A) (ha : a ∈ s) : move i a ∈ s := by
    by_cases hi : i ∈ S
    · simpa only [move, if_pos hi] using ha
    · simpa only [move, if_neg hi, s, mem_ofPred_eq] using hT i hi a ha
  have hdiff (a : A) :
      (fun t => d t * deriv (f a) t) =ᶠ[𝓝 0]
        (fun t => ∑ i, v i * f (move i a) t) := by
    filter_upwards [hlineBallNear 0 hpathBall₀] with t ht
    have hderiv : deriv (f a) t = fderiv ℝ (φ a) (path t) (deriv path t) :=
      ((hφ a (path t)).differentiableAt.hasFDerivAt.comp_hasDerivAt t
        (hpathA t ht).differentiableAt.hasDerivAt).deriv
    change D (path t) * deriv (f a) t = _
    rw [hderiv, hBalance, hchain t ht]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ S
    · simp [hvzero i hi]
    · simp [f, move, hi]
  have hvanish := eventually_zero_of_closed_derivative s f move v d ((hD _).comp (hpathA _ hpathBall₀))
    (by simpa only [d, hpath₀] using hD₀)
    (fun a _ => (hφ a _).comp (hpathA _ hpathBall₀))
    (fun a ha => by
      change φ a x = 0 at ha
      simpa only [f, hpath₀] using ha)
    hclosed (fun a _ => hdiff a)
  refine ⟨chart.symm b, q, (hball hb).2, ?_, ?_, ?_⟩
  · intro i hi
    simp [hright b hb, b, restrict, hi]
  · intro i hi
    simp [hright b hb, b, restrict, hi]
  · intro a ha
    have han : AnalyticOnNhd ℝ (f a) (Icc (0 : ℝ) 1) :=
      fun t ht => (hφ a _).comp (hpathA t (hlineBall t ht))
    have hzero := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_Icc (0 : ℝ) 1).isPreconnected (by simp) (hvanish a ha)
    simpa only [f, hpath₁, Pi.zero_apply] using hzero (show (1 : ℝ) ∈ Icc 0 1 by simp)


end TarskiRegularZero

namespace TarskiRegularZero

open MvPolynomial
open scoped BigOperators Matrix

noncomputable def system {n : ℕ} (g : Fin n → Poly n) (x : Vec n) : Vec n :=
  fun i => eval (g i) x

private noncomputable def jacobian {n : ℕ} (g : Fin n → Poly n) :
    Matrix (Fin n) (Fin n) (Poly n) :=
  fun i j => expDerivative j (g i)

private theorem system_analyticAt {n : ℕ} (g : Fin n → Poly n) (x : Vec n) :
    AnalyticAt ℝ (system g) x :=
  analyticAt_pi_iff.mpr fun i => eval_analyticAt (g i) x

private theorem fderiv_system_apply {n : ℕ} (g : Fin n → Poly n) (x w : Vec n) :
    fderiv ℝ (system g) x w = (evalAt x).mapMatrix (jacobian g) *ᵥ w := by
  unfold system
  rw [fderiv_pi (fun i => (eval_analyticAt (g i) x).differentiableAt)]
  funext i
  exact fderiv_eval_apply (g i) x w

private theorem system_isUnit_iff {n : ℕ} (g : Fin n → Poly n) (x : Vec n) :
    IsUnit (fderiv ℝ (system g) x) ↔ eval (jacobian g).det x ≠ 0 := by
  change IsUnit (fderiv ℝ (system g) x) ↔ (evalAt x) (jacobian g).det ≠ 0
  rw [isUnit_iff_det_ne_zero_of_mulVec _ _ (fderiv_system_apply g x), (evalAt x).map_det]

private noncomputable def tangent {n : ℕ} (g : Fin n → Poly n)
    (i : Fin n) (p : Poly n) : Poly n :=
  ∑ j, expDerivative j p * (jacobian g).adjugate j i

private theorem jacobian_update {n : ℕ} (g : Fin n → Poly n) (i : Fin n) (p : Poly n) :
    jacobian (Function.update g i p) =
      (jacobian g).updateRow i (fun j => expDerivative j p) := by
  classical
  ext k j
  by_cases hk : k = i
  · subst k
    simp [jacobian]
  · simp [jacobian, hk, Function.update_of_ne, Matrix.updateRow_ne]

private theorem tangent_balance {n : ℕ} (g : Fin n → Poly n) (p : Poly n) (z w : Vec n) :
    eval (jacobian g).det z * fderiv ℝ (eval p) z w =
      ∑ i, (fderiv ℝ (system g) z w) i * eval (tangent g i p) z := by
  rw [fderiv_system_apply, fderiv_eval_apply]
  simp only [eval, (evalAt z).map_det]
  have h (i : Fin n) : eval (tangent g i p) z =
      ∑ j, eval (expDerivative j p) z *
        ((evalAt z).mapMatrix (jacobian g)).adjugate j i := by
    simp only [eval, tangent, map_sum, map_mul, ← RingHom.map_adjugate]
    rfl
  simp_rw [h]
  exact det_mul_sum_of_mulVec_eq _ _ _ _ rfl

/-- A zero of an exponential polynomial lies on a local zero set containing
a regular point of a square integer exponential-polynomial system. -/
theorem polynomial_witness {n : ℕ} (p : Poly n) (x : Vec n) (hx : eval p x = 0) :
    ∃ (g : Fin n → Poly n) (y : Vec n), system g y = 0 ∧
      IsUnit (fderiv ℝ (system g) y) ∧ eval p y = 0 := by
  classical
  let cand : Finset (Finset (Fin n)) := Finset.univ.powerset.filter fun S =>
    ∃ g : Fin n → Poly n, (∀ i ∈ S, eval (g i) x = 0) ∧
      (∀ i ∉ S, g i = X (false, i)) ∧ eval (jacobian g).det x ≠ 0
  have hmem (S : Finset (Fin n)) :
      S ∈ cand ↔ ∃ g : Fin n → Poly n, (∀ i ∈ S, eval (g i) x = 0) ∧
        (∀ i ∉ S, g i = X (false, i)) ∧ eval (jacobian g).det x ≠ 0 := by
    simp [cand]
  have hbase : jacobian (fun i : Fin n => (X (false, i) : Poly n)) = 1 := by
    ext i j
    simp [jacobian, expDerivative_X_false, Matrix.one_apply, eq_comm]
  have hnonempty : cand.Nonempty := ⟨∅, (hmem ∅).mpr
    ⟨fun i => X (false, i), by simp, by simp, by simp [hbase, eval]⟩⟩
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image cand Finset.card hnonempty
  obtain ⟨g, hvanish, hfree, hinv⟩ := (hmem S).mp hS
  have hclosed (i : Fin n) (hi : i ∉ S) (a : Poly n) (ha : eval a x = 0) :
      eval (tangent g i a) x = 0 := by
    by_contra hne
    have hgood : insert i S ∈ cand := (hmem _).mpr ⟨Function.update g i a, by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · simpa only [Function.update_self] using ha
      · have hki : k ≠ i := fun e => hi (e ▸ hk)
        simpa only [Function.update_of_ne hki] using hvanish k hk, by
      intro k hk
      have hki : k ≠ i := fun e => hk (Finset.mem_insert.mpr (Or.inl e))
      simpa only [Function.update_of_ne hki] using
        hfree k (fun h => hk (Finset.mem_insert_of_mem h)), by
      rwa [jacobian_update, det_updateRow_adj]⟩
    have hlt := hmax _ hgood
    rw [Finset.card_insert_of_notMem hi] at hlt
    omega
  obtain ⟨y, q, hyInv, hyS, hyFree, hyAll⟩ := rationalSlice
    (system g) eval (eval (jacobian g).det) S (tangent g) x
    (system_analyticAt g) eval_analyticAt (eval_analyticAt _) hinv
    ((system_isUnit_iff g x).2 hinv) hclosed (tangent_balance g)
  let coeff (i : Fin n) : ℤ := if i ∈ S then 1 else (q i).den
  let g' (i : Fin n) : Poly n := if i ∈ S then g i
    else C (coeff i) * X (false, i) - C (q i).num
  have hscale (i : Fin n) : (coeff i : ℝ) ≠ 0 := by
    by_cases hi : i ∈ S
    · simp [coeff, hi]
    · simp [coeff, hi, (q i).den_nz]
  have hjac : jacobian g' = Matrix.diagonal (fun i => C (coeff i)) * jacobian g := by
    apply Matrix.ext
    intro i j
    rw [Matrix.diagonal_mul]
    by_cases hi : i ∈ S
    · simp [jacobian, g', coeff, hi]
    · simp only [jacobian, g', if_neg hi, hfree i hi, expDerivative_sub,
        expDerivative_C_mul, expDerivative_C, sub_zero]
  have hnewInv : IsUnit (fderiv ℝ (system g') y) := (system_isUnit_iff g' y).2 (by
    simp only [eval, hjac, Matrix.det_mul, map_mul, Matrix.det_diagonal, map_prod]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => by simpa [eval_C] using hscale i))
      ((system_isUnit_iff g y).1 hyInv))
  refine ⟨g', y, ?_, hnewInv, hyAll p hx⟩
  ext i
  by_cases hi : i ∈ S
  · simpa [system, g', hi, hvanish i hi] using hyS i hi
  · have hq : y i = (q i : ℝ) := by
      simpa [system, hfree i hi, eval_X] using hyFree i hi
    rw [Rat.cast_def, eq_div_iff (by exact_mod_cast (q i).den_nz)] at hq
    simpa [system, g', hi, coeff, map_sub, map_mul, eval_C, eval_X, mul_comm _ (y i)] using
      sub_eq_zero.mpr hq


end TarskiRegularZero

namespace TarskiRegularZero

open MvPolynomial

abbrev P := List (ℤ × List (Bool × ℕ))

noncomputable def val (p : P) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (p.map fun t => (t.1 : ℝ) * (t.2.map fun v =>
    let u := if h : v.2 < n then x ⟨v.2, h⟩ else 0
    if v.1 then Real.exp u else u).prod).sum

private noncomputable def factorPoly (n : ℕ) (v : Bool × ℕ) : Poly n :=
  if h : v.2 < n then X (v.1, ⟨v.2, h⟩) else if v.1 then 1 else 0

private theorem eval_factorPoly {n : ℕ} (v : Bool × ℕ) (x : Vec n) :
    eval (factorPoly n v) x =
      (let u := if h : v.2 < n then x ⟨v.2, h⟩ else 0
       if v.1 then Real.exp u else u) := by
  by_cases h : v.2 < n
  · simp [factorPoly, h]
  · cases hv : v.1 <;> simp [factorPoly, h, hv]

private noncomputable def fromList (n : ℕ) (p : P) : Poly n :=
  (p.map fun t => C t.1 * (t.2.map (factorPoly n)).prod).sum

private theorem eval_fromList {n : ℕ} (p : P) (x : Vec n) :
    eval (fromList n p) x = val p x := by
  unfold fromList val
  simp only [map_list_sum, List.map_map, Function.comp_def, map_mul, eval_C,
    map_list_prod, eval_factorPoly]

private theorem val_append {n : ℕ} (a b : P) (x : Vec n) :
    val (a ++ b) x = val a x + val b x := by
  simp [val]

private theorem val_mul_factor {n : ℕ} (p : P) (v : Bool × Fin n) (x : Vec n) :
    val (p.map fun t => (t.1, (v.1, v.2.val) :: t.2)) x =
      val p x * eval (X v) x := by
  induction p with
  | nil => simp [val]
  | cons t p ih =>
      simp only [val, List.map_cons, List.sum_cons, List.prod_cons, dif_pos v.2.isLt] at ih ⊢
      rw [add_mul, ← ih, eval_X]
      ring

private theorem exists_list_eval {n : ℕ} (p : Poly n) :
    ∃ l : P, ∀ x : Vec n, val l x = eval p x := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨[(c, [])], fun x => by simp [val]⟩
  | add a b ha hb =>
      obtain ⟨p, hp⟩ := ha
      obtain ⟨q, hq⟩ := hb
      exact ⟨p ++ q, fun x => by
        rw [val_append, hp, hq]
        exact (map_add (evalAt x) a b).symm⟩
  | mul_X a v ha =>
      obtain ⟨p, hp⟩ := ha
      exact ⟨p.map fun t => (t.1, (v.1, v.2.val) :: t.2), fun x => by
        rw [val_mul_factor, hp]
        exact (map_mul (evalAt x) a (X v)).symm⟩

private theorem list_witness {n : ℕ} (p : P) (x : Vec n) (hx : val p x = 0) :
    ∃ (s : Fin n → P) (y : Vec n),
      (fun j => val (s j) y) = 0 ∧
        IsUnit (fderiv ℝ (fun z (j : Fin n) => val (s j) z) y) ∧ val p y = 0 := by
  classical
  obtain ⟨g, y, hzero, hunit, hp⟩ :=
    polynomial_witness (fromList n p) x (by simpa only [eval_fromList] using hx)
  choose s hs using fun j => exists_list_eval (g j)
  have hsys : (fun (z : Vec n) (j : Fin n) => val (s j) z) = system g := by
    funext z j
    exact hs j z
  exact ⟨s, y, congrFun hsys y ▸ hzero, hsys ▸ hunit, by simpa only [eval_fromList] using hp⟩

private theorem packList (p : P) (l : List P) {n : ℕ} (hlen : l.length = n)
    (s : Fin n → P) (hs : ∀ j, l.get j = s (Fin.cast hlen j))
    (h : ∃ y : Vec n, (fun j => val (s j) y) = 0 ∧
        IsUnit (fderiv ℝ (fun z (j : Fin n) => val (s j) z) y) ∧ val p y = 0) :
    ∃ y : Vec l.length, (fun j => val (l.get j) y) = 0 ∧
        IsUnit (fderiv ℝ (fun z (j : Fin l.length) => val (l.get j) z) y) ∧ val p y = 0 := by
  subst n
  simpa only [hs, Fin.cast_refl, id_eq] using h

end TarskiRegularZero

open TarskiRegularZero

theorem OMA.solution : OMA.R_TarskiExponentialFunctionProblem_isDecidable_completeTheory_realExp_of_realSchanuelConjecture_R2.H2 := by
  rintro p ⟨n, x, hx⟩
  obtain ⟨s, hs⟩ := list_witness p x hx
  exact ⟨List.ofFn s, packList p _ List.length_ofFn s (List.get_ofFn s) hs⟩
