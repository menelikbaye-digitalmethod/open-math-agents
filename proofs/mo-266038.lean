import OMAStatements.S_mo_266038

open scoped BigOperators NNReal Matrix.Norms.Operator
open Matrix NormedSpace MeasureTheory ProbabilityTheory

open OMA.S_mo_266038

variable {I : Type} [Fintype I] [DecidableEq I]

private theorem clock_data (k : Matrix I I ℝ) (Λ : ℝ) (hΛ : 0 < Λ)
    (hK : ∀ i j, i ≠ j → 0 ≤ k i j) (hL : ∀ i, exitRate k i ≤ Λ) :
    (∀ i j, 0 ≤ clockTransition k Λ i j) ∧
    (∀ i, ∑ j, clockTransition k Λ i j = 1) := by
  constructor
  · intro i j
    by_cases h : i = j
    · rw [clockTransition, if_pos h]
      exact sub_nonneg.mpr ((div_le_one hΛ).mpr (hL i))
    · simp [clockTransition,h, div_nonneg (hK i j h) hΛ.le]
  · intro i
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ _)]
    have H : (∑ j ∈ Finset.univ.erase i, clockTransition k Λ i j) = exitRate k i / Λ := by
      unfold exitRate
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j hj
      simp [clockTransition, (Finset.mem_erase.mp hj).1.symm]
    rw [H]
    simp [clockTransition]

private theorem split_paths (n : ℕ) (f : (Fin (n+1) → I) → ℝ) :
    (∑ s : Fin (n+1) → I, f s) = ∑ j : I, ∑ s : Fin n → I, f (Fin.cons j s) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) ↦ I)
  calc
    _ = ∑ x : I × (Fin n → I), f (Fin.cons x.1 x.2) :=
      (Fintype.sum_equiv e (fun x ↦ f (Fin.cons x.1 x.2)) f (by intro x; rfl)).symm
    _ = _ := Fintype.sum_prod_type _

private theorem path_mass (P : Matrix I I ℝ) (hP : ∀ i, ∑ j, P i j = 1)
    (n : ℕ) (i : I) : (∑ s : Fin n → I, pathProbability P n i s) = 1 := by
  induction n generalizing i with
  | zero => simp [pathProbability]
  | succ n ih =>
    rw [split_paths]
    simp_rw [pathProbability, Fin.cons_zero, Fin.tail_cons, ← Finset.mul_sum, ih, mul_one]
    exact hP i

private theorem step_power (P : Matrix I I ℝ) (w : I → I → ℝ) (lam : ℝ)
    (f : I → ℝ) (n : ℕ) : stepExpectation P w lam f n = (tiltedStep P w lam)^n *ᵥ f := by
  induction n with
  | zero =>
    funext i
    simp [stepExpectation, pathProbability, pathAction, terminal]
  | succ n ih =>
    funext i
    rw [pow_succ', ← Matrix.mulVec_mulVec, ← ih]
    unfold stepExpectation
    rw [split_paths]
    unfold Matrix.mulVec dotProduct
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    simp only [pathProbability, pathAction, terminal, Fin.cons_zero, Fin.tail_cons,
      tiltedStep, mul_add, Real.exp_add]
    ring

private theorem generator_transition (k : Matrix I I ℝ) (w : I → I → ℝ)
    (lam Λ : ℝ) (hΛ : Λ ≠ 0) :
    tiltedGenerator k w lam = Λ • (tiltedStep (clockTransition k Λ) w lam - 1) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp [tiltedGenerator, tiltedStep, clockTransition, action]
    field_simp <;> ring
  · simp [tiltedGenerator, tiltedStep, clockTransition, action, Matrix.one_apply, h]
    field_simp <;> ring

private noncomputable def post (f : I → ℝ) : Matrix I I ℝ →L[ℝ] (I → ℝ) :=
  (show Matrix I I ℝ →ₗ[ℝ] (I → ℝ) from
    { toFun := fun X ↦ X *ᵥ f
      map_add' := fun X Y ↦ Matrix.add_mulVec X Y f
      map_smul' := fun c X ↦ Matrix.smul_mulVec c X f }).toContinuousLinearMap

private theorem post_apply (f : I → ℝ) (X : Matrix I I ℝ) : post f X = X *ᵥ f := rfl

private theorem power_poisson (M : Matrix I I ℝ) (f : I → ℝ) (r : ℝ≥0) :
    Integrable (fun n : ℕ ↦ M^n *ᵥ f) (poissonMeasure r) ∧
    (∫ n : ℕ, M^n *ᵥ f ∂(poissonMeasure r)) =
      (Real.exp (-(r:ℝ))) • (exp ((r:ℝ) • M) *ᵥ f) := by
  let a := Real.exp (-(r:ℝ))
  let X := (r:ℝ) • M
  let L := post f
  let terms (n : ℕ) := ((n.factorial:ℝ)⁻¹) • (X^n)
  have he (n : ℕ) :
      (a * (r:ℝ)^n / (n.factorial:ℝ)) • (M^n *ᵥ f) = L (a • terms n) := by
    simp only [L, post_apply, terms, X, smul_pow, smul_smul, Matrix.smul_mulVec]
    congr 1
    ring
  have hn : Summable (fun n ↦ ‖terms n‖) := norm_expSeries_summable' (𝕂 := ℝ) X
  obtain ⟨C,hC,hLC⟩ := L.bound
  have hz : Summable (fun n ↦ ‖a‖ * C * ‖terms n‖) := hn.mul_left _
  constructor
  · apply integrable_poissonMeasure_iff.mpr
    apply Summable.of_nonneg_of_le (fun n ↦ by positivity) _ hz
    intro n
    calc
      _ = ‖L (a • terms n)‖ := by rw [← he,norm_smul, Real.norm_of_nonneg (by positivity)]
      _ ≤ C * ‖a • terms n‖ := hLC _
      _ = _ := by rw [norm_smul]; ring
  · rw [integral_poissonMeasure]
    have hsum : HasSum terms (exp X) := by
      rw [exp_eq_tsum ℝ]
      exact hn.of_norm.hasSum
    have H := (hsum.const_smul a).map L L.continuous
    change HasSum (fun n ↦ L (a • terms n)) (L (a • exp X)) at H
    simp_rw [← he] at H
    exact H.tsum_eq.trans (Matrix.smul_mulVec _ _ _)

private theorem exp_scalar (c : ℝ) :
    exp (c • (1 : Matrix I I ℝ)) = Real.exp c • (1 : Matrix I I ℝ) := by
  rw [← Algebra.algebraMap_eq_smul_one, ← Algebra.algebraMap_eq_smul_one, Real.exp_eq_exp_ℝ]
  exact (map_exp (algebraMap ℝ (Matrix I I ℝ)) (continuous_algebraMap _ _) c).symm

private theorem poisson_time (k : Matrix I I ℝ) (w : I → I → ℝ) (lam : ℝ)
    (Λ : ℝ≥0) (hΛ : 0 < Λ) (f : I → ℝ) (t : ℝ≥0) :
    Integrable (stepExpectation (clockTransition k Λ) w lam f) (poissonMeasure (Λ*t)) ∧
    pathExpectation (clockTransition k Λ) w lam f (Λ*t) =
      exp ((t : ℝ) • tiltedGenerator k w lam) *ᵥ f := by
  let M := tiltedStep (clockTransition k Λ) w lam
  let r : ℝ≥0 := Λ*t
  have H := power_poisson M f r
  have hseq : stepExpectation (clockTransition k Λ) w lam f = fun n ↦ M^n *ᵥ f :=
    funext (step_power _ _ _ _)
  have hG := generator_transition k w lam Λ (by exact_mod_cast hΛ.ne')
  have e : (t : ℝ) • tiltedGenerator k w lam = (-(r:ℝ)) • (1:Matrix I I ℝ) + (r:ℝ) • M := by
    rw [hG, smul_smul, smul_sub]
    change ((t:ℝ) * (Λ:ℝ)) • M - ((t:ℝ) * (Λ:ℝ)) • (1:Matrix I I ℝ) = _
    push_cast [r]
    rw [mul_comm (t:ℝ) (Λ:ℝ), neg_smul]
    abel
  have hComm : Commute ((-(r:ℝ)) • (1:Matrix I I ℝ)) ((r:ℝ) • M) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact Algebra.commutes _ _
  refine ⟨?_,?_⟩
  · rw [hseq]
    exact H.1
  · rw [pathExpectation, hseq, H.2, e, Matrix.exp_add_of_commute _ _ hComm, exp_scalar]
    simp [Matrix.smul_mulVec]

private theorem derivative (G : Matrix I I ℝ) (f : I → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ exp (s • G) *ᵥ f) (G *ᵥ (exp (t • G) *ᵥ f)) t := by
  have H := (post f).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' G t)
  have H' : HasDerivAt (fun s : ℝ ↦ exp (s • G) *ᵥ f) ((G * exp (t • G)) *ᵥ f) t := H
  rwa [← Matrix.mulVec_mulVec] at H'

private theorem generator_row (k : Matrix I I ℝ) (w : I → I → ℝ) (lam : ℝ)
    (g : I → ℝ) (i : I) :
    (tiltedGenerator k w lam *ᵥ g) i =
      ∑ j ∈ Finset.univ.erase i,
        (k i j * Real.exp (-lam*w i j) * g j - k i j * g i) := by
  unfold Matrix.mulVec dotProduct
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ _), Finset.sum_sub_distrib,
    ← Finset.sum_mul]
  have H : (∑ j ∈ Finset.univ.erase i, tiltedGenerator k w lam i j * g j) =
      ∑ j ∈ Finset.univ.erase i, k i j * Real.exp (-lam*w i j) * g j := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [tiltedGenerator, if_neg (Finset.mem_erase.mp hj).1.symm]
  rw [H]
  simp [tiltedGenerator, exitRate, sub_eq_add_neg]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_266038.main := by
  intro I _ _ k w lam Λ hK hΛ hL
  have hΛ' : (0:ℝ) < Λ := by exact_mod_cast hΛ
  obtain ⟨hP,hSum⟩ := clock_data k Λ hΛ' hK hL
  refine ⟨hP,hSum,path_mass _ hSum,step_power _ _ _,poisson_time k w lam Λ hΛ,
    derivative _,generator_row k w lam,?_⟩
  intro f
  simpa using (poisson_time k w lam Λ hΛ f 0).2
