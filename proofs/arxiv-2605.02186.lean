import OMAStatements.S_arxiv_2605_02186

namespace OMA.S_arxiv_2605_02186.Counterexample

open MeasureTheory ContinuousLinearMap
open scoped ENNReal ComplexConjugate Matrix

noncomputable section

abbrev Seq (I : Type) := lp (fun _ : I => ℂ) 2
abbrev Op (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] := E →L[ℂ] E

/- Relabeling an orthonormal family gives an isometry of sequence spaces. -/
private def axis {I : Type} [DecidableEq I] (i : I) : ℂ →ₗᵢ[ℂ] Seq I where
  __ := (lp.singleContinuousLinearMap ℂ (fun _ : I => ℂ) 2 i).toLinearMap
  norm_map' := fun a => lp.norm_single (E := fun _ : I => ℂ) (p := 2) (by norm_num) i a

private theorem axes {I J : Type} [DecidableEq J] (f : I ↪ J) :
    OrthogonalFamily ℂ (fun _ : I => ℂ) (fun i => axis (f i)) := by
  intro i j hij a b
  change inner ℂ (lp.single 2 (f i) a : Seq J) (lp.single 2 (f j) b) = 0
  simp [lp.inner_single_left, Pi.single_eq_of_ne (f.injective.ne hij)]

private def push {I J : Type} [DecidableEq J] (f : I ↪ J) : Seq I →ₗᵢ[ℂ] Seq J :=
  (axes f).linearIsometry

private theorem push_single {I J : Type} [DecidableEq I] [DecidableEq J] (f : I ↪ J)
    (i : I) (a : ℂ) : push f (lp.single 2 i a) = lp.single 2 (f i) a := by
  exact (axes f).linearIsometry_apply_single a

private theorem pull_apply {I J : Type} [DecidableEq I] [DecidableEq J]
    (f : I ↪ J) (v : Seq J) (i : I) :
    ((push f).toContinuousLinearMap.adjoint v) i = v (f i) := by
  have h := adjoint_inner_right (push f).toContinuousLinearMap (lp.single 2 i 1) v
  simpa [push_single, lp.inner_single_left] using h

private theorem eq_on_modes {I : Type} [DecidableEq I] {F : Type} [NormedAddCommGroup F]
    [NormedSpace ℂ F] {A B : Seq I →L[ℂ] F}
    (h : ∀ (i : I) (a : ℂ), A (lp.single 2 i a) = B (lp.single 2 i a)) : A = B := by
  apply lp.ext_continuousLinearMap (by norm_num)
  intro i
  exact ContinuousLinearMap.ext (h i)

private def stepN : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
private def stepZ : ℤ ↪ ℤ := ⟨fun z => z + 1, fun _ _ h => add_right_cancel h⟩
private def incl : ℕ ↪ ℤ := ⟨Nat.cast, Nat.cast_injective⟩

private abbrev S := (push stepN).toContinuousLinearMap
private abbrev U := (push stepZ).toContinuousLinearMap
private abbrev J := (push incl).toContinuousLinearMap

private theorem adj_after_push {I K : Type} [DecidableEq K] (f : I ↪ K) (x : Seq I) :
    (push f).toContinuousLinearMap.adjoint (push f x) = x :=
  DFunLike.congr_fun (push f).adjoint_comp_self x

private theorem shift_compat (x : Seq ℕ) : U (J x) = J (S x) := by
  have h : U.comp J = J.comp S := by
    apply eq_on_modes
    intro i a
    simp only [comp_apply, LinearIsometry.coe_toContinuousLinearMap, push_single]
    rfl
  exact DFunLike.congr_fun h x

private theorem unitary_shift (x : Seq ℤ) : U (U.adjoint x) = x := by
  have h : U.comp U.adjoint = 1 := by
    apply eq_on_modes
    intro i a
    have hi : stepZ (i - 1) = i := by change i - 1 + 1 = i; omega
    rw [← hi, ← push_single stepZ]
    exact congrArg (push stepZ) (adj_after_push stepZ _)
  exact DFunLike.congr_fun h x

abbrev PairSpace (E : Type) := PiLp 2 (fun _ : Fin 2 => E)

section Blocks
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

private def blocks (A : Fin 2 → (E →L[ℂ] F)) : PairSpace E →L[ℂ] PairSpace F :=
  (PiLp.continuousLinearEquiv 2 ℂ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => (A i).comp (PiLp.proj 2 _ i))

omit [CompleteSpace E] [CompleteSpace F] in
private theorem blocks_apply (A : Fin 2 → (E →L[ℂ] F)) (x : PairSpace E) (i : Fin 2) :
    blocks A x i = A i (x i) := rfl

private theorem adj_blocks (A : Fin 2 → (E →L[ℂ] F)) :
    (blocks A).adjoint = blocks (fun i => (A i).adjoint) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [adjoint_inner_right]
  simp only [PiLp.inner_apply, blocks_apply, adjoint_inner_right]

end Blocks

private abbrev A : Op (Seq ℕ) := S + S.adjoint
private abbrev B : Op (Seq ℤ) := (J.comp A).comp J.adjoint
private def T : Op (Hardy 2) := blocks ![A, S]
private def N : Op (PairSpace (Seq ℤ)) := blocks ![B, U]

private theorem adj_A : A.adjoint = A := by simp [A, add_comm]
private theorem adj_B : B.adjoint = B := by
  simp only [B, adjoint_comp, adjoint_adjoint, adj_A, comp_assoc]

private theorem normal_N : IsStarNormal N := by
  constructor
  change N.adjoint * N = N * N.adjoint
  apply ContinuousLinearMap.ext
  intro x
  apply PiLp.ext
  intro i
  fin_cases i <;>
    simp [N, adj_blocks, blocks_apply, mul_apply_eq_comp, adj_after_push, unitary_shift]
  abel

private def inclusion : Hardy 2 →ₗᵢ[ℂ] PairSpace (Seq ℤ) :=
  (blocks (fun _ => J)).toLinearMap.isometryOfInner (by
    intro x y
    simp only [coe_coe, PiLp.inner_apply, blocks_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometry.inner_map_map])

private theorem subnormal_T : Subnormal T := by
  refine ⟨PairSpace (Seq ℤ), inferInstance, inferInstance, inferInstance, inclusion, N, normal_N, ?_⟩
  intro x
  change N (blocks (fun _ => J) x) = blocks (fun _ => J) (T x)
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [N, T, blocks_apply, B, adj_after_push]
  exact shift_compat _

private theorem nonnormal_T : ¬IsStarNormal T := by
  intro h
  let x : Hardy 2 := PiLp.single 2 1 (lp.single 2 0 1)
  have eq := congrArg (fun (M : Op (Hardy 2)) => M x 1 0) h.star_comm_self.eq
  have hzero : S.adjoint (lp.single 2 0 1) = 0 := by
    apply lp.ext
    funext i
    simp [pull_apply, stepN]
  change (T.adjoint (T x)) 1 0 = (T (T.adjoint x)) 1 0 at eq
  simp [T, adj_blocks, blocks_apply, x, adj_after_push, hzero] at eq

private def phi : Symbol 2 := fun x =>
  !![fourier 1 x + fourier (-1) x, 0; 0, fourier 1 x]

private def P : Mat 2 := !![0, 0; 0, 1]

private theorem proj_sq : P * P = P := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]

private theorem proj_star : Pᴴ = P := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P, Matrix.conjTranspose_apply]

private def Q : Symbol 2 := fun x =>
  ((1 : Mat 2) * potapovFactor 0 P x) * potapovFactor 0 P x

private theorem bp_Q : FiniteBP Q :=
  ((FiniteBP.unitary (1 : Mat 2) (one_mem _)).append 0 (by norm_num) P proj_sq proj_star).append
    0 (by norm_num) P proj_sq proj_star

private theorem factor_diag (x : Torus) :
    potapovFactor 0 P x = !![1, 0; 0, fourier 1 x] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [potapovFactor, P]

private theorem symbol_identity (x : Torus) : phi x = Q x * (phi x)ᴴ := by
  have h : fourier 1 x * conj (fourier 1 x) = 1 := by
    rw [← fourier_neg, ← fourier_add]
    norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Q, factor_diag, phi, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      -fourier_apply, fourier_neg, mul_assoc, h, add_comm]

private theorem bounded_phi : BoundedSymbol phi := by
  intro i j
  apply Continuous.memLp_top_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _) _
  fin_cases i <;> fin_cases j <;> simp only [phi] <;> fun_prop

private theorem coeff_sum (k : ℤ) :
    fourierCoeff (fun x : Torus => fourier 1 x + fourier (-1) x) k =
      Pi.single (M := fun _ : ℤ => ℂ) 1 1 k + Pi.single (M := fun _ : ℤ => ℂ) (-1) 1 k := by
  have h (m : ℤ) : Integrable (fourier (T := (1 : ℝ)) m) AddCircle.haarAddCircle :=
    (fourier m).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change fourierCoeff ((⇑(fourier (T := (1 : ℝ)) 1) : Torus → ℂ) + ⇑(fourier (-1))) k = _
  rw [fourierCoeff.add (h 1) (h (-1)), Pi.add_apply, fourierCoeff_fourier, fourierCoeff_fourier]

private theorem coeff_zero (k : ℤ) : fourierCoeff (fun _ : Torus => (0 : ℂ)) k = 0 := by
  simp [fourierCoeff]

private theorem nonanalytic_phi : ¬AnalyticSymbol phi := by
  intro h
  have bad := h 0 0 (-1) (by decide)
  change fourierCoeff (fun x : Torus => fourier 1 x + fourier (-1) x) (-1) = 0 at bad
  simp [coeff_sum, -fourier_apply] at bad

private theorem toeplitz_phi : IsToeplitz phi T := by
  intro i j r s
  have plus : (r : ℤ) - s = 1 ↔ r = s + 1 := by omega
  have minus : (r : ℤ) - s = -1 ↔ r + 1 = s := by omega
  fin_cases i <;> fin_cases j <;>
    simp [T, blocks_apply, phi, -fourier_apply, push_single, pull_apply,
      coeff_sum, coeff_zero, fourierCoeff_fourier, Pi.single_apply, stepN, plus, minus]

end

end OMA.S_arxiv_2605_02186.Counterexample

open OMA.S_arxiv_2605_02186.Counterexample in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2605_02186.main) := by
  intro h
  exact (h 2 phi Q T bounded_phi bp_Q (Filter.Eventually.of_forall symbol_identity)
    toeplitz_phi subnormal_T).elim nonnormal_T nonanalytic_phi
