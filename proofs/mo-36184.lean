import OMAStatements.S_mo_36184

open Matrix WithLp
open scoped BigOperators InnerProduct ENNReal

private abbrev E := EuclideanSpace ℂ (Fin 3)
private noncomputable abbrev H := lp (fun _ : ℕ => E) 2
private abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ
private noncomputable abbrev act := Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℂ)
private noncomputable def arrow (u v w d : ℂ) : Mat := !![0,u,v;w,0,0;d,0,0]
private noncomputable def t (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹
private noncomputable def s (n : ℕ) : ℝ := Real.sqrt (1-(t n)^2)
private theorem t_bounds (n : ℕ) : 0 ≤ t n ∧ t n ≤ 1 := by
  constructor
  · unfold t; positivity
  · unfold t; apply inv_le_one_of_one_le₀; linarith [Nat.cast_nonneg (α := ℝ) n]
private theorem ss (n : ℕ) : (s n)^2 = 1-(t n)^2 := by
  apply Real.sq_sqrt
  nlinarith [(t_bounds n).1,(t_bounds n).2,mul_nonneg (t_bounds n).1 (sub_nonneg.mpr (t_bounds n).2)]
private theorem s_bounds (n : ℕ) : 0 ≤ s n ∧ s n ≤ 1 := by
  exact ⟨Real.sqrt_nonneg _,by nlinarith [ss n,sq_nonneg (t n)]⟩
private noncomputable def mA : Mat := arrow 1 0 1 0
private noncomputable def mB (n : ℕ) : Mat :=
  arrow (-Complex.I * (t n)) (s n) (Complex.I * (t n)) (s n)

private theorem boundB : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖act (mB n)‖ ≤ C := by
  let F := arrow (-Complex.I) 0 Complex.I 0
  let G := arrow 0 1 0 1
  refine ⟨‖act F‖+‖act G‖,by positivity,?_⟩
  intro n
  have he : mB n = (t n : ℂ) • F + (s n : ℂ) • G := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mB,arrow,F,G,smul_eq_mul] <;> ring
  rw [he,map_add,map_smul,map_smul]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (t_bounds n).1, Real.norm_of_nonneg (s_bounds n).1]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (t_bounds n).2)
    (mul_le_of_le_one_left (norm_nonneg _) (s_bounds n).2)

private noncomputable def liftBlocks (F : ℕ → Mat) (C : ℝ) (hC : 0 ≤ C)
    (hb : ∀ n, ‖act (F n)‖ ≤ C) : H →L[ℂ] H := by
  have h (x : H) (n : ℕ) : ‖act (F n) (x n)‖ ≤ ‖(C • x) n‖ := by
    change _ ≤ ‖C • (x n)‖
    rw [norm_smul,Real.norm_of_nonneg hC]
    exact ((act (F n)).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hb n) (norm_nonneg _))
  let L : H →ₗ[ℂ] H :=
    { toFun := fun x => ⟨fun n => act (F n) (x n), (lp.memℓp (C • x)).mono' (h x)⟩
      map_add' := fun x y => by apply Subtype.ext; funext n; exact map_add _ _ _
      map_smul' := fun c x => by apply Subtype.ext; funext n; exact (act (F n)).map_smul c (x n) }
  apply L.mkContinuous C
  intro x
  exact (lp.norm_mono (by norm_num : (2:ℝ≥0∞) ≠ 0) (x := L x) (y := C • x) (h x)).trans_eq
    (by rw [norm_smul,Real.norm_of_nonneg hC])

private noncomputable def A := liftBlocks (fun _ => mA) ‖act mA‖ (norm_nonneg _) (fun _ => le_rfl)
private noncomputable def B := liftBlocks mB boundB.choose boundB.choose_spec.1 boundB.choose_spec.2

private theorem symBlocks (F : ℕ → Mat) (T : H →L[ℂ] H)
    (hT : ∀ (x : H) n, (T x) n = act (F n) (x n))
    (hs : ∀ n, (F n).IsHermitian) : IsSelfAdjoint T := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
  intro x y
  change inner ℂ (T x) y = inner ℂ x (T y)
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr
  intro n
  rw [hT,hT]
  exact (Matrix.isSymmetric_toEuclideanLin_iff.mpr (hs n)) _ _

private theorem selfA : IsSelfAdjoint A := by
  apply symBlocks (fun _ => mA) _ (fun _ _ => rfl)
  intro n
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mA,arrow,Matrix.conjTranspose_apply]

private theorem selfB : IsSelfAdjoint B := by
  apply symBlocks mB _ (fun _ _ => rfl)
  intro n
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mB,arrow,Matrix.conjTranspose_apply]

private noncomputable def pencil (x y : ℂ) (n : ℕ) :=
  arrow (x-y*Complex.I*(t n)) (y*(s n)) (x+y*Complex.I*(t n)) (y*(s n))

private theorem atPencil (x y : ℂ) (v : H) (n : ℕ) :
    ((x • A + y • B) v) n = act (pencil x y n) (v n) := by
  have he : pencil x y n = x • mA + y • mB n := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pencil,mA,mB,arrow,smul_eq_mul] <;> ring
  rw [he,map_add,map_smul,map_smul]
  rfl

private theorem cubeArrow (u v w d : ℂ) :
    (arrow u v w d)^3 = (u*w+v*d) • arrow u v w d := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [pow_succ, Matrix.mul_apply,Fin.sum_univ_succ,arrow,smul_eq_mul] <;> ring

private theorem cubic (x y : ℂ) : (x • A + y • B)^3 = (x^2+y^2) • (x • A + y • B) := by
  ext1 v
  apply Subtype.ext
  funext n
  let L := x • A + y • B
  change (L (L (L v))) n = (x^2+y^2) • (L v) n
  simp only [L,atPencil]
  have hm : (pencil x y n)^3 = (x^2+y^2) • (pencil x y n) := by
    unfold pencil
    rw [cubeArrow]
    congr 1
    have hs : (s n : ℂ)^2 = 1 - (t n : ℂ)^2 := by exact_mod_cast ss n
    linear_combination y^2 * hs - (y*(t n))^2 * Complex.I_sq
  have ha := congrArg (fun m : Mat => act m (v n)) hm
  simpa [pow_succ,ContinuousLinearMap.mul_apply] using ha

private theorem rootOfRel {T : H →L[ℂ] H} {z : ℂ} (hz : z ∈ spectrum ℂ T)
    {p : Polynomial ℂ} (hp : p.aeval T = 0) : p.eval z = 0 := by
  have hi := spectrum.subset_polynomial_aeval T p ⟨z,hz,rfl⟩
  rw [hp,spectrum.mem_iff,sub_zero] at hi
  by_contra hh
  exact hi ((isUnit_iff_ne_zero.mpr hh).map (algebraMap ℂ _))

private theorem blockEigen (T : H →L[ℂ] H) (F : ℕ → Mat) (ht : ∀ (x:H) n, (T x) n = act (F n) (x n))
    (j : ℕ) (z : ℂ) (v : E) (hv : v ≠ 0) (he : act (F j) v = z • v) : z ∈ spectrum ℂ T := by
  rw [ContinuousLinearMap.spectrum_eq]
  apply Module.End.HasEigenvalue.mem_spectrum
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := lp.single 2 j v)
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,?_⟩
  · apply Subtype.ext
    funext n
    change (T (lp.single 2 j v)) n = z • (lp.single 2 j v : H) n
    rw [ht]
    by_cases h : n = j
    · subst n; simpa [lp.coeFn_single] using he
    · simp [lp.coeFn_single,Pi.single_eq_of_ne h]
  · intro hz
    apply hv
    simpa [lp.coeFn_single] using congrArg (fun k : H => k j) hz

private theorem spectral (x y z : ℂ) :
    z ∈ spectrum ℂ (x • A + y • B) ↔ z * (z^2-x^2-y^2) = 0 := by
  constructor
  · intro hz
    let p : Polynomial ℂ := Polynomial.X^3 - Polynomial.C (x^2+y^2) * Polynomial.X
    have hp : p.aeval (x • A + y • B) = 0 := by
      simp only [p,map_sub,map_mul,map_pow,Polynomial.aeval_X,Polynomial.aeval_C,cubic,Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,sub_self]
    have he := rootOfRel hz hp
    simp [p] at he
    linear_combination he
  · intro hz
    have hn : t 0 = 1 := by norm_num [t]
    have hs : s 0 = 0 := by simp [s,hn]
    by_cases hz₀ : z = 0
    · subst z
      let v : E := toLp 2 ![0,0,1]
      apply blockEigen _ _ (atPencil x y) 0 0 v
      · intro h; exact (one_ne_zero : (1:ℂ) ≠ 0) (congrArg (fun u : E => u 2) h)
      · ext k
        fin_cases k <;> norm_num [v,pencil,hn,hs,arrow,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
    · have h := (mul_eq_zero.mp hz).resolve_left hz₀
      let v : E := toLp 2 ![x-y*Complex.I,z,0]
      apply blockEigen _ _ (atPencil x y) 0 z v
      · intro he; exact hz₀ (congrArg (fun u : E => u 1) he)
      · ext k
        fin_cases k <;> norm_num [v,pencil,hn,hs,arrow,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,smul_eq_mul] <;>
          first | ring1 | linear_combination -h - y^2*Complex.I_sq

private theorem productSpec (n : ℕ) : Complex.I*(t n) ∈ spectrum ℂ (A*B) := by
  let v : E := toLp 2 ![1,0,0]
  have ha (x : H) (j : ℕ) : ((A*B) x) j = act (mA*mB j) (x j) := by
    rw [map_mul]; rfl
  apply blockEigen _ _ ha n _ v
  · intro h; exact (one_ne_zero : (1:ℂ) ≠ 0) (congrArg (fun u : E => u 0) h)
  · ext k
    fin_cases k <;> norm_num [v,mA,mB,arrow,Matrix.mul_apply,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,smul_eq_mul]

theorem OMA.solution : type_of% @OMA.S_mo_36184.main := by
  classical
  refine ⟨H,inferInstance,inferInstance,inferInstance,A,B,selfA,selfB,spectral,?_⟩
  let D := Algebra.adjoin ℂ ({A,B} : Set (H →L[ℂ] H))
  intro hfin
  have hA : A ∈ D := Algebra.subset_adjoin (by simp)
  have hB : B ∈ D := Algebra.subset_adjoin (by simp)
  let ab : D := ⟨A*B,D.mul_mem hA hB⟩
  obtain ⟨p,hp,he⟩ := (IsAlgebraic.of_finite (R := ℂ) ab).algHom D.val
  have hroot (n : ℕ) : Complex.I*(t n) ∈ p.roots.toFinset := by
    apply Multiset.mem_toFinset.mpr
    exact (Polynomial.mem_roots hp).mpr (rootOfRel (productSpec n) he)
  have hinj : Function.Injective (fun n : ℕ => Complex.I*(t n : ℂ)) := by
    intro i j he
    have hh := mul_left_cancel₀ Complex.I_ne_zero he
    have hr : t i = t j := Complex.ofReal_injective hh
    simpa [t] using hr
  exact (Set.infinite_range_of_injective hinj) (p.roots.toFinset.finite_toSet.subset
    (by rintro _ ⟨n,rfl⟩; exact hroot n))

