import OMAStatements.S_mo_8558

open PowerSeries OMA.S_mo_8558
private abbrev PS := PowerSeries ℝ

private theorem scaleCoeff (f : PS) (n k : ℕ) :
    coeff n ((k : PS)*f) = (k:ℝ)*coeff n f := by
  rw [← map_natCast (C : ℝ →+* PS), coeff_C_mul]

private theorem diffCoeff (f : PS) (n k : ℕ) :
    coeff (n+1) (f^k) * (n+1 : ℝ) =
      (k:ℝ)*coeff n (f^(k-1)*derivative ℝ f) := by
  rw [← coeff_derivative, derivative_pow, mul_assoc, scaleCoeff]

private theorem lagrange (M φ : PS) (e : M = subst (X*M) φ) (n : ℕ) (f : PS) :
    (n+1 : ℝ)*coeff (n+1) (subst (X*M) f) = coeff n (derivative ℝ f*φ^(n+1)) := by
  classical
  have hs : HasSubst (X*M) := .of_constantCoeff_zero' (by simp)
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    have mono (k : ℕ) (hk : k ≤ n) :
        (n+1 : ℝ)*coeff (n+1) ((X*M)^(k+1)) =
          (k+1 : ℝ)*coeff (n-k) (φ^(n+1)) := by
      rw [mul_pow, coeff_X_pow_mul', if_pos (by omega)]
      rw [show n+1-(k+1) = n-k by omega]
      by_cases he : n=k
      · subst n
        simp only [Nat.sub_self,coeff_zero_eq_constantCoeff_apply,map_pow]
        have c : M.constantCoeff = φ.constantCoeff := by
          have h0 := congrArg (coeff 0) e
          rw [coeff_subst' hs,finsum_eq_single (a:=0)] at h0
          · simpa [smul_eq_mul] using h0
          · intro i hi
            simp [mul_pow,coeff_X_pow_mul',hi,smul_eq_mul]
        rw [c]
      · obtain ⟨r, hr⟩ : ∃ r : ℕ, n-k=r+1 := ⟨n-k-1, by omega⟩
        have hn : n=k+r+1 := by omega
        have L := ih r (by omega) (φ^(k+1))
        rw [subst_pow hs, ← e, derivative_pow] at L
        have prodId : (((k+1 : ℕ):PS)*φ^(k+1-1)*derivative ℝ φ)*φ^(r+1) =
            ((k+1:ℕ):PS)*(φ^n*derivative ℝ φ) := by
          rw [show k+1-1=k by omega, show n=k+(r+1) by omega,pow_add]
          ring
        rw [prodId,scaleCoeff] at L
        have R := diffCoeff φ r (n+1)
        simp only [Nat.add_sub_cancel] at R
        rw [hr]
        push_cast at L R ⊢
        apply mul_left_cancel₀ (show (r:ℝ)+1 ≠ 0 by positivity)
        linear_combination ((n:ℝ)+1)*L - ((k:ℝ)+1)*R
    rw [coeff_subst' hs]
    rw [finsum_eq_sum_of_support_subset (fun d : ℕ => coeff d f • coeff (n+1) ((X*M)^d)) (s:=Finset.range (n+2)) (by
      intro i hi
      contrapose! hi
      have hh : n+2 ≤ i := by simpa using hi
      simp [Function.mem_support,mul_pow,coeff_X_pow_mul',show ¬i ≤ n+1 by omega])]
    rw [Finset.sum_range_succ' _ (n+1)]
    simp only [pow_zero,coeff_one, Nat.succ_ne_zero, if_false, smul_zero,add_zero,
      smul_eq_mul,mul_zero,Finset.mul_sum,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply Finset.sum_congr rfl
    intro k hk
    have H := mono k (by simpa using Finset.mem_range.mp hk)
    rw [coeff_derivative]
    linear_combination coeff (k+1) f * H

private noncomputable def geom : PS := mk 1

private noncomputable def phi (a : ℝ) : PS := C a*X*geom^2 + geom

private theorem phi_zero (a : ℝ) : constantCoeff (phi a) = 1 := by
  simp [phi,geom]

private theorem phiIdentity (a : ℝ) : phi a*(1-X)^2 = 1-X+C a*X := by
  have E : geom*(1-X)=1 := mk_one_mul_one_sub_eq_one ℝ
  calc
    _ = C a*X*(geom*(1-X))^2 + (geom*(1-X))*(1-X) := by unfold phi; ring
    _ = _ := by rw [E]; ring

private theorem fixed (M : PS) (a : ℝ) :
    M*(1-X*M)^2=1-X*M+C a*(X*M) ↔ M = subst (X*M) (phi a) := by
  have hs : HasSubst (X*M) := .of_constantCoeff_zero' (by simp)
  let S : PS →ₐ[ℝ] PS := substAlgHom hs
  have SX : S X = X*M := by simpa only [S,coe_substAlgHom] using (subst_X (R:=ℝ) hs)
  have SC : S (C a) = C a := by simpa only [C_eq_algebraMap] using S.commutes a
  have E := congrArg S (phiIdentity a)
  simp only [map_mul,map_add,map_sub,map_one,map_pow,SX,SC] at E
  have nz : 1-X*M ≠ 0 := by
    intro h
    have := congrArg (constantCoeff (R:=ℝ)) h
    simpa using this
  rw [← coe_substAlgHom hs]
  change _ ↔ M = S (phi a)
  rw [← E, mul_left_inj' (pow_ne_zero 2 nz)]

private theorem existsFixed (a : ℝ) : ∃ M : PS, M = subst (X*M) (phi a) := by
  let P : PS := X*(phi a)⁻¹
  have h0 : P.constantCoeff = 0 := by simp [P]
  have h1 : P.coeff 1 = 1 := by
    rw [show P=X^1*(phi a)⁻¹ by simp [P],coeff_X_pow_mul']
    simp [phi_zero]
  have hu : IsUnit (P.coeff 1) := h1 ▸ isUnit_one
  let H := substInvOfIsUnit P hu
  have hs : HasSubst H := HasSubst.substInvOfIsUnit _ _
  let S : PS →ₐ[ℝ] PS := substAlgHom hs
  have SX : S X = H := by simpa only [S,coe_substAlgHom] using (subst_X (R:=ℝ) hs)
  have SP : S P = X := by simpa only [S,H,coe_substAlgHom] using (subst_substInvOfIsUnit_right P h0 hu)
  have eq : P*phi a = X := by
    dsimp [P]
    rw [mul_assoc,PowerSeries.inv_mul_cancel _ (by simp [phi_zero]),mul_one]
  have E := congrArg S eq
  simp only [map_mul,SP,SX] at E
  refine ⟨S (phi a), ?_⟩
  rw [E]
  exact congrFun (coe_substAlgHom hs) _

private theorem binCoeffs (a : ℝ) (k : ℕ) :
    coeff k (phi a^(k+1)) =
      ∑ l ∈ Finset.range (k+1), ((2*k).choose (k-l):ℝ)*((k+1).choose l:ℝ)*a^l := by
  unfold phi
  rw [add_pow,map_sum,Finset.sum_range_succ]
  have term (l : ℕ) (hl : l ≤ k+1) :
      (C a*X*geom^2)^l * geom^(k+1-l) * ((k+1).choose l : PS) =
        X^l*(C (a^l*((k+1).choose l:ℝ))*geom^(k+l+1)) := by
    simp only [map_mul,map_pow,map_natCast,mul_pow,← pow_mul]
    rw [show k+l+1 = 2*l+(k+1-l) by omega,pow_add]
    ring
  simp only [term (k+1) le_rfl,coeff_X_pow_mul',show ¬k+1 ≤ k by omega,if_false,add_zero]
  refine Finset.sum_congr rfl fun l hl => ?_
  have h := Finset.mem_range.mp hl
  rw [term l (by omega), coeff_X_pow_mul',if_pos (by omega),coeff_C_mul]
  simp only [geom,mk_one_pow_eq_mk_choose_add,coeff_mk]
  rw [show k+l+(k-l)=2*k by omega,← Nat.choose_symm (show k+l ≤ 2*k by omega),
    show 2*k-(k+l)=k-l by omega]
  ring

private theorem forward (M : PS) (a : ℝ) (e : M = subst (X*M) (phi a)) (k : ℕ) :
    coeff k M = moment a k := by
  have R := lagrange M (phi a) e k X
  rw [subst_X (.of_constantCoeff_zero' (by simp)),derivative_X,one_mul] at R
  rw [show X*M=X^1*M by simp,coeff_X_pow_mul,binCoeffs] at R
  unfold moment
  apply (eq_div_iff (by positivity)).2
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_8558.main := by
  intro a M
  rw [fixed]
  constructor
  · exact forward M a
  · intro h
    obtain ⟨N,e⟩ := existsFixed a
    have : M=N := by ext k; rw [h,forward _ _ e]
    rwa [this]
