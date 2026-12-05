import OMAStatements.S_mo_238329

/-!
# Disproof of MO 238329

Disproves `OMA.S_mo_238329.main` via `OMA.disproof` using the flat arc `z(t) = (t : ℂ)` on
`[0, 1]` and the lacunary smooth function `g(t) = ∑' k, 2^(-k^2) * exp(I * 4^k * t)`. Along
`z(t) = t`, `arcDeriv z g n = iteratedDeriv n g`, and at `t = 0`, `n = 4 * m`, every term in
the `n`-th derivative is nonnegative real, yielding `‖arcDeriv z g n 0‖ ≥ 2^(n^2) > C * n! * r^n`
for sufficiently large `m`.
-/

private noncomputable def aTerm (k : ℕ) : ℝ := (2⁻¹ : ℝ) ^ (k ^ 2)

private noncomputable def cTerm (k : ℕ) : ℂ := Complex.I * (((4 : ℝ) ^ k : ℝ) : ℂ)

private noncomputable def uTerm (k : ℕ) (t : ℝ) : ℂ :=
  (aTerm k : ℂ) * Complex.exp (cTerm k * (t : ℂ))

private noncomputable def vBound (j k : ℕ) : ℝ := aTerm k * ((4 : ℝ) ^ k) ^ j

private noncomputable def gFun (t : ℝ) : ℂ := ∑' k : ℕ, uTerm k t

private lemma aTerm_nonneg (k : ℕ) : 0 ≤ aTerm k := by
  dsimp [aTerm]; positivity

private lemma vBound_nonneg (j k : ℕ) : 0 ≤ vBound j k := by
  dsimp [vBound]; exact mul_nonneg (aTerm_nonneg k) (by positivity)

private lemma summable_vBound (j : ℕ) : Summable (vBound j) := by
  let N := 2 * j + 1
  have hgeom : Summable (fun k : ℕ => (2⁻¹ : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hgeom_shift : Summable (fun k : ℕ => (2⁻¹ : ℝ) ^ (k + N)) :=
    (summable_nat_add_iff N).mpr hgeom
  have hle : ∀ k : ℕ, vBound j (k + N) ≤ (2⁻¹ : ℝ) ^ (k + N) := by
    intro k
    let m := k + N
    have hexp : 2 * j * m + m ≤ m ^ 2 := by
      have hmN : N ≤ m := Nat.le_add_left N k
      calc 2 * j * m + m = (2 * j + 1) * m := by ring
        _ ≤ m * m := Nat.mul_le_mul_right m hmN
        _ = m ^ 2 := (sq m).symm
    have h4 : ((4 : ℝ) ^ m) ^ j = (2 : ℝ) ^ (2 * j * m) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_mul]
      ring_nf
    have hpow : (2⁻¹ : ℝ) ^ (m ^ 2) ≤ (2⁻¹ : ℝ) ^ (2 * j * m + m) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp
    have hmul : (2⁻¹ : ℝ) ^ (2 * j * m + m) * (2 : ℝ) ^ (2 * j * m) = (2⁻¹ : ℝ) ^ m := by
      rw [pow_add]
      calc (2⁻¹ : ℝ) ^ (2 * j * m) * (2⁻¹ : ℝ) ^ m * (2 : ℝ) ^ (2 * j * m)
          = ((2⁻¹ : ℝ) * 2) ^ (2 * j * m) * (2⁻¹ : ℝ) ^ m := by rw [mul_pow]; ring
        _ = (2⁻¹ : ℝ) ^ m := by norm_num
    dsimp [vBound, aTerm]
    rw [h4]
    calc (2⁻¹ : ℝ) ^ (m ^ 2) * (2 : ℝ) ^ (2 * j * m)
        ≤ (2⁻¹ : ℝ) ^ (2 * j * m + m) * (2 : ℝ) ^ (2 * j * m) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = (2⁻¹ : ℝ) ^ m := hmul
  exact (summable_nat_add_iff N).mp
    (Summable.of_nonneg_of_le (fun k => vBound_nonneg j (k + N)) hle hgeom_shift)

private lemma norm_uTerm (k : ℕ) (t : ℝ) : ‖uTerm k t‖ = aTerm k := by
  have hre : cTerm k * (t : ℂ) = (((((4 : ℝ) ^ k * t : ℝ)) : ℂ)) * Complex.I := by
    dsimp [cTerm]
    push_cast
    ring
  rw [uTerm, norm_mul, hre, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (aTerm_nonneg k)]

private lemma norm_cTerm (k : ℕ) : ‖cTerm k‖ = (4 : ℝ) ^ k := by
  rw [cTerm, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]

private lemma hasDerivAt_ofReal_id (t : ℝ) : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := by
  have h : HasDerivAt (fun x : ℝ => Complex.ofRealCLM x) (Complex.ofRealCLM 1) t :=
    Complex.ofRealCLM.hasDerivAt
  simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one] using h

private lemma hasDerivAt_uTerm (k : ℕ) (t : ℝ) :
    HasDerivAt (uTerm k) (cTerm k * uTerm k t) t := by
  have h1 : HasDerivAt (fun x : ℝ => cTerm k * (x : ℂ)) (cTerm k) t := by
    simpa only [mul_one] using (hasDerivAt_ofReal_id t).const_mul (cTerm k)
  have h2 : HasDerivAt (fun x : ℝ => Complex.exp (cTerm k * (x : ℂ)))
      (Complex.exp (cTerm k * (t : ℂ)) * cTerm k) t := h1.cexp
  have h3 : HasDerivAt (uTerm k) ((aTerm k : ℂ) * (Complex.exp (cTerm k * (t : ℂ)) * cTerm k)) t :=
    h2.const_mul (aTerm k : ℂ)
  refine h3.congr_deriv ?_
  dsimp only [uTerm]
  ring

private lemma iteratedDeriv_uTerm (n k : ℕ) (t : ℝ) :
    iteratedDeriv n (uTerm k) t = cTerm k ^ n * uTerm k t := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv n (uTerm k) = fun s => cTerm k ^ n * uTerm k s :=
      funext fun s => ih s
    rw [hfun]
    have hd := (hasDerivAt_uTerm k t).const_mul (cTerm k ^ n)
    simpa only [pow_succ', mul_assoc, mul_left_comm, mul_comm] using hd.deriv

private lemma norm_iteratedFDeriv_uTerm (n k : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ n (uTerm k) t‖ = vBound n k := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_uTerm, norm_mul, norm_pow,
    norm_cTerm, norm_uTerm]
  dsimp [vBound]
  ring

private lemma contDiff_uTerm (k : ℕ) (N : WithTop ℕ∞) : ContDiff ℝ N (uTerm k) := by
  have h0 : ContDiff ℝ ⊤ (uTerm k) :=
    contDiff_const.mul ((contDiff_const.mul Complex.ofRealCLM.contDiff).cexp)
  exact h0.of_le le_top

private lemma contDiff_gFun (n : ℕ) : ContDiff ℝ n gFun :=
  contDiff_tsum (fun k => contDiff_uTerm k (n : WithTop ℕ∞))
    (fun j _ => summable_vBound j)
    (fun j k x _ => (norm_iteratedFDeriv_uTerm j k x).le)

private lemma iteratedDeriv_gFun (n : ℕ) (t : ℝ) :
    iteratedDeriv n gFun t = ∑' k : ℕ, iteratedDeriv n (uTerm k) t := by
  induction n generalizing t with
  | zero => simp [gFun]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    let f : ℕ → ℝ → ℂ := fun k s => iteratedDeriv n (uTerm k) s
    have hfun : iteratedDeriv n gFun = fun s => ∑' k : ℕ, f k s := funext fun s => ih s
    rw [hfun]
    have hf_diff : ∀ k, Differentiable ℝ (f k) := by
      intro k s
      have heq : f k = fun x => cTerm k ^ n * uTerm k x := funext fun x => iteratedDeriv_uTerm n k x
      rw [heq]
      exact ((hasDerivAt_uTerm k s).const_mul (cTerm k ^ n)).differentiableAt
    have hf_deriv : ∀ k s, deriv (f k) s = iteratedDeriv (n + 1) (uTerm k) s := by
      intro k s
      rw [iteratedDeriv_succ]
    have hf_bd : ∀ k s, ‖deriv (f k) s‖ ≤ vBound (n + 1) k := by
      intro k s
      rw [hf_deriv, iteratedDeriv_uTerm, norm_mul, norm_pow, norm_cTerm, norm_uTerm]
      exact le_of_eq (by dsimp [vBound]; ring)
    have hf0 : Summable (fun k => f k 0) :=
      .of_norm_bounded (summable_vBound n) fun k => by
        dsimp [f]
        rw [iteratedDeriv_uTerm, norm_mul, norm_pow, norm_cTerm, norm_uTerm]
        exact le_of_eq (by dsimp [vBound]; ring)
    rw [deriv_tsum_apply (summable_vBound (n + 1)) hf_diff hf_bd hf0 t]
    refine tsum_congr fun k => ?_
    exact hf_deriv k t

private lemma arcDeriv_ofReal (g : ℝ → ℂ) (n : ℕ) :
    OMA.S_mo_238329.arcDeriv (fun t : ℝ => (t : ℂ)) g n = iteratedDeriv n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext t
    rw [OMA.S_mo_238329.arcDeriv, ih, iteratedDeriv_succ]
    dsimp only
    rw [(hasDerivAt_ofReal_id t).deriv, div_one]

private lemma factorial_le_pow_self (n : ℕ) : n.factorial ≤ n ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ']
    exact Nat.mul_le_mul_left (k + 1) (ih.trans (Nat.pow_le_pow_left (Nat.le_succ k) k))

private lemma arcDeriv_four_mul_ge (m : ℕ) :
    (2 : ℝ) ^ ((4 * m) ^ 2) ≤
      ‖OMA.S_mo_238329.arcDeriv (fun t : ℝ => (t : ℂ)) gFun (4 * m) 0‖ := by
  have hI : Complex.I ^ (4 * m) = 1 := by
    have h4 : Complex.I ^ 4 = 1 := by
      calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
        _ = (-1 : ℂ) ^ 2 := by rw [Complex.I_sq]
        _ = 1 := by norm_num
    rw [pow_mul, h4, one_pow]
  have hterm : ∀ k : ℕ, iteratedDeriv (4 * m) (uTerm k) 0 = ((vBound (4 * m) k : ℝ) : ℂ) := by
    intro k
    rw [iteratedDeriv_uTerm, uTerm, cTerm]
    have hexp0 : Complex.exp (Complex.I * (((4 : ℝ) ^ k : ℝ) : ℂ) * ((0 : ℝ) : ℂ)) = 1 := by
      simp
    rw [mul_pow, hI, one_mul, hexp0, mul_one]
    dsimp [vBound]
    push_cast
    ring
  have hderiv_val : iteratedDeriv (4 * m) gFun 0 = ((∑' k : ℕ, vBound (4 * m) k : ℝ) : ℂ) := by
    rw [iteratedDeriv_gFun (4 * m) 0]
    simp_rw [hterm]
    exact (Complex.ofRealCLM.map_tsum (summable_vBound (4 * m))).symm
  have htsum_nonneg : 0 ≤ ∑' k : ℕ, vBound (4 * m) k :=
    tsum_nonneg fun k => vBound_nonneg (4 * m) k
  rw [arcDeriv_ofReal, hderiv_val, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg htsum_nonneg]
  have hsingle : vBound (4 * m) (4 * m) ≤ ∑' k : ℕ, vBound (4 * m) k :=
    (summable_vBound (4 * m)).le_tsum (4 * m) fun k _ => vBound_nonneg (4 * m) k
  have hdiag : vBound (4 * m) (4 * m) = (2 : ℝ) ^ ((4 * m) ^ 2) := by
    dsimp [vBound, aTerm]
    have h4 : ((4 : ℝ) ^ (4 * m)) ^ (4 * m) =
        (2 : ℝ) ^ ((4 * m) ^ 2) * (2 : ℝ) ^ ((4 * m) ^ 2) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      ring
    rw [h4, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow, one_mul]
  exact hdiag ▸ hsingle

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_238329.main) := by
  intro hmain
  have hz_cd : ∀ n : ℕ, ContDiff ℝ n (fun t : ℝ => (t : ℂ)) :=
    fun n => Complex.ofRealCLM.contDiff.of_le le_top
  have hz_inj : Set.InjOn (fun t : ℝ => (t : ℂ)) (Set.Icc 0 1) :=
    fun _ _ _ _ h => Complex.ofReal_injective h
  have hz_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv (fun x : ℝ => (x : ℂ)) t ≠ 0 := by
    intro t _
    rw [(hasDerivAt_ofReal_id t).deriv]
    exact one_ne_zero
  obtain ⟨C, r, _, hr, hbd⟩ := hmain (fun t : ℝ => (t : ℂ)) gFun hz_cd contDiff_gFun hz_inj hz_deriv
  let A : ℕ := max 1 (Nat.ceil C)
  let B : ℕ := max 1 (Nat.ceil r)
  let K : ℕ := A * B
  let m : ℕ := K + 4
  let n : ℕ := 4 * m
  have hn_pos : 0 < n := by positivity
  have hCA : C ≤ (A : ℝ) := le_trans (Nat.le_ceil C) (by exact_mod_cast le_max_right 1 (Nat.ceil C))
  have hrB : r ≤ (B : ℝ) := le_trans (Nat.le_ceil r) (by exact_mod_cast le_max_right 1 (Nat.ceil r))
  have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast le_max_left 1 (Nat.ceil C)
  have hC_pow : C ≤ (A : ℝ) ^ n := hCA.trans (le_self_pow₀ hA1 hn_pos.ne')
  have hfact : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast factorial_le_pow_self n
  have hr_pow : r ^ n ≤ (B : ℝ) ^ n := pow_le_pow_left₀ hr.le hrB n
  have hrhs_bound : C * (n.factorial : ℝ) * r ^ n ≤ ((K * n : ℕ) : ℝ) ^ n := by
    have hprod : ((K * n : ℕ) : ℝ) ^ n = (A : ℝ) ^ n * (n : ℝ) ^ n * (B : ℝ) ^ n := by
      push_cast [K]
      ring
    rw [hprod]
    exact mul_le_mul (mul_le_mul hC_pow hfact (by positivity) (by positivity))
      hr_pow (by positivity) (by positivity)
  have hKn_lt : K * n < 2 ^ n := by
    have hm2 : m < 2 ^ m := Nat.lt_two_pow_self
    have hm4_lt : m ^ 4 < (2 ^ m) ^ 4 := Nat.pow_lt_pow_left hm2 (by norm_num)
    have h4m_lt : 4 * K < m ^ 3 := by
      have hm_le : 4 ≤ m := by omega
      have hm1 : 1 ≤ m := by omega
      calc 4 * K < 4 * m := by omega
        _ ≤ m * m := Nat.mul_le_mul_right m hm_le
        _ = m * m * 1 := (Nat.mul_one _).symm
        _ ≤ m * m * m := Nat.mul_le_mul_left (m * m) hm1
        _ = m ^ 3 := by ring
    have hKn_m4 : K * n < m ^ 4 := by
      calc K * n = 4 * K * m := by dsimp [n]; ring
        _ < m ^ 3 * m := Nat.mul_lt_mul_of_pos_right h4m_lt (by omega)
        _ = m ^ 4 := by ring
    have h2n_eq : (2 ^ m) ^ 4 = 2 ^ n := by
      rw [← pow_mul, mul_comm m 4]
    exact (hKn_m4.trans hm4_lt).trans_eq h2n_eq
  have hpow_lt : ((K * n : ℕ) : ℝ) ^ n < (2 : ℝ) ^ (n ^ 2) := by
    have hbase : ((K * n : ℕ) : ℝ) < (2 : ℝ) ^ n := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat] using (Nat.cast_lt (α := ℝ)).mpr hKn_lt
    have hpow := pow_lt_pow_left₀ hbase (by positivity) hn_pos.ne'
    rw [← pow_mul, ← sq] at hpow
    exact hpow
  have hnorm_ge : (2 : ℝ) ^ (n ^ 2) ≤
      ‖OMA.S_mo_238329.arcDeriv (fun t : ℝ => (t : ℂ)) gFun n 0‖ :=
    arcDeriv_four_mul_ge m
  have hcontra := hbd n 0 (by norm_num)
  linarith [hrhs_bound, hpow_lt, hnorm_ge, hcontra]
