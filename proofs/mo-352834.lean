import OMAStatements.S_mo_352834

/-!
Disproof of MathOverflow 352834 (simultaneous positive extensions with the same ratio bounds).

Counterexample: `n = 1`, `N = 3`, with `δ_w` the evaluation at `w ∈ 𝕋`,
* `ℓ_0 = (δ_1 + δ_{-1}) / 2`, which equals `(δ_i + δ_{-i}) / 2` on `P_1(𝕋)`,
* `ℓ_1 = (3 δ_1 + δ_{-1}) / 4`,
* `ℓ_2 = (3 δ_i + δ_{-i}) / 4`.
On `P_1(𝕋)`: `(3/2) ℓ_0 - ℓ_1 = δ_{-1} / 2`, `2 ℓ_1 - ℓ_0 = δ_1`, `(3/2) ℓ_0 - ℓ_2 = δ_{-i} / 2`,
`2 ℓ_2 - ℓ_0 = δ_i`, so `A_{1,0} ≤ 3/2`, `A_{0,1} ≤ 2`, `A_{2,0} ≤ 3/2`, `A_{0,2} ≤ 2`.
With `x = Re z`, `y = Im z`, testing the bounds on `(1 + x)^2` and `(1 - x)^2` forces
`L_0(x^2) ≥ 1`, and likewise `L_0(y^2) ≥ 1`, while `L_0(x^2 + y^2) = L_0(1) = 1`.
-/

open scoped ComplexOrder
open ComplexConjugate

namespace OMA.P_mo_352834

open OMA.S_mo_352834

/-- The point `i` of the unit circle. -/
noncomputable def ptI : Circle where
  val := Complex.I
  property := by simp [Submonoid.unitSphere]

@[simp] lemma coe_ptI : ((ptI : Circle) : ℂ) = Complex.I := rfl

/-- `p ↦ a p(w₁) + b p(w₂)` on `P_1(𝕋)`. -/
noncomputable def comb (a b : ℝ) (w₁ w₂ : Circle) : trigPoly 1 →ₗ[ℂ] ℂ where
  toFun p := (a : ℂ) * (p : C(Circle, ℂ)) w₁ + (b : ℂ) * (p : C(Circle, ℂ)) w₂
  map_add' p q := by simp only [Submodule.coe_add, ContinuousMap.add_apply]; ring
  map_smul' c p := by
    simp only [Submodule.coe_smul, ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

lemma comb_apply (a b : ℝ) (w₁ w₂ : Circle) (p : trigPoly 1) :
    comb a b w₁ w₂ p = (a : ℂ) * (p : C(Circle, ℂ)) w₁ + (b : ℂ) * (p : C(Circle, ℂ)) w₂ := rfl

lemma comb_re (a b : ℝ) (w₁ w₂ : Circle) (p : trigPoly 1) :
    (comb a b w₁ w₂ p).re = a * ((p : C(Circle, ℂ)) w₁).re + b * ((p : C(Circle, ℂ)) w₂).re := by
  rw [comb_apply, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]

lemma comb_pos (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (w₁ w₂ : Circle) :
    IsPositiveFunctional (comb a b w₁ w₂) := by
  intro p hp
  have h1 := Complex.nonneg_iff.mp (hp w₁)
  have h2 := Complex.nonneg_iff.mp (hp w₂)
  rw [Complex.nonneg_iff, comb_re]
  refine ⟨by nlinarith [h1.1, h2.1], ?_⟩
  rw [comb_apply, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, ← h1.2, ← h2.2]
  ring

/-- The three functionals of the counterexample. -/
noncomputable def ell : Fin 3 → (trigPoly 1 →ₗ[ℂ] ℂ) :=
  ![comb (1/2) (1/2) 1 (-1), comb (3/4) (1/4) 1 (-1), comb (3/4) (1/4) ptI (-ptI)]

lemma ell_pos : ∀ j, IsPositiveFunctional (ell j) := by
  intro j
  fin_cases j
  · exact comb_pos _ _ (by norm_num) (by norm_num) _ _
  · exact comb_pos _ _ (by norm_num) (by norm_num) _ _
  · exact comb_pos _ _ (by norm_num) (by norm_num) _ _

lemma monomial_mem {m : ℤ} (hm : -1 ≤ m ∧ m ≤ 1) : monomial m ∈ trigPoly 1 :=
  Submodule.subset_span ⟨m, by simpa using hm, rfl⟩

/-- On `P_1(𝕋)`: `p(1) + p(-1) = p(i) + p(-i)`. -/
lemma key_identity (p : trigPoly 1) :
    (p : C(Circle, ℂ)) 1 + (p : C(Circle, ℂ)) (-1) =
      (p : C(Circle, ℂ)) ptI + (p : C(Circle, ℂ)) (-ptI) := by
  obtain ⟨f, hf⟩ := p
  simp only
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨m, hm, rfl⟩ := hg
    simp only [Set.mem_Icc, Nat.cast_one] at hm
    have : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    rcases this with rfl | rfl | rfl <;> simp [monomial]
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [ContinuousMap.add_apply]; linear_combination hx + hy
  | smul c x _ hx =>
    simp only [ContinuousMap.smul_apply, smul_eq_mul]; linear_combination c * hx

lemma inv_coe_eq_conj (z : Circle) : (z : ℂ)⁻¹ = conj (z : ℂ) := by
  rw [← Circle.coe_inv, Circle.coe_inv_eq_conj]

/-- `x = Re z` as an element of `C(𝕋)`. -/
noncomputable def Xf : C(Circle, ℂ) := (1/2 : ℂ) • (monomial 1 + monomial (-1))

/-- `y = Im z` as an element of `C(𝕋)`. -/
noncomputable def Yf : C(Circle, ℂ) := (-Complex.I / 2) • (monomial 1 - monomial (-1))

lemma Xf_apply (z : Circle) : Xf z = ((z : ℂ).re : ℂ) := by
  simp only [Xf, ContinuousMap.smul_apply, ContinuousMap.add_apply, monomial,
    ContinuousMap.coe_mk, zpow_one, zpow_neg_one, smul_eq_mul, inv_coe_eq_conj, Complex.add_conj]
  push_cast; ring

lemma Yf_apply (z : Circle) : Yf z = ((z : ℂ).im : ℂ) := by
  simp only [Yf, ContinuousMap.smul_apply, ContinuousMap.sub_apply, monomial,
    ContinuousMap.coe_mk, zpow_one, zpow_neg_one, smul_eq_mul, inv_coe_eq_conj, Complex.sub_conj]
  push_cast
  linear_combination (-(z : ℂ).im) * Complex.I_sq

lemma Xf_mem : Xf ∈ trigPoly 1 :=
  Submodule.smul_mem _ _ (Submodule.add_mem _ (monomial_mem (by norm_num))
    (monomial_mem (by norm_num)))

lemma Yf_mem : Yf ∈ trigPoly 1 :=
  Submodule.smul_mem _ _ (Submodule.sub_mem _ (monomial_mem (by norm_num))
    (monomial_mem (by norm_num)))

lemma one_mem' : (1 : C(Circle, ℂ)) ∈ trigPoly 1 := by
  have : monomial 0 = 1 := by ext z; simp [monomial]
  rw [← this]; exact monomial_mem (by norm_num)

lemma XY_sq (z : Circle) : (Xf * Xf + Yf * Yf) z = 1 := by
  simp only [ContinuousMap.add_apply, ContinuousMap.mul_apply, Xf_apply, Yf_apply]
  have h := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h
  exact_mod_cast h

/-- The elements `1`, `x`, `y` of `P_1(𝕋)`. -/
noncomputable def oneP : trigPoly 1 := ⟨1, one_mem'⟩
noncomputable def XP : trigPoly 1 := ⟨Xf, Xf_mem⟩
noncomputable def YP : trigPoly 1 := ⟨Yf, Yf_mem⟩

@[simp] lemma coe_oneP : ((oneP : trigPoly 1) : C(Circle, ℂ)) = 1 := rfl
@[simp] lemma coe_XP : ((XP : trigPoly 1) : C(Circle, ℂ)) = Xf := rfl
@[simp] lemma coe_YP : ((YP : trigPoly 1) : C(Circle, ℂ)) = Yf := rfl

lemma ell0_one : ell 0 oneP = 1 := by
  simp [ell, comb_apply]; norm_num
lemma ell0_X : ell 0 XP = 0 := by
  simp [ell, comb_apply, Xf_apply]
lemma ell0_Y : ell 0 YP = 0 := by
  simp [ell, comb_apply, Yf_apply]
lemma ell1_one : ell 1 oneP = 1 := by
  simp [ell, comb_apply]; norm_num
lemma ell1_X : ell 1 XP = 1 / 2 := by
  simp [ell, comb_apply, Xf_apply]; norm_num
lemma ell2_one : ell 2 oneP = 1 := by
  simp [ell, comb_apply]; norm_num
lemma ell2_Y : ell 2 YP = 1 / 2 := by
  simp [ell, comb_apply, Yf_apply]; norm_num

lemma ratioSup_le {ℓj ℓk : trigPoly 1 →ₗ[ℂ] ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ p : trigPoly 1, (∀ z, 0 < (p : C(Circle, ℂ)) z) → (ℓj p).re ≤ c * (ℓk p).re) :
    ratioSup ℓj ℓk ≤ ENNReal.ofReal c := by
  unfold ratioSup
  refine iSup₂_le fun p hp => ?_
  refine ENNReal.div_le_of_le_mul ?_
  rw [← ENNReal.ofReal_mul hc]
  exact ENNReal.ofReal_le_ofReal (h p hp)

lemma pos_re {p : trigPoly 1} (hp : ∀ z, 0 < (p : C(Circle, ℂ)) z) (w : Circle) :
    0 < ((p : C(Circle, ℂ)) w).re :=
  (Complex.pos_iff.mp (hp w)).1

lemma key_re (p : trigPoly 1) :
    ((p : C(Circle, ℂ)) 1).re + ((p : C(Circle, ℂ)) (-1)).re =
      ((p : C(Circle, ℂ)) ptI).re + ((p : C(Circle, ℂ)) (-ptI)).re := by
  have := congrArg Complex.re (key_identity p)
  simpa using this

lemma A10 : ratioSup (ell 1) (ell 0) ≤ ENNReal.ofReal (3/2) := by
  refine ratioSup_le (by norm_num) fun p hp => ?_
  simp only [ell, Matrix.cons_val_zero, Matrix.cons_val_one, comb_re]
  nlinarith [pos_re hp 1, pos_re hp (-1)]

lemma A01 : ratioSup (ell 0) (ell 1) ≤ ENNReal.ofReal 2 := by
  refine ratioSup_le (by norm_num) fun p hp => ?_
  simp only [ell, Matrix.cons_val_zero, Matrix.cons_val_one, comb_re]
  nlinarith [pos_re hp 1, pos_re hp (-1)]

lemma A20 : ratioSup (ell 2) (ell 0) ≤ ENNReal.ofReal (3/2) := by
  refine ratioSup_le (by norm_num) fun p hp => ?_
  simp only [ell, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    comb_re]
  nlinarith [pos_re hp ptI, pos_re hp (-ptI), key_re p]

lemma A02 : ratioSup (ell 0) (ell 2) ≤ ENNReal.ofReal 2 := by
  refine ratioSup_le (by norm_num) fun p hp => ?_
  simp only [ell, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    comb_re]
  nlinarith [pos_re hp ptI, pos_re hp (-ptI), key_re p]

lemma transfer {A : ENNReal} {c : ℝ} (hc : 0 ≤ c) (hA : A ≤ ENNReal.ofReal c) {u v : ℂ}
    (hv : 0 ≤ v) (h : A ≠ ⊤ → u ≤ (A.toReal : ℂ) * v) : u.re ≤ c * v.re := by
  have hA' : A ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hA
  have h1 := (Complex.le_def.mp (h hA')).1
  rw [Complex.re_ofReal_mul] at h1
  have h2 : A.toReal ≤ c := ENNReal.toReal_le_of_le_ofReal hc hA
  have h3 : 0 ≤ v.re := (Complex.nonneg_iff.mp hv).1
  calc u.re ≤ A.toReal * v.re := h1
    _ ≤ c * v.re := mul_le_mul_of_nonneg_right h2 h3

lemma sq_nonneg_fun (g : C(Circle, ℂ)) (hg : ∀ z, g z = (((g z).re : ℝ) : ℂ)) (s : ℂ)
    (hs : s = 1 ∨ s = -1) :
    ∀ z, 0 ≤ (1 + (2 * s) • g + g * g) z := by
  intro z
  have : (1 + (2 * s) • g + g * g) z = (((1 + s.re * (g z).re) ^ 2 : ℝ) : ℂ) := by
    simp only [ContinuousMap.add_apply, ContinuousMap.one_apply, ContinuousMap.smul_apply,
      ContinuousMap.mul_apply, smul_eq_mul]
    rw [hg z]
    rcases hs with rfl | rfl <;> push_cast <;> simp <;> ring
  rw [this]
  exact Complex.zero_le_real.mpr (sq_nonneg _)

end OMA.P_mo_352834

open OMA.S_mo_352834 OMA.P_mo_352834 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_352834.main) := by
  intro h
  obtain ⟨L, hpos, hext, hbd⟩ := h 1 3 ell ell_pos
  have hXr : ∀ z, Xf z = (((Xf z).re : ℝ) : ℂ) := fun z => by rw [Xf_apply]; simp
  have hYr : ∀ z, Yf z = (((Yf z).re : ℝ) : ℂ) := fun z => by rw [Yf_apply]; simp
  have f1 := sq_nonneg_fun Xf hXr 1 (Or.inl rfl)
  have f2 := sq_nonneg_fun Xf hXr (-1) (Or.inr rfl)
  have g1 := sq_nonneg_fun Yf hYr 1 (Or.inl rfl)
  have g2 := sq_nonneg_fun Yf hYr (-1) (Or.inr rfl)
  have e1 := transfer (by norm_num) A10 (hpos 0 _ f1) (hbd 1 0 · _ f1)
  have e2 := transfer (by norm_num) A01 (hpos 1 _ f2) (hbd 0 1 · _ f2)
  have e3 := transfer (by norm_num) A20 (hpos 0 _ g1) (hbd 2 0 · _ g1)
  have e4 := transfer (by norm_num) A02 (hpos 2 _ g2) (hbd 0 2 · _ g2)
  have l01 : L 0 1 = 1 := (hext 0 oneP).trans ell0_one
  have l0X : L 0 Xf = 0 := (hext 0 XP).trans ell0_X
  have l0Y : L 0 Yf = 0 := (hext 0 YP).trans ell0_Y
  have l11 : L 1 1 = 1 := (hext 1 oneP).trans ell1_one
  have l1X : L 1 Xf = 1 / 2 := (hext 1 XP).trans ell1_X
  have l21 : L 2 1 = 1 := (hext 2 oneP).trans ell2_one
  have l2Y : L 2 Yf = 1 / 2 := (hext 2 YP).trans ell2_Y
  have hsum : L 0 (Xf * Xf) + L 0 (Yf * Yf) = 1 := by
    rw [← map_add, ← l01]
    congr 1
    ext z
    rw [XY_sq]; rfl
  simp only [map_add, map_smul, smul_eq_mul, l01, l0X, l0Y, l11, l1X, l21, l2Y] at e1 e2 e3 e4
  have hs := congrArg Complex.re hsum
  simp only [Complex.add_re, Complex.one_re] at hs
  simp only [Complex.add_re, Complex.mul_re, Complex.one_re, Complex.one_im, Complex.zero_re,
    Complex.zero_im] at e1 e2 e3 e4
  norm_num at e1 e2 e3 e4
  linarith
