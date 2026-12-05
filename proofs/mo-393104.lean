import OMAStatements.S_mo_393104

open OMA.S_mo_393104

namespace KernelProof

private theorem scalar_bound (p q theta : ℝ) (h₀ : 0 < theta) (h₁ : theta < 1) :
    (p + q) ^ 2 ≤ p ^ 2 / theta + q ^ 2 / (1 - theta) := by
  have hrest := sub_pos.mpr h₁
  have hgap : p ^ 2 / theta + q ^ 2 / (1 - theta) - (p + q) ^ 2 =
      ((1 - theta) * p - theta * q) ^ 2 / (theta * (1 - theta)) := by
    field_simp [h₀.ne', hrest.ne']
    ring
  exact sub_nonneg.mp (hgap ▸ div_nonneg (sq_nonneg _) (mul_nonneg h₀.le hrest.le))

section
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private theorem diag_nonneg (B : Bilinear E)
    (hp : ∀ x, x ≠ 0 → 0 < B x x) (x : E) : 0 ≤ B x x := by
  by_cases hx : x = 0
  · simp [hx]
  · exact (hp x hx).le

private theorem root_pos (B : Bilinear E) (hp : ∀ x, x ≠ 0 → 0 < B x x)
    {L : E →ₗ[ℝ] ℝ} {x : E} (hx : L x = 1) :
    0 < Real.sqrt (B x x) := by
  apply Real.sqrt_pos.2
  apply hp x
  intro h
  simp [h] at hx

private theorem balanced (B C : Bilinear E) (x : E)
    (hB : 0 < Real.sqrt (B x x)) (hC : 0 < Real.sqrt (C x x)) :
    0 < balance B C x ∧ balance B C x < 1 ∧
      mix B C (balance B C x) x = (cost B C x) ^ 2 := by
  let s := Real.sqrt (B x x)
  let t := Real.sqrt (C x x)
  have hS : 0 < s + t := add_pos hB hC
  have hb : 0 < s / (s + t) := div_pos hB hS
  have hb' : s / (s + t) < 1 := (div_lt_one hS).mpr (by linarith [show 0 < t from hC])
  refine ⟨hb, hb', ?_⟩
  have hc : 1 - s / (s + t) = t / (s + t) := by
    field_simp [hS.ne']
    ring
  have hs2 : B x x = s ^ 2 := (Real.sq_sqrt (Real.sqrt_pos.mp hB).le).symm
  have ht2 : C x x = t ^ 2 := (Real.sq_sqrt (Real.sqrt_pos.mp hC).le).symm
  change B x x / (s / (s + t)) + C x x / (1 - s / (s + t)) = (s + t) ^ 2
  rw [hc, hs2, ht2]
  field_simp [hS.ne', hB.ne', hC.ne']

private theorem cost_le_mix (B C : Bilinear E)
    (hpB : ∀ x, x ≠ 0 → 0 < B x x) (hpC : ∀ x, x ≠ 0 → 0 < C x x)
    (x : E) (theta : ℝ) (h₀ : 0 < theta) (h₁ : theta < 1) :
    (cost B C x) ^ 2 ≤ mix B C theta x := by
  simpa only [cost, mix, Real.sq_sqrt (diag_nonneg B hpB x), Real.sq_sqrt (diag_nonneg C hpC x)]
    using scalar_bound (Real.sqrt (B x x)) (Real.sqrt (C x x)) theta h₀ h₁

private theorem diag_expansion (B : Bilinear E) (symm : ∀ x y, B x y = B y x)
    (x h : E) (t : ℝ) :
    B (x + t • h) (x + t • h) = B x x + 2 * t * B x h + t ^ 2 * B h h := by
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [symm h x]
  ring

private theorem quadratic_normal (D : Bilinear E) (symm : ∀ x y, D x y = D y x)
    (pos : ∀ x, x ≠ 0 → 0 < D x x)
    (L : E →ₗ[ℝ] ℝ) (x : E) (hx : L x = 1)
    (hmin : ∀ y : E, L y = 1 → D x x ≤ D y y) (h : E) :
    D x h = D x x * L h := by
  let g := h - L h • x
  have hg : L g = 0 := by simp [g, hx]
  have hzero : D x g = 0 := by
    by_cases hgz : g = 0
    · simp [hgz]
    · have hgp := pos g hgz
      let t := -(D x g / D g g)
      have hfeas : L (x + t • g) = 1 := by simp [hx, hg]
      have hdiag : D (x + t • g) (x + t • g) = D x x - (D x g) ^ 2 / D g g := by
        rw [diag_expansion D symm]
        dsimp only [t]
        field_simp [hgp.ne']
        ring
      have hbound := hmin _ hfeas
      rw [hdiag] at hbound
      have hfrac : (D x g) ^ 2 / D g g ≤ 0 := by linarith only [hbound]
      have hsq : (D x g) ^ 2 ≤ 0 := by simpa only [zero_mul] using (div_le_iff₀ hgp).mp hfrac
      nlinarith [sq_nonneg (D x g)]
  simp only [g, map_sub, map_smul, smul_eq_mul] at hzero
  linarith only [hzero]

private theorem min_to_normal (B C : Bilinear E)
    (sB : ∀ x y, B x y = B y x) (sC : ∀ x y, C x y = C y x)
    (pB : ∀ x, x ≠ 0 → 0 < B x x) (pC : ∀ x, x ≠ 0 → 0 < C x x)
    (L : E →ₗ[ℝ] ℝ) (x : E) (hmin : Minimize B C L x) :
    NormalEquation B C L x := by
  let s := Real.sqrt (B x x)
  let t := Real.sqrt (C x x)
  have hs : 0 < s := root_pos B pB hmin.1
  have ht : 0 < t := root_pos C pC hmin.1
  have hS : 0 < s + t := add_pos hs ht
  let theta := balance B C x
  have hb := balanced B C x hs ht
  let D : Bilinear E := s⁻¹ • B + t⁻¹ • C
  have hD (y z : E) : D y z = B y z / s + C y z / t := by
    simp only [D, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  have hDsym (y z : E) : D y z = D z y := by rw [hD, hD, sB y z, sC y z]
  have hDpos (y : E) (hy : y ≠ 0) : 0 < D y y := by
    rw [hD]
    exact add_pos (div_pos (pB y hy) hs) (div_pos (pC y hy) ht)
  have hscale (y : E) : mix B C theta y = (s + t) * D y y := by
    rw [hD]
    have hrest : 1 - s / (s + t) = t / (s + t) := by
      field_simp [hS.ne']
      ring
    change B y y / (s / (s + t)) + C y y / (1 - s / (s + t)) = _
    rw [hrest]
    field_simp [hS.ne', hs.ne', ht.ne']
  have hDxx : D x x = cost B C x := by
    apply (mul_left_cancel₀ hS.ne')
    rw [← hscale, hb.2.2]
    change (s + t) ^ 2 = (s + t) * (s + t)
    ring
  have hDmin (y : E) (hy : L y = 1) : D x x ≤ D y y := by
    apply (mul_le_mul_iff_of_pos_left hS).mp
    rw [← hscale, ← hscale, hb.2.2]
    have hxy := hmin.2 y hy
    exact (pow_le_pow_left₀ (by unfold cost; positivity) hxy 2).trans
      (cost_le_mix B C pB pC y theta hb.1 hb.2.1)
  intro h
  have hnorm := quadratic_normal D hDsym hDpos L x hmin.1 hDmin h
  rw [hD, hDxx] at hnorm
  exact hnorm

private theorem residual_diag (B : Bilinear E) (symm : ∀ x y, B x y = B y x)
    (x y : E) (hx : 0 < B x x) :
    B (y - (B x y / B x x) • x) (y - (B x y / B x x) • x) =
      B y y - (B x y) ^ 2 / B x x := by
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [symm y x]
  field_simp [hx.ne']
  ring

private theorem bilinear_bound (B : Bilinear E) (symm : ∀ x y, B x y = B y x)
    (pos : ∀ x, x ≠ 0 → 0 < B x x) (x y : E) (hx : 0 < B x x) :
    B x y / Real.sqrt (B x x) ≤ Real.sqrt (B y y) := by
  have h := diag_nonneg B pos (y - (B x y / B x x) • x)
  rw [residual_diag B symm x y hx] at h
  have hsq := (div_le_iff₀ hx).mp (sub_nonneg.mp h)
  have hr : 0 < Real.sqrt (B x x) := Real.sqrt_pos.2 hx
  apply (div_le_iff₀ hr).2
  apply le_of_sq_le_sq _ (by positivity)
  simpa only [mul_pow, Real.sq_sqrt hx.le, Real.sq_sqrt (diag_nonneg B pos y)] using hsq

private theorem normal_to_min (B C : Bilinear E)
    (sB : ∀ x y, B x y = B y x) (sC : ∀ x y, C x y = C y x)
    (pB : ∀ x, x ≠ 0 → 0 < B x x) (pC : ∀ x, x ≠ 0 → 0 < C x x)
    (L : E →ₗ[ℝ] ℝ) (x : E) (hx : L x = 1) (hEq : NormalEquation B C L x) :
    Minimize B C L x := by
  refine ⟨hx, ?_⟩
  intro y hy
  have hp := bilinear_bound B sB pB x y (Real.sqrt_pos.mp (root_pos B pB hx))
  have hq := bilinear_bound C sC pC x y (Real.sqrt_pos.mp (root_pos C pC hx))
  have hE := hEq y
  rw [hy, mul_one] at hE
  rw [← hE]
  exact add_le_add hp hq

private theorem minimizer_unique (B C : Bilinear E)
    (sB : ∀ x y, B x y = B y x) (sC : ∀ x y, C x y = C y x)
    (pB : ∀ x, x ≠ 0 → 0 < B x x) (pC : ∀ x, x ≠ 0 → 0 < C x x)
    (L : E →ₗ[ℝ] ℝ) (x y : E)
    (hx : Minimize B C L x) (hy : Minimize B C L y) : x = y := by
  have hS := le_antisymm (hx.2 y hy.1) (hy.2 x hx.1)
  have hE := min_to_normal B C sB sC pB pC L x hx y
  rw [hy.1, mul_one, hS] at hE
  have hBx := Real.sqrt_pos.mp (root_pos B pB hx.1)
  have hp := bilinear_bound B sB pB x y hBx
  have hq := bilinear_bound C sC pC x y (Real.sqrt_pos.mp (root_pos C pC hx.1))
  have hbEq : B x y / Real.sqrt (B x x) = Real.sqrt (B y y) := by
    unfold cost at hE
    linarith only [hE, hp, hq]
  have hprod := (div_eq_iff (root_pos B pB hx.1).ne').mp hbEq
  have hsq : (B x y) ^ 2 = B y y * B x x := by
    rw [hprod, mul_pow, Real.sq_sqrt (diag_nonneg B pB y), Real.sq_sqrt hBx.le]
  let v := y - (B x y / B x x) • x
  have hvQ : B v v = 0 := by
    dsimp only [v]
    rw [residual_diag B sB x y hBx, hsq]
    field_simp [hBx.ne']
    ring
  have hv : v = 0 := by
    by_contra hh
    have := pB v hh
    linarith only [this, hvQ]
  have he : y = (B x y / B x x) • x := sub_eq_zero.mp hv
  have ht := congrArg L he
  simp only [map_smul, smul_eq_mul, hx.1, hy.1, mul_one] at ht
  rw [← ht, one_smul] at he
  exact he.symm

private theorem from_representer (B C : Bilinear E)
    (sB : ∀ x y, B x y = B y x) (sC : ∀ x y, C x y = C y x)
    (pB : ∀ x, x ≠ 0 → 0 < B x x) (pC : ∀ x, x ≠ 0 → 0 < C x x)
    (L : E →ₗ[ℝ] ℝ) (theta : ℝ) (h₀ : 0 < theta) (h₁ : theta < 1)
    (u : E) (hu : u ≠ 0) (hEquation : ∀ h, B u h / theta + C u h / (1 - theta) = L h) :
    let x := (L u)⁻¹ • u
    0 < L u ∧ L x = 1 ∧ mix B C theta x = (L u)⁻¹ ∧
      ∀ y : E, L y = 1 → mix B C theta x ≤ mix B C theta y := by
  let x := (L u)⁻¹ • u
  let D : Bilinear E := theta⁻¹ • B + (1 - theta)⁻¹ • C
  have hD (y z : E) : D y z = B y z / theta + C y z / (1 - theta) := by
    simp only [D, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  have hsym (y z : E) : D y z = D z y := by rw [hD, hD, sB y z, sC y z]
  have hpos (y : E) (hy : y ≠ 0) : 0 < D y y := by
    rw [hD]
    exact add_pos (div_pos (pB y hy) h₀) (div_pos (pC y hy) (sub_pos.mpr h₁))
  have hrep (h : E) : D u h = L h := by rw [hD, hEquation]
  have hL : 0 < L u := hrep u ▸ hpos u hu
  have hx : L x = 1 := by simp [x, smul_eq_mul, hL.ne']
  have hline (h : E) : D x h = (L u)⁻¹ * L h := by
    simp only [x, map_smul, LinearMap.smul_apply, smul_eq_mul, hrep]
  have htarget : mix B C theta x = (L u)⁻¹ := by
    change B x x / theta + C x x / (1 - theta) = _
    rw [← hD, hline, hx, mul_one]
  refine ⟨hL, hx, htarget, ?_⟩
  intro y hy
  have hdiff : D x (y - x) = 0 := by rw [hline, map_sub, hy, hx, sub_self, mul_zero]
  have hid : x + (1 : ℝ) • (y - x) = y := by simp
  have hex := diag_expansion D hsym x (y - x) 1
  rw [hid, hdiff, hline, hx] at hex
  have hp := diag_nonneg D hpos (y - x)
  change B x x / theta + C x x / (1 - theta) ≤ B y y / theta + C y y / (1 - theta)
  rw [← hD, ← hD, hline, hx]
  linarith only [hex, hp]

end

theorem solution : type_of% @OMA.S_mo_393104.main := by
  intro E _ _ B C L sB sC pB pC
  refine ⟨?_, minimizer_unique B C sB sC pB pC L, from_representer B C sB sC pB pC L⟩
  intro x hx
  obtain ⟨h₀, h₁, hbal⟩ := balanced B C x (root_pos B pB hx) (root_pos C pC hx)
  exact ⟨h₀, h₁, hbal, cost_le_mix B C pB pC x,
    ⟨min_to_normal B C sB sC pB pC L x, normal_to_min B C sB sC pB pC L x hx⟩⟩

end KernelProof

theorem OMA.solution : type_of% @OMA.S_mo_393104.main := KernelProof.solution

