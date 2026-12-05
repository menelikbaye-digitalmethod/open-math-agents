import OMAStatements.S_mo_436476
import Mathlib
open OMA.S_mo_436476
open scoped ContDiff
private theorem forward {n : ℕ} (F : E n → E n) (g : E n → ℝ) (u : ℝ → E n) (T : ℝ) (hF : ContDiff ℝ ∞ F) (hg : ContDiff ℝ ∞ g) (hpos : ∀ p, 0 < g p) (hp : Function.Periodic u T) (hu : ∀ t, HasDerivAt u (g (u t) • F (u t)) t) (y : ℝ → E n) (hy : VE (fun t => A F g (u t)) y) : ∃ z, VE (fun t => B F g (u t)) z ∧ z 0 = y 0 ∧ ∃ c : ℝ, z T = y T + c • F (u 0) := by

  have cu : Continuous u := continuous_iff_continuousAt.mpr fun t => (hu t).continuousAt
  have cy : Continuous y := continuous_iff_continuousAt.mpr fun t => (hy t).continuousAt
  have ci : Continuous (fun s => fderiv ℝ g (u s) (y s) / g (u s)) :=
    ((hg.continuous_fderiv (by simp)).comp cu |>.clm_apply cy).div (hg.continuous.comp cu) fun s => (hpos _).ne'
  let z := fun t => y t + (corr g u y t * g (u t)) • F (u t)
  refine ⟨z, ?_, by simp [z, corr], corr g u y T * g (u 0), ?_⟩
  · intro t
    have dc := (ci.integral_hasStrictDerivAt 0 t).hasDerivAt
    change HasDerivAt (corr g u y) _ t at dc
    have dg := ((hg.differentiable (by simp) (u t)).hasFDerivAt).comp_hasDerivAt t (hu t)
    have df := ((hF.differentiable (by simp) (u t)).hasFDerivAt).comp_hasDerivAt t (hu t)
    apply ((hy t).add ((dc.mul dg).smul df)).congr_deriv
    dsimp [A, B, z, Function.comp_def]
    simp only [map_add, map_smul, smul_eq_mul, add_smul, smul_add, smul_smul]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [(hpos (u t)).ne']
    ring
  · have h : u T = u 0 := by simpa using hp 0
    simp [z, h]

private theorem transfer {n : ℕ} (M N : E n →ₗ[ℝ] E n) (q : E n) (hq : q ≠ 0) (hm : M q = q) (hn : N q = q) (d : ∀ x, ∃ c : ℝ, N x = M x + c • q) (a b : ℝ) :
    (∃ x y, (x ≠ 0 ∨ y ≠ 0) ∧ M x = a • x - b • y ∧ M y = b • x + a • y) →
     ∃ x y, (x ≠ 0 ∨ y ≠ 0) ∧ N x = a • x - b • y ∧ N y = b • x + a • y := by
  rintro ⟨x,y,hxy,hx,hy⟩
  by_cases h : (a-1)^2+b^2 = 0
  · have hh : (a-1)^2 = 0 := by nlinarith [sq_nonneg (a-1), sq_nonneg b]
    have ha : a = 1 := by linarith [sq_eq_zero_iff.mp hh]
    have hb : b = 0 := by apply sq_eq_zero_iff.mp; simpa [ha] using h
    exact ⟨q,0,Or.inl hq, by simp [ha,hb,hn], by simp [ha,hb]⟩
  obtain ⟨c,hc⟩ := d x
  obtain ⟨e,he⟩ := d y
  let r := ((a-1)*c+b*e)/((a-1)^2+b^2)
  let s := ((a-1)*e-b*c)/((a-1)^2+b^2)
  have hr : c+r = a*r-b*s := by dsimp [r,s]; field_simp; ring
  have hs : e+s = b*r+a*s := by dsimp [r,s]; field_simp; ring
  refine ⟨x+r • q,y+s • q,?_,?_,?_⟩
  · by_contra! hz
    have ex := congrArg M hz.1
    have ey := congrArg M hz.2
    simp only [map_add,map_zero,map_smul,hm] at ex ey
    have mx : M x = x := add_right_cancel (ex.trans hz.1.symm)
    have my : M y = y := add_right_cancel (ey.trans hz.2.symm)
    rw [mx] at hx
    rw [my] at hy
    have zero (i : Fin n) : x i = 0 ∧ y i = 0 := by
      have X := congrFun hx i
      have Y := congrFun hy i
      simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at X Y
      constructor
      · exact (mul_eq_zero.mp (show ((a-1)^2+b^2)*x i = 0 by linear_combination (1-a)*X-b*Y)).resolve_left h
      · exact (mul_eq_zero.mp (show ((a-1)^2+b^2)*y i = 0 by linear_combination b*X+(1-a)*Y)).resolve_left h
    exact hxy.elim (fun k => k (funext fun i => (zero i).1)) (fun k => k (funext fun i => (zero i).2))
  · rw [map_add,map_smul,hn,hc,hx]; ext i; simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; linear_combination q i * hr
  · rw [map_add,map_smul,hn,he,hy]; ext i; simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; linear_combination q i * hs
theorem OMA.solution : type_of% @OMA.S_mo_436476.main := by
  intro n hn F g u T hF hg hg0 hT hp hq hu M N hex hM hN
  let q := F (u 0)
  have per : u T = u 0 := by simpa using hp 0
  have df t := ((hF.differentiable (by simp) (u t)).hasFDerivAt).comp_hasDerivAt t (hu t)
  have dg t := ((hg.differentiable (by simp) (u t)).hasFDerivAt).comp_hasDerivAt t (hu t)
  have mq : M q = q := by
    have H := hM (fun t => F (u t)) (fun t => by simpa [A, Function.comp_def] using df t)
    simpa [q, per] using H.symm
  have nq : N q = q := by
    have H := hN (fun t => g (u t) • F (u t)) (fun t => by
      apply ((dg t).smul (df t)).congr_deriv
      simp [A, B, smul_smul, mul_comm])
    rw [per, map_smul] at H
    exact (smul_right_injective _ (hg0 (u 0)).ne') H.symm
  have diff (x : E n) : ∃ c : ℝ, N x = M x + c • q := by
    obtain ⟨y, hy, rfl⟩ := hex x
    obtain ⟨z, hz, h0, c, hc⟩ := forward F g u T hF hg hg0 hp hu y hy
    rw [hN z hz, h0, hM y hy] at hc
    exact ⟨c, hc⟩
  intro a b
  refine ⟨transfer M N q hq mq nq diff a b, transfer N M q hq nq mq ?_ a b⟩
  intro x
  obtain ⟨c,h⟩ := diff x
  exact ⟨-c, by rw [h, neg_smul]; abel⟩
