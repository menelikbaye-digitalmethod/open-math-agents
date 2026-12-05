import OMAStatements.S_mo_415349
import Mathlib

namespace MO415349
open OMA.S_mo_415349

noncomputable abbrev H := lp (fun _ : ℤ => ℂ) 2

lemma two_toReal : (2 : ENNReal).toReal = 2 := by norm_num

lemma summ (x : H) : Summable fun n => ‖x n‖ ^ 2 := by
  have := (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mp (lp.memℓp x)
  simpa [two_toReal, Real.rpow_two] using this

lemma sq_norm (x : H) : ‖x‖ ^ 2 = ∑' n, ‖x n‖ ^ 2 := by
  have := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) x
  simpa [two_toReal, Real.rpow_two] using this

section T
variable (w : ℤ → ℂ) (C : ℝ) (e : ℤ ≃ ℤ)

lemma summ_T (hw : ∀ n, ‖w n‖ ≤ C) (x : H) :
    Summable fun n => ‖w n * x (e n)‖ ^ 2 := by
  have hxe : Summable fun n => ‖x (e n)‖ ^ 2 :=
    e.summable_iff.mpr (summ x) |> fun h => by simpa [Function.comp_def] using h
  refine (hxe.mul_left (C ^ 2)).of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
  rw [norm_mul, mul_pow]
  have h0 : ‖w n‖ ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hw n) 2
  exact mul_le_mul_of_nonneg_right h0 (by positivity)

lemma mem_T (hw : ∀ n, ‖w n‖ ≤ C) (x : H) : Memℓp (fun n => w n * x (e n)) 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
  simpa [two_toReal, Real.rpow_two] using summ_T w C e hw x

noncomputable def Tlin (hw : ∀ n, ‖w n‖ ≤ C) : H →ₗ[ℂ] H where
  toFun x := ⟨fun n => w n * x (e n), mem_T w C e hw x⟩
  map_add' x y := by
    apply Subtype.ext; funext n
    simp [mul_add]; rfl
  map_smul' c x := by
    apply Subtype.ext; funext n
    simp; ring

lemma Tlin_apply (hw : ∀ n, ‖w n‖ ≤ C) (x : H) (n : ℤ) :
    (Tlin w C e hw x) n = w n * x (e n) := rfl

lemma norm_Tlin_le (hw : ∀ n, ‖w n‖ ≤ C) (hC : 0 ≤ C) (x : H) :
    ‖Tlin w C e hw x‖ ≤ C * ‖x‖ := by
  have h : ‖Tlin w C e hw x‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
    rw [sq_norm, mul_pow, sq_norm]
    have hxe : Summable fun n => ‖x (e n)‖ ^ 2 :=
      e.summable_iff.mpr (summ x) |> fun h => by simpa [Function.comp_def] using h
    calc ∑' n, ‖(Tlin w C e hw x) n‖ ^ 2 ≤ ∑' n, C ^ 2 * ‖x (e n)‖ ^ 2 := by
          refine Summable.tsum_le_tsum (fun n => ?_) (by simpa [Tlin_apply] using summ_T w C e hw x)
            (hxe.mul_left _)
          rw [Tlin_apply, norm_mul, mul_pow]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hw n) 2)
            (by positivity)
      _ = C ^ 2 * ∑' n, ‖x n‖ ^ 2 := by
          rw [tsum_mul_left, e.tsum_eq (fun n => ‖x n‖ ^ 2)]
  nlinarith [norm_nonneg (Tlin w C e hw x), mul_nonneg hC (norm_nonneg x)]

noncomputable def T (hw : ∀ n, ‖w n‖ ≤ C) (hC : 0 ≤ C) : H →L[ℂ] H :=
  LinearMap.mkContinuous (Tlin w C e hw) C (norm_Tlin_le w C e hw hC)

@[simp] lemma T_apply (hw : ∀ n, ‖w n‖ ≤ C) (hC : 0 ≤ C) (x : H) (n : ℤ) :
    (T w C e hw hC x) n = w n * x (e n) := rfl

lemma norm_T_le (hw : ∀ n, ‖w n‖ ≤ C) (hC : 0 ≤ C) : ‖T w C e hw hC‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _

end T

noncomputable def f (n : ℤ) : ℂ := if n ≤ 0 then 2 else 1
noncomputable def finv (n : ℤ) : ℂ := if n ≤ 0 then 1 / 2 else 1
noncomputable def g (n : ℤ) : ℂ := f n * finv (n - 1)

lemma hf (n : ℤ) : ‖f n‖ ≤ 2 := by unfold f; split_ifs <;> norm_num
lemma hfinv (n : ℤ) : ‖finv n‖ ≤ 1 := by unfold finv; split_ifs <;> norm_num
lemma hg (n : ℤ) : ‖g n‖ ≤ 1 := by
  unfold g f finv; split_ifs <;> first | omega | norm_num
lemma h1 (n : ℤ) : ‖(1 : ℤ → ℂ) n‖ ≤ 1 := by simp

noncomputable def U : H →L[ℂ] H := T 1 1 (Equiv.subRight (1 : ℤ)) h1 zero_le_one
noncomputable def V : H →L[ℂ] H := T 1 1 (Equiv.addRight (1 : ℤ)) h1 zero_le_one
noncomputable def Q : H →L[ℂ] H := T f 2 (Equiv.refl ℤ) hf zero_le_two
noncomputable def Qi : H →L[ℂ] H := T finv 1 (Equiv.refl ℤ) hfinv zero_le_one
noncomputable def P : H →L[ℂ] H := T g 1 (Equiv.subRight (1 : ℤ)) hg zero_le_one

lemma U_apply (x : H) (n : ℤ) : (U x) n = x (n - 1) := by simp [U]
lemma V_apply (x : H) (n : ℤ) : (V x) n = x (n + 1) := by simp [V]
lemma Q_apply (x : H) (n : ℤ) : (Q x) n = f n * x n := rfl
lemma Qi_apply (x : H) (n : ℤ) : (Qi x) n = finv n * x n := rfl
lemma P_apply (x : H) (n : ℤ) : (P x) n = g n * x (n - 1) := rfl

lemma ext_H {x y : H} (h : ∀ n, x n = y n) : x = y := Subtype.ext (funext h)

noncomputable def Qu : (H →L[ℂ] H)ˣ where
  val := Q
  inv := Qi
  val_inv := by
    ext1 x; apply ext_H; intro n
    simp only [ContinuousLinearMap.mul_apply, Q_apply, Qi_apply, ContinuousLinearMap.one_apply, f, finv]; split_ifs <;> ring
  inv_val := by
    ext1 x; apply ext_H; intro n
    simp only [ContinuousLinearMap.mul_apply, Q_apply, Qi_apply, ContinuousLinearMap.one_apply, f, finv]; split_ifs <;> ring

lemma V_adj : V = ContinuousLinearMap.adjoint U := by
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  simp only [U_apply, V_apply]
  conv_rhs => rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
  simp

lemma U_unitary : U ∈ unitary (H →L[ℂ] H) := by
  have hUV : U * V = 1 := by
    ext1 x; apply ext_H; intro n; simp [U_apply, V_apply]
  have hVU : V * U = 1 := by
    ext1 x; apply ext_H; intro n; simp [U_apply, V_apply]
  have hs : star U = V := by rw [ContinuousLinearMap.star_eq_adjoint, ← V_adj]
  first
    | exact Unitary.mem_iff.mpr ⟨by rw [hs]; exact hVU, by rw [hs]; exact hUV⟩
    | exact unitary.mem_iff.mpr ⟨by rw [hs]; exact hVU, by rw [hs]; exact hUV⟩
    | exact ⟨by rw [hs]; exact hVU, by rw [hs]; exact hUV⟩

lemma inner_real_mul (c a b : ℂ) (hc : (starRingEnd ℂ) c = c) :
    inner ℂ (c * a) b = inner ℂ a (c * b) := by
  simp only [RCLike.inner_apply, map_mul, hc]; ring

lemma f_conj (n : ℤ) : (starRingEnd ℂ) (f n) = f n := by
  unfold f; split_ifs
  · exact map_ofNat _ 2
  · exact map_one _

lemma Q_pos : Q.IsPositive := by
  rw [ContinuousLinearMap.isPositive_def]
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · show inner ℂ (Q x) y = inner ℂ x (Q y)
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
    congr 1; funext n
    rw [Q_apply, Q_apply]
    exact inner_real_mul _ _ _ (f_conj n)
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, lp.inner_eq_tsum]
    have hs : Summable fun n => inner ℂ ((Q x) n) (x n) := lp.summable_inner (Q x) x
    have hre : RCLike.re (∑' n, inner ℂ ((Q x) n) (x n)) =
        ∑' n, RCLike.re (inner ℂ ((Q x) n) (x n)) := by
      simpa using (Complex.reCLM.map_tsum hs)
    rw [hre]
    refine tsum_nonneg fun n => ?_
    rw [Q_apply, RCLike.inner_apply]
    unfold f
    split_ifs <;> simp [Complex.mul_re] <;> nlinarith [sq_nonneg (x n).re, sq_nonneg (x n).im]

lemma P_eq : Q * U * Qi = P := by
  ext1 x; apply ext_H; intro n
  simp only [ContinuousLinearMap.mul_apply, Q_apply, U_apply, Qi_apply, P_apply, g]; ring

lemma norm_P : ‖P‖ = 1 := by
  refine le_antisymm (norm_T_le _ _ _ _ _) ?_
  set x0 : H := lp.single 2 (-5) (1 : ℂ)
  have hx0 : ‖x0‖ = 1 := by simp [x0, lp.norm_single]
  have hv : (P x0) (-4) = 1 := by
    rw [P_apply]; simp [g, f, finv, x0, lp.single_apply]
  calc (1 : ℝ) = ‖(P x0) (-4)‖ := by rw [hv]; simp
    _ ≤ ‖P x0‖ := lp.norm_apply_le_norm (by norm_num) _ _
    _ ≤ ‖P‖ * ‖x0‖ := P.le_opNorm x0
    _ = ‖P‖ := by rw [hx0, mul_one]

lemma not_comm : ¬ Commute Q U := by
  intro h
  have h' := congrArg (fun A : H →L[ℂ] H => (A (lp.single 2 0 (1 : ℂ))) 1) h.eq
  norm_num [ContinuousLinearMap.mul_apply, Q_apply, U_apply, f, lp.single_apply] at h'

theorem disproof : ¬ (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : H →L[ℂ] H) (Q : (H →L[ℂ] H)ˣ),
    U ∈ unitary (H →L[ℂ] H) → (Q : H →L[ℂ] H).IsPositive →
    ‖(Q : H →L[ℂ] H) * U * ((Q⁻¹ : (H →L[ℂ] H)ˣ) : H →L[ℂ] H)‖ = 1 →
    Commute (Q : H →L[ℂ] H) U) := by
  intro hall
  exact not_comm (hall H U Qu U_unitary Q_pos (by
    show ‖Q * U * Qi‖ = 1
    rw [P_eq, norm_P]))

end MO415349

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_415349.main) := MO415349.disproof
