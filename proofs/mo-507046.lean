import OMAStatements.S_mo_507046
import Mathlib

open OMA.S_mo_507046
open scoped ContDiff

private lemma radiusSq_update {n : ℕ} (x : Point n) (i : Fin n) (t : ℝ) :
    radiusSq (Function.update x i (x i + t)) = radiusSq x + 2 * x i * t + t ^ 2 := by
  unfold radiusSq
  have h1 : ∑ j : Fin n, Function.update x i (x i + t) j ^ 2 =
      (x i + t) ^ 2 + ∑ j ∈ Finset.univ.erase i, x j ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have h2 : ∑ j : Fin n, x j ^ 2 = x i ^ 2 + ∑ j ∈ Finset.univ.erase i, x j ^ 2 :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  rw [h1, h2]
  ring

private lemma iteratedDeriv_two_quad (c₀ c₁ c₂ : ℝ) :
    iteratedDeriv 2 (fun t : ℝ => c₀ + c₁ * t + c₂ * t ^ 2) 0 = 2 * c₂ := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have h1 : deriv (fun t : ℝ => c₀ + c₁ * t + c₂ * t ^ 2) = fun t : ℝ => c₁ + 2 * c₂ * t := by
    funext t
    have hB : HasDerivAt (fun s : ℝ => c₀ + c₁ * s) c₁ t := by
      simpa using ((hasDerivAt_id t).const_mul c₁).const_add c₀
    have hC : HasDerivAt (fun s : ℝ => c₂ * s ^ 2) (2 * c₂ * t) t := by
      have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have hmul := hp.const_mul c₂
      have hval : c₂ * (2 * t) = 2 * c₂ * t := by ring
      rwa [hval] at hmul
    exact (hB.add hC).deriv
  rw [h1]
  have hd2 : HasDerivAt (fun s : ℝ => c₁ + 2 * c₂ * s) (2 * c₂) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * c₂)).const_add c₁
  exact hd2.deriv

private lemma ellipticOp_affine_radiusSq {n : ℕ} (a c d : ℝ) (x : Point n) :
    ellipticOp a (fun y => c + d * radiusSq y) x = -2 * a * d * (n : ℝ) := by
  unfold ellipticOp
  have hterm : ∀ i : Fin n,
      iteratedDeriv 2 (fun t : ℝ => c + d * radiusSq (Function.update x i (x i + t))) 0 = 2 * d := by
    intro i
    have hfun : (fun t : ℝ => c + d * radiusSq (Function.update x i (x i + t))) =
        fun t : ℝ => (c + d * radiusSq x) + (2 * d * x i) * t + d * t ^ 2 := by
      funext t
      rw [radiusSq_update]
      ring
    rw [hfun, iteratedDeriv_two_quad]
  simp_rw [hterm]
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_507046.main := by
  intro n _ a b ha hab
  have hb : 0 < b := lt_trans ha hab
  have hb_ne : b ≠ 0 := ne_of_gt hb
  let u : Point n → ℝ := fun x => 0 + 1 * radiusSq x
  let v : Point n → ℝ := fun x => (1 - a / b) + (a / b) * radiusSq x
  refine ⟨u, v, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hrad : ContDiff ℝ ∞ (radiusSq (n := n)) :=
      ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).pow 2
    exact contDiff_const.add (contDiff_const.mul hrad)
  · have hrad : ContDiff ℝ ∞ (radiusSq (n := n)) :=
      ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).pow 2
    exact contDiff_const.add (contDiff_const.mul hrad)
  · intro x _
    have hr0 : 0 ≤ radiusSq x := Finset.sum_nonneg fun i _ => sq_nonneg (x i)
    have hratio : a / b < 1 := (div_lt_one hb).mpr hab
    have hratio0 : 0 ≤ a / b := by positivity
    constructor
    · dsimp only [u]; linarith
    · dsimp only [v]; nlinarith
  · intro x hx
    dsimp only [u, v]
    rw [hx]
    linarith
  · intro x _
    rw [ellipticOp_affine_radiusSq a 0 1 x, ellipticOp_affine_radiusSq b (1 - a / b) (a / b) x]
    have : -2 * b * (a / b) * (n : ℝ) = -2 * a * 1 * (n : ℝ) := by
      field_simp [hb_ne]
    linarith
  · refine ⟨0, ?_, ?_⟩
    · simp [radiusSq]
    · dsimp only [u, v]
      simp only [radiusSq, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero, mul_zero, add_zero]
      have hratio : a / b < 1 := (div_lt_one hb).mpr hab
      linarith
