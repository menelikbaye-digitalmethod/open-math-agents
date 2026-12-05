import OMAStatements.S_mo_434223
import Mathlib

open OMA.S_mo_434223

private theorem dir_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {m n : WithTop ℕ∞} (hf : ContDiff ℝ n f) (h : m + 1 ≤ n) (v : E) :
    ContDiff ℝ m (direction v f) := by
  exact (hf.fderiv_right h).clm_apply contDiff_const

private theorem dir_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ 2 f) (v w : E) :
    direction v (direction w f) = direction w (direction v f) := by
  funext x
  have HD := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
  have he (a : E) : HasFDerivAt (direction a f)
      ((ContinuousLinearMap.apply ℝ ℝ a).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ a).hasFDerivAt.comp x HD.hasFDerivAt
  simp only [direction, (he w).fderiv, (he v).fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply]
  exact hf.contDiffAt.isSymmSndFDerivAt (by simp) v w

private theorem spatial {N : ℕ} {f : ℝ × Space N → ℝ} (hf : Differentiable ℝ f)
    (t : ℝ) (v : Space N) :
    direction v (fun y => f (t, y)) = fun y => direction (0, v) f (t, y) := by
  funext y
  have hg : HasFDerivAt (fun y : Space N => (t, y))
      ((0 : Space N →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _)) y :=
    (hasFDerivAt_const (𝕜 := ℝ) t y).prodMk (hasFDerivAt_id y)
  exact congrArg (fun A : Space N →L[ℝ] ℝ => A v) ((hf (t, y)).hasFDerivAt.comp y hg).fderiv

private theorem temporal {N : ℕ} {f : ℝ × Space N → ℝ} (hf : Differentiable ℝ f)
    (x : Space N) (t : ℝ) :
    HasDerivAt (fun s => f (s, x)) (direction (1, 0) f (t, x)) t := by
  have hg : HasFDerivAt (fun s : ℝ => (s, x))
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] Space N)) t :=
    (hasFDerivAt_id t).prodMk (hasFDerivAt_const (𝕜 := ℝ) x t)
  exact ((hf (t, x)).hasFDerivAt.comp t hg).hasDerivAt

theorem OMA.solution : type_of% @OMA.S_mo_434223.main := by
  intro N hN F hf hp he x
  dsimp only
  let a : ℝ × Space N := (1, 0)
  let b (i : Fin N) : ℝ × Space N := (0, basis i)
  have h2 (v : ℝ × Space N) : ContDiff ℝ 2 (direction v F) :=
    dir_smooth hf (by norm_num) v
  have h1 (v w : ℝ × Space N) : ContDiff ℝ 1 (direction v (direction w F)) :=
    dir_smooth (h2 w) (by norm_num) v
  have hd := hf.differentiable (by norm_num)
  have hs (t : ℝ) : lap (fun y => F (t, y)) x =
      ∑ i, direction (b i) (direction (b i) F) (t, x) := by
    unfold lap
    apply Finset.sum_congr rfl
    intro i _
    rw [spatial hd, spatial ((h2 (b i)).differentiable (by norm_num))]
  have hφ : (fun y => deriv (fun t => F (t, y)) 0) = fun y => direction a F (0, y) := by
    funext y
    exact (temporal hd y 0).deriv
  have hlap : lap (fun y => direction a F (0, y)) x =
      ∑ i, direction a (direction (b i) (direction (b i) F)) (0, x) := by
    unfold lap
    apply Finset.sum_congr rfl
    intro i _
    rw [spatial ((h2 a).differentiable (by norm_num)),
      spatial ((h1 (b i) a).differentiable (by norm_num))]
    change direction (b i) (direction (b i) (direction a F)) (0, x) = _
    rw [dir_comm (hf.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)) (b i) a,
      dir_comm (h2 (b i)) (b i) a]
  have hsum : HasDerivAt (fun t : ℝ => ∑ i, direction (b i) (direction (b i) F) (t, x))
      (∑ i, direction a (direction (b i) (direction (b i) F)) (0, x)) 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    exact temporal ((h1 (b i) (b i)).differentiable (by norm_num)) x 0
  have hpow := (temporal hd x 0).rpow_const (p := exponent N) (Or.inl (ne_of_gt (hp (0, x))))
  have hh := hsum.add hpow
  have hz : (fun t : ℝ => (∑ i, direction (b i) (direction (b i) F) (t, x)) + F (t, x) ^ exponent N) = fun _ => 0 := by
    funext t
    rw [← hs]
    exact he t x
  have hzero : (∑ i, direction a (direction (b i) (direction (b i) F)) (0, x)) +
      direction a F (0, x) * exponent N * F (0, x) ^ (exponent N - 1) = 0 := by
    calc
      _ = deriv (fun t : ℝ => (∑ i, direction (b i) (direction (b i) F) (t, x)) + F (t, x) ^ exponent N) 0 := hh.deriv.symm
      _ = 0 := by rw [hz, deriv_const]
  rw [hφ, hlap]
  have hφx := congrFun hφ x
  rw [← hφx] at hzero
  simpa [mul_assoc, mul_comm, mul_left_comm] using hzero
