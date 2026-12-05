import OMAStatements.S_mo_89392
import Mathlib
open OMA.S_mo_89392
private lemma unitDir {d M : ℕ} [NeZero d] (g : Grid d M) : ‖dir g‖ = 1 := by
  classical
  unfold dir
  split_ifs with h
  · simp [EuclideanSpace.norm_single]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr h)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]
private lemma mesh {d M : ℕ} [NeZero d] (hm : Real.sqrt d < M) (x : E d) (hx : ‖x‖ = 1) :
    ∃ g : Grid d M, ‖dir g - x‖ ≤ 2 * Real.sqrt d / M := by
  classical
  have hM : 0 < (M : ℝ) := lt_of_le_of_lt (Real.sqrt_nonneg _) hm
  let k (i : Fin d) := ⌊(M : ℝ) * x i⌋
  have hk (i : Fin d) : k i ∈ Set.Icc (-(M : ℤ)) (M : ℤ) := by
    have h := PiLp.norm_apply_le x i
    rw [hx, Real.norm_eq_abs] at h
    have ha := abs_le.mp h
    constructor
    · apply Int.le_floor.mpr
      push_cast
      nlinarith [mul_nonneg hM.le (show 0 ≤ x i + 1 by linarith [ha.1])]
    · have h' := Int.floor_le ((M : ℝ) * x i)
      change ⌊(M : ℝ) * x i⌋ ≤ (M : ℤ)
      exact_mod_cast (show (⌊(M : ℝ) * x i⌋ : ℝ) ≤ M by nlinarith [mul_nonneg hM.le (show 0 ≤ 1 - x i by linarith [ha.2])])
  let g : Grid d M := fun i => ⟨k i, hk i⟩
  let y := raw g
  have hdif : ‖y - (M : ℝ) • x‖ ≤ Real.sqrt d := by
    rw [EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    calc
      _ ≤ ∑ _i : Fin d, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        change ‖((⌊(M : ℝ)*x i⌋ : ℤ) : ℝ) - (M : ℝ)*x i‖ ^ 2 ≤ 1
        rw [Real.norm_eq_abs, sq_abs]
        have h1 := Int.floor_le ((M : ℝ)*x i)
        have h2 := Int.lt_floor_add_one ((M : ℝ)*x i)
        have hb : |(⌊(M : ℝ)*x i⌋ : ℝ) - M*x i| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        simpa [sq_abs] using (pow_le_pow_left₀ (abs_nonneg _) hb 2)
      _ = _ := by simp
  have hMx : ‖(M : ℝ) • x‖ = M := by simp [norm_smul, hx]
  have hy : y ≠ 0 := by
    intro hz
    rw [hz, zero_sub, norm_neg, hMx] at hdif
    linarith
  have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hu : dir g = ‖y‖⁻¹ • y := if_neg hy
  have hrec : ‖y‖ • dir g = y := by rw [hu, smul_smul, mul_inv_cancel₀ hny.ne', one_smul]
  refine ⟨g, (le_div_iff₀ hM).mpr ?_⟩
  have h1 := abs_norm_sub_norm_le y ((M : ℝ) • x)
  rw [hMx] at h1
  have h2 : ‖(M : ℝ) • dir g - y‖ ≤ Real.sqrt d := by
    rw [show (M : ℝ) • dir g - y = (M - ‖y‖) • dir g by rw [sub_smul, hrec]]
    rw [norm_smul, unitDir, mul_one, Real.norm_eq_abs, abs_sub_comm]
    exact h1.trans hdif
  have h3 := dist_triangle ((M : ℝ) • dir g) y ((M : ℝ) • x)
  simp only [dist_eq_norm] at h3
  rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hM] at h3
  rw [mul_comm]
  linarith only [h3,h2,hdif]
private lemma perturb {d : ℕ} (a b x : E d) (hx : ‖x‖ = 1) : inner ℝ x a ≤ inner ℝ x b + ‖a-b‖ := by
  have h := abs_real_inner_le_norm x (a-b)
  rw [hx, one_mul, inner_sub_right] at h
  linarith [(abs_le.mp h).2]
theorem OMA.solution : type_of% @OMA.S_mo_89392.main := by
  classical
  intro d n M _ _ _ _ h₁ h₂ h₃ h₄ hm
  obtain ⟨p, _, hp⟩ := Finset.exists_max_image Finset.univ (score (d:=d) (n:=n) (M:=M)) Finset.univ_nonempty
  refine ⟨p, fun q => hp q (Finset.mem_univ _), fun i => unitDir _, ?_⟩
  intro c t hc ht x hx
  choose q hq using fun i => mesh hm (c i) (hc i)
  have low : t - 2 * Real.sqrt d / M ≤ score q := by
    apply Finset.le_inf'
    intro g _
    obtain ⟨i, hi⟩ := ht (dir g) (unitDir g)
    refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ i))
    have h := perturb (c i) (dir (q i)) (dir g) (unitDir g)
    rw [norm_sub_rev] at h
    linarith [hq i]
  obtain ⟨g,hg⟩ := mesh hm x hx
  let f := fun i => inner ℝ (dir g) (dir (p i))
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have upper : score p ≤ f i := by
    apply le_trans (Finset.inf'_le _ (Finset.mem_univ g))
    exact Finset.sup'_le _ _ hi
  refine ⟨i, ?_⟩
  have h := perturb (dir g) x (dir (p i)) (unitDir _)
  rw [real_inner_comm (dir g), real_inner_comm x] at h
  dsimp [f] at upper
  have hh := low.trans ((hp q (Finset.mem_univ _)).trans upper)
  rw [show 4 * Real.sqrt d / M = 2 * Real.sqrt d / M + 2 * Real.sqrt d / M by ring]
  linarith only [hh,h,hg]
