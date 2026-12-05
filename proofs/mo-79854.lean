import OMAStatements.S_mo_79854
import Mathlib

open OMA.S_mo_79854 MeasureTheory Filter
open scoped Topology

private lemma entry_pow_bounds {n : ℕ} {D : ℝ} (hD : 0 ≤ D)
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (h0 : ∀ i j, 0 ≤ A i j)
    (hU : ∀ i j, A i j ≤ D / ((n + 1 : ℕ) : ℝ)) :
    ∀ k i j, 0 ≤ (A ^ (k + 1)) i j ∧ (A ^ (k + 1)) i j ≤ D ^ (k + 1) / ((n + 1 : ℕ) : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro i j
    rw [pow_one, pow_one]
    exact ⟨h0 i j, hU i j⟩
  | succ k ih =>
    intro i j
    rw [pow_succ, Matrix.mul_apply]
    refine ⟨Finset.sum_nonneg fun m _ => mul_nonneg (ih i m).1 (h0 m j), ?_⟩
    have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    calc
      ∑ m : Fin (n + 1), (A ^ (k + 1)) i m * A m j
        ≤ ∑ _m : Fin (n + 1), (D ^ (k + 1) / ((n + 1 : ℕ) : ℝ)) * (D / ((n + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun m _ => ?_
          exact mul_le_mul (ih i m).2 (hU m j) (h0 m j) (by positivity)
      _ = ((n + 1 : ℕ) : ℝ) * ((D ^ (k + 1) / ((n + 1 : ℕ) : ℝ)) * (D / ((n + 1 : ℕ) : ℝ))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = D ^ (k + 2) / ((n + 1 : ℕ) : ℝ) := by
          have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := hn.ne'
          field_simp [hne]
          ring

theorem OMA.solution : type_of% @OMA.S_mo_79854.main := by
  intro X _ Ω _ μ _ sample D hD diam p hint
  have hpoint : ∀ (n : ℕ) (ω : Ω),
      0 ≤ ((scaled (sample ω) (n + 1)) ^ (p + 1)).trace / ((n + 1 : ℕ) : ℝ) ∧
      ((scaled (sample ω) (n + 1)) ^ (p + 1)).trace / ((n + 1 : ℕ) : ℝ) ≤
        D ^ (p + 1) / ((n + 1 : ℕ) : ℝ) := by
    intro n ω
    have hn : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hpow := entry_pow_bounds hD (A := scaled (sample ω) (n + 1))
      (fun i j => div_nonneg dist_nonneg hn.le)
      (fun i j => div_le_div_of_nonneg_right (diam _ _) hn.le) p
    refine ⟨div_nonneg (Finset.sum_nonneg fun i _ => (hpow i i).1) hn.le, ?_⟩
    have htr : ((scaled (sample ω) (n + 1)) ^ (p + 1)).trace ≤ D ^ (p + 1) := by
      calc
        ((scaled (sample ω) (n + 1)) ^ (p + 1)).trace
          = ∑ i : Fin (n + 1), ((scaled (sample ω) (n + 1)) ^ (p + 1)) i i := rfl
        _ ≤ ∑ _i : Fin (n + 1), D ^ (p + 1) / ((n + 1 : ℕ) : ℝ) :=
          Finset.sum_le_sum fun i _ => (hpow i i).2
        _ = ((n + 1 : ℕ) : ℝ) * (D ^ (p + 1) / ((n + 1 : ℕ) : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
        _ = D ^ (p + 1) := mul_div_cancel₀ _ hn.ne'
    exact div_le_div_of_nonneg_right htr hn.le
  have hlim : Tendsto (fun n : ℕ => D ^ (p + 1) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  refine squeeze_zero
    (fun n => integral_nonneg fun ω => (hpoint n ω).1)
    (fun n => ?_)
    hlim
  calc
    ∫ ω, ((scaled (sample ω) (n + 1)) ^ (p + 1)).trace / ((n + 1 : ℕ) : ℝ) ∂μ
      ≤ ∫ _ω, D ^ (p + 1) / ((n + 1 : ℕ) : ℝ) ∂μ :=
        integral_mono (hint n) (integrable_const _) fun ω => (hpoint n ω).2
    _ = D ^ (p + 1) / ((n + 1 : ℕ) : ℝ) := by
        simp [integral_const]
