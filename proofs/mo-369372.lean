import OMAStatements.S_mo_369372
import Mathlib

-- Weierstrass M-test on each interval `[t₀ - 1, t₀ + 1]`: for all but finitely many `n`,
-- `|t - n T| ≥ |n| T / 2` there, so `|f (t - n T)| ≤ C (|n| T / 2)^(-p)`, which is summable
-- over `ℤ` because `p > 1`.

namespace OMA.P369372

theorem term_bound {T C p A t y : ℝ} {f : ℝ → ℝ} (hT : 0 < T) (hp : 1 < p) (hC : ∀ x : ℝ, |x| ^ p * |f x| ≤ C)
    (hA : 1 ≤ A) (ht : |t| ≤ A) (hn : 2 * A ≤ |y| * T) :
    |f (t - y * T)| ≤ C * (|y| * T / 2) ^ (-p) := by
  have hm : 0 < |y| * T / 2 := by linarith
  have hy : |y| * T / 2 ≤ |t - y * T| := by
    have h1 : |y * T| ≤ |t - y * T| + |t| := by
      have := abs_sub (y * T) (t - y * T)
      have e : y * T - (t - y * T) = 2 * (y * T) - t := by ring
      have := abs_sub_abs_le_abs_sub (y * T) t
      have e2 : |t - y * T| = |y * T - t| := abs_sub_comm _ _
      linarith
    have h2 : |y * T| = |y| * T := by
      rw [abs_mul]
      congr 1
      exact abs_of_pos hT
    linarith
  have hpow : (|y| * T / 2) ^ p ≤ |t - y * T| ^ p :=
    Real.rpow_le_rpow hm.le hy (by linarith)
  have hpos : 0 < (|y| * T / 2) ^ p := Real.rpow_pos_of_pos hm p
  rw [Real.rpow_neg hm.le, ← div_eq_mul_inv, le_div_iff₀ hpos]
  calc |f (t - y * T)| * (|y| * T / 2) ^ p ≤ |f (t - y * T)| * |t - y * T| ^ p :=
        mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
    _ = |t - y * T| ^ p * |f (t - y * T)| := mul_comm _ _
    _ ≤ C := hC _

theorem summable_u {T C p : ℝ} (hT : 0 < T) (hp : 1 < p) :
    Summable (fun n : ℤ => C * (|(n : ℝ)| * T / 2) ^ (-p)) := by
  have h := ((Real.summable_abs_int_rpow hp).mul_left (C * (T / 2) ^ (-p)))
  refine h.congr fun n => ?_
  rw [mul_div_assoc, Real.mul_rpow (abs_nonneg _) (by positivity)]
  ring

theorem eventually_big {T A : ℝ} (hT : 0 < T) :
    ∀ᶠ n : ℤ in Filter.cofinite, 2 * A ≤ |(n : ℝ)| * T := by
  rw [Filter.eventually_cofinite]
  refine (Set.finite_Icc (-⌈2 * A / T⌉) ⌈2 * A / T⌉).subset ?_
  intro n hn
  simp only [Set.mem_ofPred_eq, not_le] at hn
  have h1 : |(n : ℝ)| < 2 * A / T := by rw [lt_div_iff₀ hT]; exact hn
  have h2 : |(n : ℝ)| ≤ (⌈2 * A / T⌉ : ℝ) := h1.le.trans (Int.le_ceil _)
  rw [abs_le] at h2
  constructor
  · exact_mod_cast h2.1
  · exact_mod_cast h2.2

end OMA.P369372

open OMA.P369372 in
theorem OMA.solution : type_of% @OMA.S_mo_369372.main := by
  intro T hT f hf p hp C hC
  rw [continuous_iff_continuousAt]
  intro t₀
  set A : ℝ := |t₀| + 1 with hAdef
  have hA : 1 ≤ A := by linarith [abs_nonneg t₀]
  set s : Set ℝ := Set.Icc (t₀ - 1) (t₀ + 1)
  have hs : ∀ t ∈ s, |t| ≤ A := by
    intro t ht
    rw [abs_le]
    obtain ⟨h1, h2⟩ := ht
    constructor <;> linarith [abs_le.mp (le_refl |t₀|)]
  have hU := tendstoUniformlyOn_tsum_of_cofinite_eventually (f := fun (n : ℤ) (t : ℝ) => f (t - n * T))
    (summable_u (C := C) hT hp) (s := s)
    ((eventually_big (A := A) hT).mono fun n hn t ht => by
      rw [Real.norm_eq_abs]
      exact term_bound hT hp hC hA (hs t ht) hn)
  have hcont : ContinuousOn (fun t => ∑' n : ℤ, f (t - n * T)) s := by
    refine hU.continuousOn (Filter.Frequently.of_forall fun F => ?_)
    exact (continuous_finsetSum _ fun n _ => hf.comp (by fun_prop)).continuousOn
  exact hcont.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
