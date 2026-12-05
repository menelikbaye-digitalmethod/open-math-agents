import OMAStatements.S_mo_119025
import Mathlib

/-!
Counterexample: `A t = !![1 - e t, e t; e t, 1 - e t]` with `e t = (1/2)^(t+3)`. Each matrix is
positive and row stochastic with eigenvalues `1` and `s t = 1 - 2 e t`, so the minimum of the
second eigenvalues is `s 0 = 3/4`. Starting from `x 0 = (1, 0)`, the gap `x t 0 - x t 1` is
`∏ s u ≥ 1/2` for all `t`, so the trajectory never approaches a constant vector, whatever the
rate.
-/

namespace OMA.P119025

open OMA.S_mo_119025 Filter Matrix Polynomial
open scoped Topology Asymptotics

noncomputable def e (t : ℕ) : ℝ := (1 / 2 : ℝ) ^ (t + 3)

noncomputable def A (t : ℕ) : Matrix (Fin 2) (Fin 2) ℝ := !![1 - e t, e t; e t, 1 - e t]

noncomputable def s (t : ℕ) : ℝ := 1 - 2 * e t

noncomputable def xs : ℕ → Fin 2 → ℝ
  | 0 => ![1, 0]
  | t + 1 => A t *ᵥ xs t

lemma e_pos (t : ℕ) : 0 < e t := by unfold e; positivity

lemma e_le (t : ℕ) : e t ≤ 1 / 8 := by
  unfold e
  have := pow_le_pow_of_le_one (a := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    (show 3 ≤ t + 3 by omega)
  norm_num at this ⊢
  linarith

lemma charpoly_A (t : ℕ) :
    (A t).charpoly = (X - 1) * (X - C (s t)) := by
  rw [charpoly_fin_two]
  simp only [A, s, trace_fin_two, det_fin_two, of_apply, cons_val', cons_val_zero, cons_val_one,
    empty_val', cons_val_fin_one]
  simp only [map_sub, map_add, map_mul, map_one, map_ofNat]
  ring

lemma second (t : ℕ) : SecondModulus (A t) (s t) := by
  refine ⟨X - C ((s t : ℝ) : ℂ), ?_, ?_⟩
  · rw [charpoly_A]
    simp [Polynomial.map_mul, Polynomial.map_sub]
  · have hs : 0 < s t := by unfold s; linarith [e_le t]
    constructor
    · refine ⟨(s t : ℂ), by simp, ?_⟩
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    · rintro r ⟨z, hz, rfl⟩
      have : z = (s t : ℂ) := by
        simpa [sub_eq_zero] using hz
      subst this
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]

lemma gap_step (t : ℕ) : xs (t + 1) 0 - xs (t + 1) 1 = s t * (xs t 0 - xs t 1) := by
  simp [xs, A, s, mulVec, dotProduct, Fin.sum_univ_two]
  ring

lemma gap (t : ℕ) :
    1 / 2 + (1 / 2 : ℝ) ^ (t + 1) ≤ xs t 0 - xs t 1 ∧ xs t 0 - xs t 1 ≤ 1 := by
  induction t with
  | zero => norm_num [xs]
  | succ t ih =>
    rw [gap_step]
    obtain ⟨h1, h2⟩ := ih
    have he : e t = (1 / 2 : ℝ) ^ (t + 1) / 4 := by unfold e; ring
    have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (t + 1) := by positivity
    have hp2 : (1 / 2 : ℝ) ^ (t + 1 + 1) = (1 / 2 : ℝ) ^ (t + 1) / 2 := by ring
    rw [hp2]
    have hle := e_le t
    unfold s
    rw [he] at hle ⊢
    constructor <;> nlinarith

end OMA.P119025

open OMA.P119025 Matrix Filter in
theorem OMA.solution : type_of% @OMA.S_mo_119025.main := by
  rintro ⟨rate, hrate, h⟩
  have hstoch : ∀ t, A t ∈ rowStochastic ℝ (Fin 2) := by
    intro t
    rw [mem_rowStochastic_iff_sum]
    have := e_pos t
    have := e_le t
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [A] <;> linarith
    · fin_cases i <;> simp [A, Fin.sum_univ_two]
  have hprim : ∀ t, ∃ k : ℕ, 0 < k ∧ ∀ i j, 0 < (A t ^ k) i j := by
    intro t
    refine ⟨1, one_pos, fun i j => ?_⟩
    have := e_pos t
    have := e_le t
    rw [pow_one]
    fin_cases i <;> fin_cases j <;> simp [A] <;> linarith
  have hsec : ∀ t, OMA.S_mo_119025.SecondModulus (A t) (s t) ∧ s t < 1 := by
    intro t
    exact ⟨second t, by unfold s; linarith [e_pos t]⟩
  have hleast : IsLeast (Set.range s) (3 / 4) := by
    refine ⟨⟨0, by norm_num [s, e]⟩, ?_⟩
    rintro _ ⟨t, rfl⟩
    have := e_le t
    unfold s
    linarith
  obtain ⟨c, hc⟩ := h 2 A xs s (3 / 4) hstoch hprim hsec hleast (fun t => rfl)
  have hr := hrate (3 / 4) ⟨by norm_num, by norm_num⟩
  have t0 := (hc 0).trans_tendsto hr
  have t1 := (hc 1).trans_tendsto hr
  have hd := t0.sub t1
  rw [sub_zero] at hd
  obtain ⟨t, ht⟩ := (hd.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  have := (gap t).1
  have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (t + 1) := by positivity
  linarith
