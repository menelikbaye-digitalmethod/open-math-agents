import OMAStatements.S_mo_162399
import Mathlib

/-!
MathOverflow 162399. Write a product of transfer matrices as `[[p, q], [r, s]]`. Multiplying on
the left by `transfer t` with `|t| > 2` turns the first column `(p, r)` into `(t p - r, p)`, so the
inequality `|p| ≥ |r| + 1` (true for the identity) is preserved; multiplying on the right turns the
first row `(p, q)` into `(p t + q, -p)`, so `|p| ≥ |q| + 1` is preserved as well. For a nonempty
product `transfer t * P` the trace is `t p - r + q`, and
`|t p - r + q| ≥ |t| |p| - |r| - |q| > 2 |p| - |r| - |q| ≥ 2`.
-/

namespace OMA.MO162399

open OMA.S_mo_162399 Matrix

lemma transfer_mul (t : ℂ) (P : Matrix (Fin 2) (Fin 2) ℂ) :
    transfer t * P = !![t * P 0 0 - P 1 0, t * P 0 1 - P 1 1; P 0 0, P 0 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [transfer, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma mul_transfer (t : ℂ) (P : Matrix (Fin 2) (Fin 2) ℂ) :
    P * transfer t = !![P 0 0 * t + P 0 1, -P 0 0; P 1 0 * t + P 1 1, -P 1 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [transfer, Matrix.mul_apply, Fin.sum_univ_two]

/-- First column: `|p| ≥ |r| + 1`. -/
lemma col (ts : List ℂ) (h : ∀ t ∈ ts, 2 < ‖t‖) :
    ‖transferProduct ts 1 0‖ + 1 ≤ ‖transferProduct ts 0 0‖ := by
  induction ts with
  | nil => simp [transferProduct]
  | cons t ts ih =>
    have ht : 2 < ‖t‖ := h t (List.mem_cons_self)
    have ih' := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
    have e : transferProduct (t :: ts) = transfer t * transferProduct ts := by
      simp [transferProduct]
    rw [e, transfer_mul]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have h1 : ‖t * transferProduct ts 0 0‖ - ‖transferProduct ts 1 0‖ ≤
        ‖t * transferProduct ts 0 0 - transferProduct ts 1 0‖ := norm_sub_norm_le _ _
    rw [norm_mul] at h1
    have hp : 0 ≤ ‖transferProduct ts 1 0‖ := norm_nonneg _
    nlinarith [norm_nonneg (transferProduct ts 0 0)]

/-- First row: `|p| ≥ |q| + 1`. -/
lemma row (ts : List ℂ) (h : ∀ t ∈ ts, 2 < ‖t‖) :
    ‖transferProduct ts 0 1‖ + 1 ≤ ‖transferProduct ts 0 0‖ := by
  induction ts using List.reverseRecOn with
  | nil => simp [transferProduct]
  | append_singleton ts t ih =>
    have ht : 2 < ‖t‖ := h t (by simp)
    have ih' := ih (fun s hs => h s (by simp [hs]))
    have e : transferProduct (ts ++ [t]) = transferProduct ts * transfer t := by
      simp [transferProduct]
    rw [e, mul_transfer]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, norm_neg]
    have h1 : ‖transferProduct ts 0 0 * t‖ - ‖transferProduct ts 0 1‖ ≤
        ‖transferProduct ts 0 0 * t + transferProduct ts 0 1‖ := by
      have := norm_sub_norm_le (transferProduct ts 0 0 * t) (-transferProduct ts 0 1)
      rw [norm_neg, sub_neg_eq_add] at this
      exact this
    rw [norm_mul] at h1
    have hq : 0 ≤ ‖transferProduct ts 0 1‖ := norm_nonneg _
    nlinarith [norm_nonneg (transferProduct ts 0 0)]

end OMA.MO162399

open OMA.S_mo_162399 OMA.MO162399 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_162399.main := by
  constructor
  · intro t
    simp [transfer, Matrix.det_fin_two]
  · intro ts hne hts
    obtain ⟨t, ts', rfl⟩ := List.exists_cons_of_ne_nil hne
    have ht : 2 < ‖t‖ := hts t (List.mem_cons_self)
    have hrest : ∀ s ∈ ts', 2 < ‖s‖ := fun s hs => hts s (List.mem_cons_of_mem _ hs)
    have hc := col ts' hrest
    have hr := row ts' hrest
    have e : transferProduct (t :: ts') = transfer t * transferProduct ts' := by
      simp [transferProduct]
    rw [e, transfer_mul, Matrix.trace_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have h1 : ‖t * transferProduct ts' 0 0‖ - ‖transferProduct ts' 1 0 - transferProduct ts' 0 1‖ ≤
        ‖t * transferProduct ts' 0 0 - (transferProduct ts' 1 0 - transferProduct ts' 0 1)‖ :=
      norm_sub_norm_le _ _
    have h2 : ‖transferProduct ts' 1 0 - transferProduct ts' 0 1‖ ≤
        ‖transferProduct ts' 1 0‖ + ‖transferProduct ts' 0 1‖ := norm_sub_le _ _
    rw [norm_mul] at h1
    have e2 : t * transferProduct ts' 0 0 - transferProduct ts' 1 0 + transferProduct ts' 0 1 =
        t * transferProduct ts' 0 0 - (transferProduct ts' 1 0 - transferProduct ts' 0 1) := by
      ring
    rw [e2]
    have hp1 : 1 ≤ ‖transferProduct ts' 0 0‖ := by
      linarith [norm_nonneg (transferProduct ts' 1 0)]
    nlinarith [norm_nonneg (transferProduct ts' 1 0), norm_nonneg (transferProduct ts' 0 1)]
