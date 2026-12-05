import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R2_H1_R1
import Mathlib

/-! A large correlation forces a positive sum on one of the specified fibres. -/

-- Original proof by @jacksundaynature.

open Finset in
theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R2_H1_R1.H2 := by
  classical
  intro S m p f ψ z t ht hsum hz hlarge
  by_contra! hsmall
  let F (c : Option (Fin m)) := ∑ x ∈ S.filter (fun x => p x = c), f x
  let n (i : Fin m) : ℝ := (S.filter (fun x => p x = some i)).card
  have hF : F none + ∑ i : Fin m, F (some i) = 0 := by
    rw [← Fintype.sum_option, ← hsum]
    exact sum_fiberwise S p f
  have hn : ∑ i : Fin m, n i ≤ S.card := by
    have h := card_eq_sum_card_fiberwise (s := S) (t := (univ : Finset (Option (Fin m))))
      (f := p) (fun x _ => mem_univ _)
    rw [Fintype.sum_option] at h
    have hle : (∑ i : Fin m, (S.filter (fun x => p x = some i)).card) ≤ S.card := by omega
    dsimp only [n]
    exact_mod_cast hle
  let u := ∑ x ∈ S, (f x : ℂ) * ψ x
  let v := ∑ x ∈ S, (f x : ℂ) * z (p x)
  have error : ‖u - v‖ ≤ ∑ x ∈ S, |f x| * ‖ψ x - z (p x)‖ := by
    dsimp only [u, v]
    rw [← sum_sub_distrib]
    exact (norm_sum_le _ _).trans (sum_le_sum fun x _ => by
      simp [← mul_sub, Complex.norm_real, Real.norm_eq_abs])
  have hv : ‖v‖ ≤ |F none| + ∑ i : Fin m, |F (some i)| := by
    have regroup : v = ∑ c : Option (Fin m), (F c : ℂ) * z c := by
      dsimp only [v]
      rw [← sum_fiberwise S p (fun x => (f x : ℂ) * z (p x))]
      refine sum_congr rfl fun c _ => ?_
      simp only [F, Complex.ofReal_sum, sum_mul]
      exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
    rw [regroup, ← Fintype.sum_option (f := fun c => |F c|)]
    exact (norm_sum_le _ _).trans (sum_le_sum fun c _ => by
      simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs] using
        mul_le_of_le_one_right (abs_nonneg (F c)) (hz c))
  have hbound : ∑ i : Fin m, |F (some i)| ≤ 2 * t * S.card + F none := by
    have h := sum_le_sum (s := (univ : Finset (Fin m))) fun i _ => show
        |F (some i)| ≤ 2 * t * n i - F (some i) from by
      have hi : F (some i) ≤ t * n i := hsmall i
      rw [abs_le]
      constructor <;> nlinarith [mul_nonneg ht (show 0 ≤ n i by positivity)]
    rw [sum_sub_distrib, ← mul_sum] at h
    linarith [mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 2 * t)]
  have htriangle : ‖u‖ ≤ ‖u - v‖ + ‖v‖ := by
    simpa using norm_add_le (u - v) v
  change _ + 2 * |F none| + _ < ‖u‖ at hlarge
  linarith [le_abs_self (F none)]
