import OMAStatements.S_mo_447898
import Mathlib

open OMA.S_mo_447898
namespace FPSol
noncomputable def v (z : ℂ) : ℕ → ℂ
| 0 => 1
| 1 => 0
| n+2 => ((z + n) * v z n) / weight n

private theorem recEq (z : ℂ) (n : ℕ) : weight n * v z (n+2) = (z+n) * v z n := by
  have h : weight n ≠ 0 := by unfold weight; exact Complex.ofReal_ne_zero.mpr (by positivity)
  rw [v]; field_simp

end FPSol
open FPSol

theorem OMA.solution : type_of% @OMA.S_mo_447898.main := by
  intro z hz
  let q := fun n => ‖v z n‖ ^ 2
  let U := fun n : ℕ => (n : ℝ) * q n
  let c := (1 - 2*z.re)/2
  have hc : 0 < c := by dsimp [c]; linarith
  obtain ⟨N, hN⟩ := exists_nat_ge ((Complex.normSq z + c)/c)
  have hstep (n : ℕ) (hn : N ≤ n) : c * q n ≤ U n - U (n+2) := by
    have hlarge : Complex.normSq z + c ≤ (n : ℝ) * c := (div_le_iff₀ hc).mp (hN.trans (by exact_mod_cast hn))
    have he := congrArg Complex.normSq (FPSol.recEq z n)
    rw [Complex.normSq_mul, Complex.normSq_mul] at he
    have hw : Complex.normSq (weight n) = ((n:ℝ)+2)*(n+1) := by
      rw [weight, Complex.normSq_ofReal, ← sq, Real.sq_sqrt (by positivity)]
    have hzn : Complex.normSq (z+n) = (n:ℝ)^2 + 2*z.re*n + Complex.normSq z := by simp [Complex.normSq_apply]; ring
    rw [hw, hzn] at he
    simp only [← Complex.sq_norm (v z _)] at he
    change (((n:ℝ)+2)*(n+1))* q (n+2) = _ * q n at he
    dsimp only [U]; push_cast
    have hnon : 0 ≤ q n := sq_nonneg _
    apply le_of_mul_le_mul_right (a := (n:ℝ)+1) _ (by positivity)
    have hc' : 2*c = 1-2*z.re := by dsimp [c]; ring
    nlinarith [mul_nonneg (sub_nonneg.mpr hlarge) hnon, congrArg (fun t : ℝ => t * (n:ℝ) * q n) hc']
  have hsum : Summable q := by
    apply (summable_nat_add_iff N).mp
    let W := fun i => (U (i+N) + U (i+N+1))/c
    apply summable_of_sum_range_le (c := W 0) (fun i => sq_nonneg _)
    intro k
    calc ∑ i ∈ Finset.range k, q (i+N) ≤ ∑ i ∈ Finset.range k, (W i - W (i+1)) := by
           apply Finset.sum_le_sum; intro i hi
           dsimp only [W]; rw [← sub_div, le_div_iff₀ hc]
           have h := hstep (i+N) (by omega)
           rw [show i+1+N = i+N+1 by omega, show i+N+1+1 = i+N+2 by omega]; linarith
         _ = W 0 - W k := Finset.sum_range_sub' W k
         _ ≤ W 0 := sub_le_self _ (by dsimp [W,U,q]; positivity)
  have heig (n : ℕ) : action (v z) n = z * v z n := by rw [action, FPSol.recEq]; ring
  refine ⟨v z, ⟨hsum, ?_⟩, ?_, heig⟩
  · simpa only [heig, norm_mul, mul_pow] using hsum.mul_left (‖z‖^2)
  · intro h; have he := congrFun h 0; simpa [v] using he
