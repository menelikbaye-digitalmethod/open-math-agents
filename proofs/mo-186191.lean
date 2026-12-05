import OMAStatements.S_mo_186191
import Mathlib
open MeasureTheory ProbabilityTheory
open scoped BigOperators
theorem OMA.solution : type_of% @OMA.S_mo_186191.main := by
  classical
  intro Ω _ μ _ X Z s hs hz
  let f (i : ℕ) (w : Ω) := Z w * X i w
  let d (a : ↥s) := ({a.val} : Set Ω).indicator (fun _ => (1 : ℝ))
  have hd (a : ↥s) : MemLp (d a) 2 μ := MemLp.indicator (hs _ a.property) (memLp_const 1)
  let g (i : ℕ) (a : ↥s) (w : Ω) := f i a * d a w
  have hg (i : ℕ) (a : ↥s) : MemLp (g i a) 2 μ := (hd a).const_mul _
  have he (i : ℕ) : (fun w => ∑ a, g i a w) =ᵐ[μ] f i := by
    filter_upwards [hz] with w hw
    by_cases h : w ∈ s
    · let b : ↥s := ⟨w,h⟩
      rw [Finset.sum_eq_single b]
      · simp [g,d,b]
      · intro a _ hab
        have hn : w ≠ a.val := fun e => hab (Subtype.ext e.symm)
        simp [g,d,hn]
      · simp
    · have z : Z w = 0 := by by_contra hn; exact h (hw hn)
      have hn (a : ↥s) : w ≠ a.val := fun e => h (e ▸ a.property)
      simp [g,d,hn,f,z]
  have hf (i : ℕ) : MemLp (f i) 2 μ := (memLp_finsetSum _ (fun a _ => hg i a)).ae_eq (he i)
  refine ⟨hf, ?_⟩
  intro m
  let A : Matrix (Fin m) (↥s) ℝ := Matrix.of fun i a => f i a
  let B : Matrix (↥s) (Fin m) ℝ := Matrix.of fun a j => covariance (d a) (f j) μ
  have eq : (Matrix.of fun i j : Fin m => covariance (f i) (f j) μ) = A * B := by
    ext i j
    change covariance (f i) (f j) μ = ∑ a : ↥s, f i a * covariance (d a) (f j) μ
    calc
      _ = covariance (fun w => ∑ a, g i a w) (f j) μ := by
        unfold covariance
        rw [integral_congr_ae (he i)]
        apply integral_congr_ae
        filter_upwards [he i] with w hw
        rw [hw]
      _ = _ := by rw [covariance_fun_sum_left (hg i) (hf j)]; simp [g,covariance_const_mul_left]
  change (Matrix.of fun i j : Fin m => covariance (f i) (f j) μ).rank ≤ s.card
  rw [eq]
  simpa using (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_card_width A)