import OMAStatements.S_mo_251752
import Mathlib

open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_251752.main := by
  constructor
  · intro k j X t ht L r hr a
    have ha : (∑ i, a i) = 1 := by simp [a]
    have hsplit (b : Fin k → ℝ) : (∑ i ∈ Finset.univ.erase j, b i) + b j = ∑ i, b i :=
      Finset.sum_erase_add _ _ (Finset.mem_univ _)
    have haz : L a = 0 := by
      rcases hr with hne | rfl
      · have hj : a j = 0 := by simp [a, Ne.symm hne]
        have hs : (∑ i ∈ Finset.univ.erase j, a i) = 1 := by
          linarith [hsplit a, ha, hj]
        have hz : 1 - ∑ i ∈ Finset.univ.erase j, a i = 0 := by linarith
        dsimp [L]
        rw [hz]
        simp
      · have he : (Finset.univ.erase j : Finset (Fin 1)) = ∅ := by
          ext i
          simp [Subsingleton.elim i j]
        dsimp [L]
        rw [he]
        simp
    refine ⟨fun i => by dsimp [a]; split <;> norm_num, ha, haz, ?_⟩
    intro b hb hs
    rw [haz]
    have hcoef : 0 ≤ 1 - ∑ i ∈ Finset.univ.erase j, b i := by
      linarith [hsplit b, hb j]
    exact intervalIntegral.integral_nonneg ht (fun s _ =>
      mul_nonneg hcoef (Finset.sum_nonneg fun i _ => sq_nonneg _))
  · refine ⟨fun i _ => if i = 0 then 1 else 0, fun _ => 0, 1, 0,
      by norm_num, fun i => continuous_const, continuous_const, ?_⟩
    rintro ⟨a, _, _, h⟩
    simpa [Finset.sum_erase_add] using h
