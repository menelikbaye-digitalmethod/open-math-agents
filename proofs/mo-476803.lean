import OMAStatements.S_mo_476803
import Mathlib

-- Volume argument: for any norm on an n-dimensional space, a Haar measure gives
-- μ(B(0,2)) = 2^n μ(B(0,1)) with 0 < μ(B(0,1)) < ∞, so covering B(0,2) by k unit balls forces
-- 2^n ≤ k. For the sup norm on Fin n → ℝ, the 2^n balls of radius r centred at x + (±r, …, ±r)
-- cover B(x, 2r), so the same bound k works there.

namespace OMA.Proof_mo_476803

open MeasureTheory Metric

theorem lower (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (k : ℕ) (h : OMA.S_mo_476803.CoversWith E k) : 2 ^ Module.finrank ℝ E ≤ k := by
  borelize E
  let μ : Measure E := Measure.addHaar
  obtain ⟨S, hS, hcov⟩ := h 0 1 one_pos
  have h1 := measure_mono (μ := μ) hcov
  have h2 := measure_biUnion_finset_le (μ := μ) S (fun s => closedBall s 1)
  have e2 : μ (closedBall (0 : E) (2 * 1)) =
      ENNReal.ofReal ((2 * 1) ^ Module.finrank ℝ E) * μ (closedBall 0 1) :=
    Measure.addHaar_closedBall' μ 0 (by norm_num)
  have e1 : ∀ s : E, μ (closedBall s 1) = μ (closedBall 0 1) := by
    intro s
    rw [Measure.addHaar_closedBall' μ s zero_le_one]; simp
  simp only [e1, Finset.sum_const, nsmul_eq_mul] at h2
  have hpos : μ (closedBall (0 : E) 1) ≠ 0 := (measure_closedBall_pos μ 0 one_pos).ne'
  have hfin : μ (closedBall (0 : E) 1) ≠ ⊤ := measure_closedBall_lt_top.ne
  have key : ENNReal.ofReal ((2 * 1) ^ Module.finrank ℝ E) ≤ (S.card : ENNReal) := by
    have := e2 ▸ h1.trans h2
    exact (ENNReal.mul_le_mul_iff_left hpos hfin).1 this
  have : ((2 : ℝ) ^ Module.finrank ℝ E) ≤ S.card := by
    rw [mul_one] at key
    have := (ENNReal.ofReal_le_iff_le_toReal (by simp)).1 key
    simpa using this
  have : (2 ^ Module.finrank ℝ E : ℕ) ≤ S.card := by exact_mod_cast this
  omega

theorem upper (n k : ℕ) (hk : 2 ^ n ≤ k) : OMA.S_mo_476803.CoversWith (Fin n → ℝ) k := by
  intro x r hr
  classical
  refine ⟨Finset.univ.image (fun σ : Fin n → Bool => fun i => x i + (if σ i then r else -r)),
    ?_, ?_⟩
  · refine (Finset.card_image_le).trans ?_
    simpa using hk
  · intro y hy
    rw [mem_closedBall, dist_pi_le_iff (by positivity)] at hy
    simp only [Set.mem_iUnion, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨_, ⟨fun i => decide (x i ≤ y i), rfl⟩, ?_⟩
    rw [mem_closedBall, dist_pi_le_iff hr.le]
    intro i
    have := hy i
    rw [Real.dist_eq] at this ⊢
    by_cases h : x i ≤ y i
    · simp only [h, decide_true, if_true]
      rw [abs_le] at this ⊢; constructor <;> linarith
    · simp only [h, decide_false, Bool.false_eq_true, if_false]
      rw [abs_le] at this ⊢; push Not at h; constructor <;> linarith

theorem main_proof : ∀ (n : ℕ) (hn : 0 < n) (E : Type) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (hE : Module.finrank ℝ E = n) (C : ℝ)
    (hC : 0 < C) (hk : OMA.S_mo_476803.CoversWith E ⌈C⌉₊),
    OMA.S_mo_476803.CoversWith (Fin n → ℝ) ⌈C⌉₊ := by
  intro n _ E _ _ _ hE C _ hk
  exact upper n _ (hE ▸ lower E _ hk)

end OMA.Proof_mo_476803

open OMA.Proof_mo_476803 in
theorem OMA.solution : type_of% @OMA.S_mo_476803.main := main_proof
