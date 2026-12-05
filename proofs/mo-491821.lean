import OMAStatements.S_mo_491821
import Mathlib
open OMA.S_mo_491821 Matrix

theorem OMA.solution : type_of% @OMA.S_mo_491821.main := by
  intro n A B hA hB
  have hs {X Y : Mat n} (hx : skew X) (hy : skew Y) : skew (comm X Y) := by
    unfold skew at *
    simp [OMA.S_mo_491821.comm, hx, hy, neg_sub]
  have cyc {X Y Z : Mat n} (hx : skew X) (hz : skew Z) :
      metric (comm X Y) Z = metric (comm Y Z) X := by
    unfold skew at *
    simp only [metric, OMA.S_mo_491821.comm, hx, hz, Matrix.mul_neg, Matrix.sub_mul, Matrix.trace_neg, Matrix.trace_sub]
    rw [← Matrix.trace_mul_cycle Y Z X, Matrix.trace_mul_cycle Y X Z]
  have hv : field (anti A) 1 = (2 : ℝ) • A := by
    simp [field, anti, two_smul, sub_neg_eq_add]
  have hB' : B.transpose = -B := hB
  have hA' : A.transpose = -A := hA
  have hsk : skew ((1/2 : ℝ) • comm A B) := by
    unfold skew
    rw [Matrix.transpose_smul, hs hA hB, smul_neg]
  have hk (C : Mat n) (hC : skew C) :
      2 * metric ((1/2 : ℝ) • comm A B) C =
        metric (comm A B) C - metric (comm B C) A + metric (comm C A) B := by
    rw [← cyc (Y := B) hA hC, cyc (Y := A) hC hB]
    simp only [metric, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    ring
  refine ⟨hv, ?_, ?_, ?_⟩
  · simp [project, pairBracket, anti, OMA.S_mo_491821.comm]
  · rw [hv]
    simp [tangentProj, field, anti, hA', hB', Matrix.transpose_mul, Matrix.transpose_smul,
      Matrix.mul_smul, Matrix.smul_mul, add_comm]
  · intro D
    constructor
    · rintro ⟨hD, hK⟩
      let E := D - (1/2 : ℝ) • comm A B
      have hE : skew E := by
        unfold skew
        dsimp [E]
        rw [Matrix.transpose_sub, hD, hsk]
        abel
      have he := (hK E hE).trans (hk E hE).symm
      have hz : (E * E.transpose).trace = 0 := by
        dsimp [E] at *
        simp only [metric] at he
        rw [Matrix.sub_mul, Matrix.trace_sub]
        linarith
      have hz' : ∑ i : Fin n, ∑ j : Fin n, E i j * E i j = 0 := by
        simpa [Matrix.trace, Matrix.diag, Matrix.mul_apply] using hz
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
        Finset.sum_nonneg (fun j _ => mul_self_nonneg (E i j)))).mp hz'
      have hzero : E = 0 := by
        ext i j
        have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (E i j))).mp
          (hi i (Finset.mem_univ i)) j (Finset.mem_univ j)
        simpa using hj
      exact sub_eq_zero.mp hzero
    · rintro rfl
      exact ⟨hsk, hk⟩
