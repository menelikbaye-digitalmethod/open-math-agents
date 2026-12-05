import OMAStatements.S_mo_136556
import Mathlib
open OMA.S_mo_136556
noncomputable section
 theorem OMA.solution : type_of% @OMA.S_mo_136556.main := by
  let f : Seq := fun i => (0, (2:ℝ)^i)
  let d : ℕ → Seq := fun n i => if i < n then f i else if i = n then ((2:ℝ)^n/2, (2:ℝ)^n/2) else 0
  refine ⟨f, ?_, d, ?_, ?_⟩
  · have he : dualTerm f = fun i => ((1/4:ℝ))^i := by
      funext i
      change (0:ℝ)^2 + ((2:ℝ)^i / (4:ℝ)^i)^2 = (1/4:ℝ)^i
      rw [← div_pow, ← pow_mul, Nat.mul_comm i 2, pow_mul]
      norm_num
    rw [he]
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  · intro n
    constructor
    · constructor
      · intro i hi
        simp [d, Nat.not_lt_of_ge hi.le, Nat.ne_of_gt hi]
      · simp [d]
    · intro v hv
      unfold test
      apply Finset.sum_congr rfl
      intro i hi
      have hle : i ≤ n := by simpa using hi
      rcases lt_or_eq_of_le hle with hl | rfl
      · simp [d, hl]
      · simp [d, f, hv.2]; ring
  · intro C
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * (|C|+1)) (by norm_num : (1:ℝ) < 2)
    refine ⟨n, lt_of_lt_of_le ?_ (Summable.le_tsum (i := n) ?_ ?_)⟩
    · change C < dualTerm (d n) n
      simp [dualTerm, d]
      nlinarith [le_abs_self C, abs_nonneg C, sq_nonneg ((2:ℝ)^n/2 - 1), sq_nonneg ((2:ℝ)^n/2 / 4^n)]
    · apply summable_of_ne_finset_zero (s := Finset.range (n+1))
      intro i hi
      have h : n < i := by simpa using hi
      simp [dualTerm, d, Nat.not_lt_of_ge h.le, Nat.ne_of_gt h]
    · intro i hi
      unfold dualTerm
      positivity
