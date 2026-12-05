import OMAStatements.S_oeis_a128440

/- Clark Kimberling's A128440 conjecture. Statement PR #39069, first Lean proof PR #42684.
   Each row embeds into one of two complementary Beatty sequences by multiplying its
   column indices by a Fibonacci number. -/

open Real OMA.S_oeis_a128440

private lemma different {r s : ℝ} (h : r.HolderConjugate s) (hs : Irrational s)
    (i j : ℤ) (hj : 0 < j) : beattySeq r i ≠ beattySeq s j := by
  intro e
  have mem : beattySeq r i ∈ {beattySeq s k | k > 0} := ⟨j, hj, e.symm⟩
  rw [← hs.beattySeq'_pos_eq] at mem
  obtain ⟨k, _, hk⟩ := mem
  have hc : beattySeq r i ∈ {beattySeq' s k | k} := ⟨k, hk⟩
  rw [← compl_beattySeq h] at hc
  exact hc ⟨i, rfl⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a128440.main := by
  intro n hn j k _ hk
  let t := 2*n-1
  change T t j ≠ T (2*n) k
  rw [show 2*n = t+1 by dsimp [t]; omega]
  let a := Nat.fib (t+1)
  let b := Nat.fib t
  let x := goldenRatio^t
  have ht : 0 < t := by dsimp [t]; omega
  have ha : 0 < a := Nat.fib_pos.mpr (by omega)
  have hb : 0 < b := Nat.fib_pos.mpr ht
  have hp := goldenRatio_pos
  have hx : 0 < x := pow_pos hp t
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have eqn : goldenRatio * a + b = x * goldenRatio := by
    simpa [x, a, b, pow_succ] using goldenRatio_mul_fib_succ_add_fib t
  have conj : (x / a).HolderConjugate (x * goldenRatio / b) := by
    apply holderConjugate_iff.mpr
    constructor
    · apply (lt_div_iff₀ ha').mpr
      rw [one_mul]
      apply (mul_lt_mul_iff_left₀ hp).mp
      nlinarith only [eqn, hb']
    · simp only [inv_div]
      rw [← mul_div_mul_right (a : ℝ) x hp.ne', ← add_div]
      apply (div_eq_one_iff_eq (mul_pos hx hp).ne').mpr
      linarith only [eqn, mul_comm goldenRatio (a : ℝ)]
  have irr : Irrational (x * goldenRatio / b) := by
    rw [← eqn]
    exact ((goldenRatio_irrational.mul_natCast ha.ne').add_natCast b).div_natCast hb.ne'
  have h := different conj irr ((a*j : ℕ) : ℤ) ((b*k : ℕ) : ℤ) (by positivity)
  unfold beattySeq at h
  push_cast at h
  rw [show (a : ℝ)*j*(x/a) = j*x by field_simp,
      show (b : ℝ)*k*(x*goldenRatio/b) = k*(x*goldenRatio) by field_simp] at h
  simpa only [T, pow_succ] using h
