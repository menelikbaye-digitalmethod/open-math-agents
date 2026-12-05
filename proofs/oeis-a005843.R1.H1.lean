import OMAReductions.R_oeis_a005843_R1

namespace OMA.P_oeis_a005843_R1_H1

open OMA.S_oeis_a005843

lemma altSum_succ (n : ℕ) :
    altSum (n + 1) = altSum n + (-1 : ℤ) ^ n * (2 * ((n : ℤ) + 1)) := by
  unfold altSum
  rw [Finset.sum_Icc_succ_top (by omega)]
  simp [a]

lemma altSum_even_odd (m : ℕ) :
    altSum (2 * m) = -(2 * (m : ℤ)) ∧ altSum (2 * m + 1) = 2 * (m : ℤ) + 2 := by
  induction m with
  | zero => simp [altSum, a]
  | succ m ih =>
    have h1 : altSum (2 * (m + 1)) = -(2 * ((m + 1 : ℕ) : ℤ)) := by grind [altSum_succ, ih.2, pow_succ, pow_mul]
    refine ⟨h1, ?_⟩
    rw [altSum_succ, h1, pow_mul]
    push_cast
    ring

lemma altSum_formula (n : ℕ) :
    altSum n = (-1 : ℤ) ^ (n + 1) * (A052928 (n + 1) : ℤ) ∧
      (A002378 n : ℤ) - 2 * (2 * (A008794 (n + 1) : ℤ)) = -altSum n := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · have h := (altSum_even_odd m).1
    have e1 : (2 * m + 1) / 2 = m := by omega
    simp only [A052928, A002378, A008794, e1, h]
    constructor
    · simp [pow_succ, pow_mul]
    · push_cast; ring
  · have h := (altSum_even_odd m).2
    have e1 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    simp only [A052928, A002378, A008794, e1, h]
    constructor
    · grind [pow_mul]
    · push_cast; ring

end OMA.P_oeis_a005843_R1_H1

theorem OMA.solution : OMA.R_oeis_a005843_R1.H1 :=
  ⟨fun n _ => (OMA.P_oeis_a005843_R1_H1.altSum_formula n).1,
   fun n _ => (OMA.P_oeis_a005843_R1_H1.altSum_formula n).2⟩
