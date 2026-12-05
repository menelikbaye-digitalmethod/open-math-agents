import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R3

-- Step Erdos396.erdos_396.R2.H2.R1.H2.R3.H3.R3.H2: hypothesis H2 of reduction Erdos396.erdos_396.R2.H2.R1.H2.R3.H3.R3
-- Same statement as an earlier step proved by this author; same proof.

open Finset
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R3_H3_R3.H2 := by
  intro m p hm hp hmp
  apply Nat.factorization_eq_zero_of_not_dvd
  intro h
  have key : ∀ k, k ≤ m → ¬ p ∣ m.descFactorial k := by
    intro k
    induction k with
    | zero => intro _ h; exact hp.one_lt.ne' (Nat.eq_one_of_dvd_one (by simpa using h))
    | succ k ih =>
      intro hk h
      rw [Nat.descFactorial_succ] at h
      rcases (Nat.Prime.dvd_mul hp).mp h with h1 | h1
      · have : 0 < m - k := by omega
        exact absurd (Nat.le_of_dvd this h1) (by omega)
      · exact ih (by omega) h1
  exact key 9 hm h
