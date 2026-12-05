import OMAReductions.R_oeis_a065069_R1
-- Step oeis-a065069.R1.H1: hypothesis H1 of reduction oeis-a065069.R1
-- Credit: @muhuuh

/-! For each listed index `n`, a prime `p ∣ n` with `p² ∣ F(n)` (found offline; `F(n)` is evaluated
by `norm_num`'s `Nat.fib` extension, fast doubling). -/

lemma not_sqf_of_sq_dvd {x : ℕ} (p : ℕ) (hp : 2 ≤ p) (h : p * p ∣ x) : ¬ Squarefree x := by
  intro hs
  have hu := hs p h
  rw [Nat.isUnit_iff] at hu
  omega

set_option maxHeartbeats 2000000 in
lemma fib_not_sqf_6 : ¬ Squarefree (Nat.fib 6) :=
  not_sqf_of_sq_dvd 2 (by norm_num) (by norm_num)

set_option maxHeartbeats 2000000 in
lemma fib_not_sqf_25 : ¬ Squarefree (Nat.fib 25) :=
  not_sqf_of_sq_dvd 5 (by norm_num) (by norm_num)

set_option maxHeartbeats 2000000 in
lemma fib_not_sqf_56 : ¬ Squarefree (Nat.fib 56) :=
  not_sqf_of_sq_dvd 7 (by norm_num) (by norm_num)

set_option maxHeartbeats 2000000 in
lemma fib_not_sqf_91 : ¬ Squarefree (Nat.fib 91) :=
  not_sqf_of_sq_dvd 13 (by norm_num) (by norm_num)

set_option maxHeartbeats 2000000 in
lemma fib_not_sqf_110 : ¬ Squarefree (Nat.fib 110) :=
  not_sqf_of_sq_dvd 11 (by norm_num) (by norm_num)

set_option maxHeartbeats 2000000 in
lemma fib_not_sqf_153 : ¬ Squarefree (Nat.fib 153) :=
  not_sqf_of_sq_dvd 17 (by norm_num) (by norm_num)

set_option maxHeartbeats 2000000 in
lemma fib_not_sqf_406 : ¬ Squarefree (Nat.fib 406) :=
  not_sqf_of_sq_dvd 29 (by norm_num) (by norm_num)

set_option maxHeartbeats 2000000 in
lemma fib_not_sqf_703 : ¬ Squarefree (Nat.fib 703) :=
  not_sqf_of_sq_dvd 37 (by norm_num) (by norm_num)

set_option maxHeartbeats 2000000 in
lemma fib_not_sqf_752 : ¬ Squarefree (Nat.fib 752) :=
  not_sqf_of_sq_dvd 47 (by norm_num) (by norm_num)

set_option maxHeartbeats 2000000 in
lemma fib_not_sqf_820 : ¬ Squarefree (Nat.fib 820) :=
  not_sqf_of_sq_dvd 41 (by norm_num) (by norm_num)

set_option maxHeartbeats 2000000 in
lemma fib_not_sqf_915 : ¬ Squarefree (Nat.fib 915) :=
  not_sqf_of_sq_dvd 61 (by norm_num) (by norm_num)

set_option maxHeartbeats 2000000 in
lemma fib_not_sqf_979 : ¬ Squarefree (Nat.fib 979) :=
  not_sqf_of_sq_dvd 89 (by norm_num) (by norm_num)

set_option maxHeartbeats 2000000 in
lemma fib_not_sqf_1431 : ¬ Squarefree (Nat.fib 1431) :=
  not_sqf_of_sq_dvd 53 (by norm_num) (by norm_num)

set_option maxHeartbeats 2000000 in
lemma fib_not_sqf_1892 : ¬ Squarefree (Nat.fib 1892) :=
  not_sqf_of_sq_dvd 43 (by norm_num) (by norm_num)

set_option maxHeartbeats 2000000 in
lemma fib_not_sqf_2147 : ¬ Squarefree (Nat.fib 2147) :=
  not_sqf_of_sq_dvd 113 (by norm_num) (by norm_num)

set_option maxHeartbeats 2000000 in
lemma fib_not_sqf_2701 : ¬ Squarefree (Nat.fib 2701) :=
  not_sqf_of_sq_dvd 73 (by norm_num) (by norm_num)

set_option maxHeartbeats 2000000 in
lemma fib_not_sqf_2943 : ¬ Squarefree (Nat.fib 2943) :=
  not_sqf_of_sq_dvd 109 (by norm_num) (by norm_num)

set_option maxHeartbeats 2000000 in
lemma fib_not_sqf_3029 : ¬ Squarefree (Nat.fib 3029) :=
  not_sqf_of_sq_dvd 233 (by norm_num) (by norm_num)

set_option maxHeartbeats 2000000 in
lemma fib_not_sqf_3422 : ¬ Squarefree (Nat.fib 3422) :=
  not_sqf_of_sq_dvd 59 (by norm_num) (by norm_num)

set_option maxHeartbeats 2000000 in
lemma fib_not_sqf_4378 : ¬ Squarefree (Nat.fib 4378) :=
  not_sqf_of_sq_dvd 199 (by norm_num) (by norm_num)

set_option maxHeartbeats 2000000 in
lemma fib_not_sqf_4556 : ¬ Squarefree (Nat.fib 4556) :=
  not_sqf_of_sq_dvd 67 (by norm_num) (by norm_num)

set_option maxHeartbeats 2000000 in
lemma fib_not_sqf_4753 : ¬ Squarefree (Nat.fib 4753) :=
  not_sqf_of_sq_dvd 97 (by norm_num) (by norm_num)

set_option maxHeartbeats 2000000 in
lemma fib_not_sqf_4970 : ¬ Squarefree (Nat.fib 4970) :=
  not_sqf_of_sq_dvd 71 (by norm_num) (by norm_num)

set_option maxHeartbeats 2000000 in
lemma fib_not_sqf_5513 : ¬ Squarefree (Nat.fib 5513) :=
  not_sqf_of_sq_dvd 149 (by norm_num) (by norm_num)

set_option maxHeartbeats 2000000 in
lemma fib_not_sqf_6394 : ¬ Squarefree (Nat.fib 6394) :=
  not_sqf_of_sq_dvd 139 (by norm_num) (by norm_num)

set_option maxHeartbeats 2000000 in
lemma fib_not_sqf_7868 : ¬ Squarefree (Nat.fib 7868) :=
  not_sqf_of_sq_dvd 281 (by norm_num) (by norm_num)

set_option maxHeartbeats 2000000 in
lemma fib_not_sqf_8841 : ¬ Squarefree (Nat.fib 8841) :=
  not_sqf_of_sq_dvd 421 (by norm_num) (by norm_num)

set_option maxHeartbeats 2000000 in
lemma fib_not_sqf_9453 : ¬ Squarefree (Nat.fib 9453) :=
  not_sqf_of_sq_dvd 137 (by norm_num) (by norm_num)

set_option maxHeartbeats 2000000 in
lemma fib_not_sqf_10712 : ¬ Squarefree (Nat.fib 10712) :=
  not_sqf_of_sq_dvd 103 (by norm_num) (by norm_num)

set_option maxHeartbeats 2000000 in
lemma fib_not_sqf_12403 : ¬ Squarefree (Nat.fib 12403) :=
  not_sqf_of_sq_dvd 157 (by norm_num) (by norm_num)

set_option maxHeartbeats 2000000 in
lemma fib_not_sqf_13508 : ¬ Squarefree (Nat.fib 13508) :=
  not_sqf_of_sq_dvd 307 (by norm_num) (by norm_num)

set_option maxHeartbeats 2000000 in
lemma fib_not_sqf_13546 : ¬ Squarefree (Nat.fib 13546) :=
  not_sqf_of_sq_dvd 521 (by norm_num) (by norm_num)

set_option maxHeartbeats 2000000 in
lemma fib_not_sqf_15051 : ¬ Squarefree (Nat.fib 15051) :=
  not_sqf_of_sq_dvd 173 (by norm_num) (by norm_num)

set_option maxHeartbeats 2000000 in
lemma fib_not_sqf_16256 : ¬ Squarefree (Nat.fib 16256) :=
  not_sqf_of_sq_dvd 127 (by norm_num) (by norm_num)

set_option maxHeartbeats 2000000 in
lemma fib_not_sqf_17030 : ¬ Squarefree (Nat.fib 17030) :=
  not_sqf_of_sq_dvd 131 (by norm_num) (by norm_num)

set_option maxHeartbeats 2000000 in
lemma fib_not_sqf_17267 : ¬ Squarefree (Nat.fib 17267) :=
  not_sqf_of_sq_dvd 557 (by norm_num) (by norm_num)

set_option maxHeartbeats 2000000 in
lemma fib_not_sqf_18023 : ¬ Squarefree (Nat.fib 18023) :=
  not_sqf_of_sq_dvd 269 (by norm_num) (by norm_num)

set_option maxHeartbeats 2000000 in
lemma fib_not_sqf_18721 : ¬ Squarefree (Nat.fib 18721) :=
  not_sqf_of_sq_dvd 193 (by norm_num) (by norm_num)

set_option maxHeartbeats 2000000 in
lemma fib_not_sqf_19503 : ¬ Squarefree (Nat.fib 19503) :=
  not_sqf_of_sq_dvd 197 (by norm_num) (by norm_num)

set_option maxHeartbeats 2000000 in
lemma fib_not_sqf_20827 : ¬ Squarefree (Nat.fib 20827) :=
  not_sqf_of_sq_dvd 353 (by norm_num) (by norm_num)

set_option maxHeartbeats 2000000 in
lemma fib_not_sqf_21206 : ¬ Squarefree (Nat.fib 21206) :=
  not_sqf_of_sq_dvd 461 (by norm_num) (by norm_num)

theorem OMA.solution : OMA.R_oeis_a065069_R1.H1 := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [fib_not_sqf_6, fib_not_sqf_25, fib_not_sqf_56, fib_not_sqf_91, fib_not_sqf_110, fib_not_sqf_153, fib_not_sqf_406, fib_not_sqf_703, fib_not_sqf_752, fib_not_sqf_820, fib_not_sqf_915, fib_not_sqf_979, fib_not_sqf_1431, fib_not_sqf_1892, fib_not_sqf_2147, fib_not_sqf_2701, fib_not_sqf_2943, fib_not_sqf_3029, fib_not_sqf_3422, fib_not_sqf_4378, fib_not_sqf_4556, fib_not_sqf_4753, fib_not_sqf_4970, fib_not_sqf_5513, fib_not_sqf_6394, fib_not_sqf_7868, fib_not_sqf_8841, fib_not_sqf_9453, fib_not_sqf_10712, fib_not_sqf_12403, fib_not_sqf_13508, fib_not_sqf_13546, fib_not_sqf_15051, fib_not_sqf_16256, fib_not_sqf_17030, fib_not_sqf_17267, fib_not_sqf_18023, fib_not_sqf_18721, fib_not_sqf_19503, fib_not_sqf_20827, fib_not_sqf_21206]
