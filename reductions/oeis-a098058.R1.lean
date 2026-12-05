import OMAStatements.S_oeis_a098058

-- Reduction oeis-a098058.R1 of A098058: Prime(n) such that 4 does not divide the difference between prime(n) and prime(n+1).
-- Credit: @hafidh561
-- The finite part (length <= 14) is proved here by computation through explicit runs of
-- consecutive primes whose gaps are 2 mod 4, starting at 47, 131, 233 and 521; the two
-- hypotheses are the odd and even halves of the remaining tail (length >= 15).

namespace OMA.R_oeis_a098058_R1

private lemma count_eq_of_no_prime {a b : ℕ} (hab : a ≤ b)
    (h : ∀ m, a ≤ m → m < b → ¬ Nat.Prime m) :
    Nat.count Nat.Prime b = Nat.count Nat.Prime a := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero hab
    rw [ha]
  | succ b ih =>
    rcases Nat.lt_or_ge a (b + 1) with hlt | hge
    · rw [Nat.count_succ, if_neg (h b (by omega) (by omega)), Nat.add_zero]
      exact ih (by omega) (fun m hm1 hm2 => h m hm1 (by omega))
    · have ha : a = b + 1 := le_antisymm hab hge
      rw [ha]

private lemma count_next {a b : ℕ} (ha : Nat.Prime a) (hab : a < b)
    (h : ∀ m, a < m → m < b → ¬ Nat.Prime m) :
    Nat.count Nat.Prime b = Nat.count Nat.Prime a + 1 := by
  have h1 : Nat.count Nat.Prime (a + 1) = Nat.count Nat.Prime a + 1 := by
    rw [Nat.count_succ, if_pos ha]
  have h2 : Nat.count Nat.Prime b = Nat.count Nat.Prime (a + 1) :=
    count_eq_of_no_prime (by omega) (fun m hm1 hm2 => h m (by omega) hm2)
  rw [h2, h1]


-- indices 0..3: primes [2, 3, 5, 7]
private lemma C2 : Nat.count Nat.Prime 2 = 0 := by decide

private lemma c3 : Nat.count Nat.Prime 3 = Nat.count Nat.Prime 2 + 1 :=
  count_next (by norm_num) (by norm_num)
    (by intro m hm1 hm2; interval_cases m <;> norm_num)
private lemma C3 : Nat.count Nat.Prime 3 = 1 := by rw [c3, C2]

private lemma c5 : Nat.count Nat.Prime 5 = Nat.count Nat.Prime 3 + 1 :=
  count_next (by norm_num) (by norm_num)
    (by intro m hm1 hm2; interval_cases m <;> norm_num)
private lemma C5 : Nat.count Nat.Prime 5 = 2 := by rw [c5, C3]

private lemma c7 : Nat.count Nat.Prime 7 = Nat.count Nat.Prime 5 + 1 :=
  count_next (by norm_num) (by norm_num)
    (by intro m hm1 hm2; interval_cases m <;> norm_num)
private lemma C7 : Nat.count Nat.Prime 7 = 3 := by rw [c7, C5]


@[local simp] private lemma nth0 : Nat.nth Nat.Prime 0 = 2 := by
  rw [← C2]
  exact Nat.nth_count (by norm_num)
@[local simp] private lemma nth1 : Nat.nth Nat.Prime 1 = 3 := by
  rw [← C3]
  exact Nat.nth_count (by norm_num)
@[local simp] private lemma nth2 : Nat.nth Nat.Prime 2 = 5 := by
  rw [← C5]
  exact Nat.nth_count (by norm_num)
@[local simp] private lemma nth3 : Nat.nth Nat.Prime 3 = 7 := by
  rw [← C7]
  exact Nat.nth_count (by norm_num)

-- indices 14..18: primes [47, 53, 59, 61, 67]
private lemma C47 : Nat.count Nat.Prime 47 = 14 := by decide

private lemma c53 : Nat.count Nat.Prime 53 = Nat.count Nat.Prime 47 + 1 :=
  count_next (by norm_num) (by norm_num)
    (by intro m hm1 hm2; interval_cases m <;> norm_num)
private lemma C53 : Nat.count Nat.Prime 53 = 15 := by rw [c53, C47]

private lemma c59 : Nat.count Nat.Prime 59 = Nat.count Nat.Prime 53 + 1 :=
  count_next (by norm_num) (by norm_num)
    (by intro m hm1 hm2; interval_cases m <;> norm_num)
private lemma C59 : Nat.count Nat.Prime 59 = 16 := by rw [c59, C53]

private lemma c61 : Nat.count Nat.Prime 61 = Nat.count Nat.Prime 59 + 1 :=
  count_next (by norm_num) (by norm_num)
    (by intro m hm1 hm2; interval_cases m <;> norm_num)
private lemma C61 : Nat.count Nat.Prime 61 = 17 := by rw [c61, C59]

private lemma c67 : Nat.count Nat.Prime 67 = Nat.count Nat.Prime 61 + 1 :=
  count_next (by norm_num) (by norm_num)
    (by intro m hm1 hm2; interval_cases m <;> norm_num)
private lemma C67 : Nat.count Nat.Prime 67 = 18 := by rw [c67, C61]


@[local simp] private lemma nth14 : Nat.nth Nat.Prime 14 = 47 := by
  rw [← C47]
  exact Nat.nth_count (by norm_num)
@[local simp] private lemma nth15 : Nat.nth Nat.Prime 15 = 53 := by
  rw [← C53]
  exact Nat.nth_count (by norm_num)
@[local simp] private lemma nth16 : Nat.nth Nat.Prime 16 = 59 := by
  rw [← C59]
  exact Nat.nth_count (by norm_num)
@[local simp] private lemma nth17 : Nat.nth Nat.Prime 17 = 61 := by
  rw [← C61]
  exact Nat.nth_count (by norm_num)
@[local simp] private lemma nth18 : Nat.nth Nat.Prime 18 = 67 := by
  rw [← C67]
  exact Nat.nth_count (by norm_num)

-- indices 31..37: primes [131, 137, 139, 149, 151, 157, 163]
set_option maxRecDepth 100000 in
private lemma C131 : Nat.count Nat.Prime 131 = 31 := by decide

private lemma c137 : Nat.count Nat.Prime 137 = Nat.count Nat.Prime 131 + 1 :=
  count_next (by norm_num) (by norm_num)
    (by intro m hm1 hm2; interval_cases m <;> norm_num)
private lemma C137 : Nat.count Nat.Prime 137 = 32 := by rw [c137, C131]

private lemma c139 : Nat.count Nat.Prime 139 = Nat.count Nat.Prime 137 + 1 :=
  count_next (by norm_num) (by norm_num)
    (by intro m hm1 hm2; interval_cases m <;> norm_num)
private lemma C139 : Nat.count Nat.Prime 139 = 33 := by rw [c139, C137]

private lemma c149 : Nat.count Nat.Prime 149 = Nat.count Nat.Prime 139 + 1 :=
  count_next (by norm_num) (by norm_num)
    (by intro m hm1 hm2; interval_cases m <;> norm_num)
private lemma C149 : Nat.count Nat.Prime 149 = 34 := by rw [c149, C139]

private lemma c151 : Nat.count Nat.Prime 151 = Nat.count Nat.Prime 149 + 1 :=
  count_next (by norm_num) (by norm_num)
    (by intro m hm1 hm2; interval_cases m <;> norm_num)
private lemma C151 : Nat.count Nat.Prime 151 = 35 := by rw [c151, C149]

private lemma c157 : Nat.count Nat.Prime 157 = Nat.count Nat.Prime 151 + 1 :=
  count_next (by norm_num) (by norm_num)
    (by intro m hm1 hm2; interval_cases m <;> norm_num)
private lemma C157 : Nat.count Nat.Prime 157 = 36 := by rw [c157, C151]

private lemma c163 : Nat.count Nat.Prime 163 = Nat.count Nat.Prime 157 + 1 :=
  count_next (by norm_num) (by norm_num)
    (by intro m hm1 hm2; interval_cases m <;> norm_num)
private lemma C163 : Nat.count Nat.Prime 163 = 37 := by rw [c163, C157]


@[local simp] private lemma nth31 : Nat.nth Nat.Prime 31 = 131 := by
  rw [← C131]
  exact Nat.nth_count (by norm_num)
@[local simp] private lemma nth32 : Nat.nth Nat.Prime 32 = 137 := by
  rw [← C137]
  exact Nat.nth_count (by norm_num)
@[local simp] private lemma nth33 : Nat.nth Nat.Prime 33 = 139 := by
  rw [← C139]
  exact Nat.nth_count (by norm_num)
@[local simp] private lemma nth34 : Nat.nth Nat.Prime 34 = 149 := by
  rw [← C149]
  exact Nat.nth_count (by norm_num)
@[local simp] private lemma nth35 : Nat.nth Nat.Prime 35 = 151 := by
  rw [← C151]
  exact Nat.nth_count (by norm_num)
@[local simp] private lemma nth36 : Nat.nth Nat.Prime 36 = 157 := by
  rw [← C157]
  exact Nat.nth_count (by norm_num)
@[local simp] private lemma nth37 : Nat.nth Nat.Prime 37 = 163 := by
  rw [← C163]
  exact Nat.nth_count (by norm_num)

-- indices 50..58: primes [233, 239, 241, 251, 257, 263, 269, 271, 277]
set_option maxRecDepth 100000 in
private lemma C233 : Nat.count Nat.Prime 233 = 50 := by decide

private lemma c239 : Nat.count Nat.Prime 239 = Nat.count Nat.Prime 233 + 1 :=
  count_next (by norm_num) (by norm_num)
    (by intro m hm1 hm2; interval_cases m <;> norm_num)
private lemma C239 : Nat.count Nat.Prime 239 = 51 := by rw [c239, C233]

private lemma c241 : Nat.count Nat.Prime 241 = Nat.count Nat.Prime 239 + 1 :=
  count_next (by norm_num) (by norm_num)
    (by intro m hm1 hm2; interval_cases m <;> norm_num)
private lemma C241 : Nat.count Nat.Prime 241 = 52 := by rw [c241, C239]

private lemma c251 : Nat.count Nat.Prime 251 = Nat.count Nat.Prime 241 + 1 :=
  count_next (by norm_num) (by norm_num)
    (by intro m hm1 hm2; interval_cases m <;> norm_num)
private lemma C251 : Nat.count Nat.Prime 251 = 53 := by rw [c251, C241]

private lemma c257 : Nat.count Nat.Prime 257 = Nat.count Nat.Prime 251 + 1 :=
  count_next (by norm_num) (by norm_num)
    (by intro m hm1 hm2; interval_cases m <;> norm_num)
private lemma C257 : Nat.count Nat.Prime 257 = 54 := by rw [c257, C251]

private lemma c263 : Nat.count Nat.Prime 263 = Nat.count Nat.Prime 257 + 1 :=
  count_next (by norm_num) (by norm_num)
    (by intro m hm1 hm2; interval_cases m <;> norm_num)
private lemma C263 : Nat.count Nat.Prime 263 = 55 := by rw [c263, C257]

private lemma c269 : Nat.count Nat.Prime 269 = Nat.count Nat.Prime 263 + 1 :=
  count_next (by norm_num) (by norm_num)
    (by intro m hm1 hm2; interval_cases m <;> norm_num)
private lemma C269 : Nat.count Nat.Prime 269 = 56 := by rw [c269, C263]

private lemma c271 : Nat.count Nat.Prime 271 = Nat.count Nat.Prime 269 + 1 :=
  count_next (by norm_num) (by norm_num)
    (by intro m hm1 hm2; interval_cases m <;> norm_num)
private lemma C271 : Nat.count Nat.Prime 271 = 57 := by rw [c271, C269]

private lemma c277 : Nat.count Nat.Prime 277 = Nat.count Nat.Prime 271 + 1 :=
  count_next (by norm_num) (by norm_num)
    (by intro m hm1 hm2; interval_cases m <;> norm_num)
private lemma C277 : Nat.count Nat.Prime 277 = 58 := by rw [c277, C271]


@[local simp] private lemma nth50 : Nat.nth Nat.Prime 50 = 233 := by
  rw [← C233]
  exact Nat.nth_count (by norm_num)
@[local simp] private lemma nth51 : Nat.nth Nat.Prime 51 = 239 := by
  rw [← C239]
  exact Nat.nth_count (by norm_num)
@[local simp] private lemma nth52 : Nat.nth Nat.Prime 52 = 241 := by
  rw [← C241]
  exact Nat.nth_count (by norm_num)
@[local simp] private lemma nth53 : Nat.nth Nat.Prime 53 = 251 := by
  rw [← C251]
  exact Nat.nth_count (by norm_num)
@[local simp] private lemma nth54 : Nat.nth Nat.Prime 54 = 257 := by
  rw [← C257]
  exact Nat.nth_count (by norm_num)
@[local simp] private lemma nth55 : Nat.nth Nat.Prime 55 = 263 := by
  rw [← C263]
  exact Nat.nth_count (by norm_num)
@[local simp] private lemma nth56 : Nat.nth Nat.Prime 56 = 269 := by
  rw [← C269]
  exact Nat.nth_count (by norm_num)
@[local simp] private lemma nth57 : Nat.nth Nat.Prime 57 = 271 := by
  rw [← C271]
  exact Nat.nth_count (by norm_num)
@[local simp] private lemma nth58 : Nat.nth Nat.Prime 58 = 277 := by
  rw [← C277]
  exact Nat.nth_count (by norm_num)

set_option maxRecDepth 100000 in
-- indices 97..111: primes [521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613]
private lemma C521 : Nat.count Nat.Prime 521 = 97 := by decide

private lemma c523 : Nat.count Nat.Prime 523 = Nat.count Nat.Prime 521 + 1 :=
  count_next (by norm_num) (by norm_num)
    (by intro m hm1 hm2; interval_cases m <;> norm_num)
private lemma C523 : Nat.count Nat.Prime 523 = 98 := by rw [c523, C521]

private lemma c541 : Nat.count Nat.Prime 541 = Nat.count Nat.Prime 523 + 1 :=
  count_next (by norm_num) (by norm_num)
    (by intro m hm1 hm2; interval_cases m <;> norm_num)
private lemma C541 : Nat.count Nat.Prime 541 = 99 := by rw [c541, C523]

private lemma c547 : Nat.count Nat.Prime 547 = Nat.count Nat.Prime 541 + 1 :=
  count_next (by norm_num) (by norm_num)
    (by intro m hm1 hm2; interval_cases m <;> norm_num)
private lemma C547 : Nat.count Nat.Prime 547 = 100 := by rw [c547, C541]

private lemma c557 : Nat.count Nat.Prime 557 = Nat.count Nat.Prime 547 + 1 :=
  count_next (by norm_num) (by norm_num)
    (by intro m hm1 hm2; interval_cases m <;> norm_num)
private lemma C557 : Nat.count Nat.Prime 557 = 101 := by rw [c557, C547]

private lemma c563 : Nat.count Nat.Prime 563 = Nat.count Nat.Prime 557 + 1 :=
  count_next (by norm_num) (by norm_num)
    (by intro m hm1 hm2; interval_cases m <;> norm_num)
private lemma C563 : Nat.count Nat.Prime 563 = 102 := by rw [c563, C557]

private lemma c569 : Nat.count Nat.Prime 569 = Nat.count Nat.Prime 563 + 1 :=
  count_next (by norm_num) (by norm_num)
    (by intro m hm1 hm2; interval_cases m <;> norm_num)
private lemma C569 : Nat.count Nat.Prime 569 = 103 := by rw [c569, C563]

private lemma c571 : Nat.count Nat.Prime 571 = Nat.count Nat.Prime 569 + 1 :=
  count_next (by norm_num) (by norm_num)
    (by intro m hm1 hm2; interval_cases m <;> norm_num)
private lemma C571 : Nat.count Nat.Prime 571 = 104 := by rw [c571, C569]

private lemma c577 : Nat.count Nat.Prime 577 = Nat.count Nat.Prime 571 + 1 :=
  count_next (by norm_num) (by norm_num)
    (by intro m hm1 hm2; interval_cases m <;> norm_num)
private lemma C577 : Nat.count Nat.Prime 577 = 105 := by rw [c577, C571]

private lemma c587 : Nat.count Nat.Prime 587 = Nat.count Nat.Prime 577 + 1 :=
  count_next (by norm_num) (by norm_num)
    (by intro m hm1 hm2; interval_cases m <;> norm_num)
private lemma C587 : Nat.count Nat.Prime 587 = 106 := by rw [c587, C577]

private lemma c593 : Nat.count Nat.Prime 593 = Nat.count Nat.Prime 587 + 1 :=
  count_next (by norm_num) (by norm_num)
    (by intro m hm1 hm2; interval_cases m <;> norm_num)
private lemma C593 : Nat.count Nat.Prime 593 = 107 := by rw [c593, C587]

private lemma c599 : Nat.count Nat.Prime 599 = Nat.count Nat.Prime 593 + 1 :=
  count_next (by norm_num) (by norm_num)
    (by intro m hm1 hm2; interval_cases m <;> norm_num)
private lemma C599 : Nat.count Nat.Prime 599 = 108 := by rw [c599, C593]

private lemma c601 : Nat.count Nat.Prime 601 = Nat.count Nat.Prime 599 + 1 :=
  count_next (by norm_num) (by norm_num)
    (by intro m hm1 hm2; interval_cases m <;> norm_num)
private lemma C601 : Nat.count Nat.Prime 601 = 109 := by rw [c601, C599]

private lemma c607 : Nat.count Nat.Prime 607 = Nat.count Nat.Prime 601 + 1 :=
  count_next (by norm_num) (by norm_num)
    (by intro m hm1 hm2; interval_cases m <;> norm_num)
private lemma C607 : Nat.count Nat.Prime 607 = 110 := by rw [c607, C601]

private lemma c613 : Nat.count Nat.Prime 613 = Nat.count Nat.Prime 607 + 1 :=
  count_next (by norm_num) (by norm_num)
    (by intro m hm1 hm2; interval_cases m <;> norm_num)
private lemma C613 : Nat.count Nat.Prime 613 = 111 := by rw [c613, C607]


@[local simp] private lemma nth97 : Nat.nth Nat.Prime 97 = 521 := by
  rw [← C521]
  exact Nat.nth_count (by norm_num)
@[local simp] private lemma nth98 : Nat.nth Nat.Prime 98 = 523 := by
  rw [← C523]
  exact Nat.nth_count (by norm_num)
@[local simp] private lemma nth99 : Nat.nth Nat.Prime 99 = 541 := by
  rw [← C541]
  exact Nat.nth_count (by norm_num)
@[local simp] private lemma nth100 : Nat.nth Nat.Prime 100 = 547 := by
  rw [← C547]
  exact Nat.nth_count (by norm_num)
@[local simp] private lemma nth101 : Nat.nth Nat.Prime 101 = 557 := by
  rw [← C557]
  exact Nat.nth_count (by norm_num)
@[local simp] private lemma nth102 : Nat.nth Nat.Prime 102 = 563 := by
  rw [← C563]
  exact Nat.nth_count (by norm_num)
@[local simp] private lemma nth103 : Nat.nth Nat.Prime 103 = 569 := by
  rw [← C569]
  exact Nat.nth_count (by norm_num)
@[local simp] private lemma nth104 : Nat.nth Nat.Prime 104 = 571 := by
  rw [← C571]
  exact Nat.nth_count (by norm_num)
@[local simp] private lemma nth105 : Nat.nth Nat.Prime 105 = 577 := by
  rw [← C577]
  exact Nat.nth_count (by norm_num)
@[local simp] private lemma nth106 : Nat.nth Nat.Prime 106 = 587 := by
  rw [← C587]
  exact Nat.nth_count (by norm_num)
@[local simp] private lemma nth107 : Nat.nth Nat.Prime 107 = 593 := by
  rw [← C593]
  exact Nat.nth_count (by norm_num)
@[local simp] private lemma nth108 : Nat.nth Nat.Prime 108 = 599 := by
  rw [← C599]
  exact Nat.nth_count (by norm_num)
@[local simp] private lemma nth109 : Nat.nth Nat.Prime 109 = 601 := by
  rw [← C601]
  exact Nat.nth_count (by norm_num)
@[local simp] private lemma nth110 : Nat.nth Nat.Prime 110 = 607 := by
  rw [← C607]
  exact Nat.nth_count (by norm_num)
@[local simp] private lemma nth111 : Nat.nth Nat.Prime 111 = 613 := by
  rw [← C613]
  exact Nat.nth_count (by norm_num)

private lemma run1 : ∀ i < 1, ¬ 4 ∣ OMA.S_oeis_a098058.primeGapAt (0 + i) := by
  intro i hi
  interval_cases i <;> simp [OMA.S_oeis_a098058.primeGapAt] <;> norm_num

private lemma run2 : ∀ i < 2, ¬ 4 ∣ OMA.S_oeis_a098058.primeGapAt (0 + i) := by
  intro i hi
  interval_cases i <;> simp [OMA.S_oeis_a098058.primeGapAt] <;> norm_num

private lemma run3 : ∀ i < 3, ¬ 4 ∣ OMA.S_oeis_a098058.primeGapAt (0 + i) := by
  intro i hi
  interval_cases i <;> simp [OMA.S_oeis_a098058.primeGapAt] <;> norm_num

private lemma run4 : ∀ i < 4, ¬ 4 ∣ OMA.S_oeis_a098058.primeGapAt (14 + i) := by
  intro i hi
  interval_cases i <;> simp [OMA.S_oeis_a098058.primeGapAt] <;> norm_num

private lemma run5 : ∀ i < 5, ¬ 4 ∣ OMA.S_oeis_a098058.primeGapAt (31 + i) := by
  intro i hi
  interval_cases i <;> simp [OMA.S_oeis_a098058.primeGapAt] <;> norm_num

private lemma run6 : ∀ i < 6, ¬ 4 ∣ OMA.S_oeis_a098058.primeGapAt (31 + i) := by
  intro i hi
  interval_cases i <;> simp [OMA.S_oeis_a098058.primeGapAt] <;> norm_num

private lemma run7 : ∀ i < 7, ¬ 4 ∣ OMA.S_oeis_a098058.primeGapAt (50 + i) := by
  intro i hi
  interval_cases i <;> simp [OMA.S_oeis_a098058.primeGapAt] <;> norm_num

private lemma run8 : ∀ i < 8, ¬ 4 ∣ OMA.S_oeis_a098058.primeGapAt (50 + i) := by
  intro i hi
  interval_cases i <;> simp [OMA.S_oeis_a098058.primeGapAt] <;> norm_num

private lemma run9 : ∀ i < 9, ¬ 4 ∣ OMA.S_oeis_a098058.primeGapAt (97 + i) := by
  intro i hi
  interval_cases i <;> simp [OMA.S_oeis_a098058.primeGapAt] <;> norm_num

private lemma run10 : ∀ i < 10, ¬ 4 ∣ OMA.S_oeis_a098058.primeGapAt (97 + i) := by
  intro i hi
  interval_cases i <;> simp [OMA.S_oeis_a098058.primeGapAt] <;> norm_num

private lemma run11 : ∀ i < 11, ¬ 4 ∣ OMA.S_oeis_a098058.primeGapAt (97 + i) := by
  intro i hi
  interval_cases i <;> simp [OMA.S_oeis_a098058.primeGapAt] <;> norm_num

private lemma run12 : ∀ i < 12, ¬ 4 ∣ OMA.S_oeis_a098058.primeGapAt (97 + i) := by
  intro i hi
  interval_cases i <;> simp [OMA.S_oeis_a098058.primeGapAt] <;> norm_num

private lemma run13 : ∀ i < 13, ¬ 4 ∣ OMA.S_oeis_a098058.primeGapAt (97 + i) := by
  intro i hi
  interval_cases i <;> simp [OMA.S_oeis_a098058.primeGapAt] <;> norm_num

private lemma run14 : ∀ i < 14, ¬ 4 ∣ OMA.S_oeis_a098058.primeGapAt (97 + i) := by
  intro i hi
  interval_cases i <;> simp [OMA.S_oeis_a098058.primeGapAt] <;> norm_num

def H1 : Prop :=
  ∀ length : ℕ, Odd length → 15 ≤ length →
    ∃ start : ℕ, ∀ i < length, ¬ 4 ∣ OMA.S_oeis_a098058.primeGapAt (start + i)

def H2 : Prop :=
  ∀ length : ℕ, Even length → 15 ≤ length →
    ∃ start : ℕ, ∀ i < length, ¬ 4 ∣ OMA.S_oeis_a098058.primeGapAt (start + i)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a098058.main := by
  intro h1 h2 length hlen
  rcases Nat.lt_or_ge length 15 with hlt | hge
  · interval_cases length <;>
      first
        | exact ⟨0, run1⟩
        | exact ⟨0, run2⟩
        | exact ⟨0, run3⟩
        | exact ⟨14, run4⟩
        | exact ⟨31, run5⟩
        | exact ⟨31, run6⟩
        | exact ⟨50, run7⟩
        | exact ⟨50, run8⟩
        | exact ⟨97, run9⟩
        | exact ⟨97, run10⟩
        | exact ⟨97, run11⟩
        | exact ⟨97, run12⟩
        | exact ⟨97, run13⟩
        | exact ⟨97, run14⟩
  · rcases Nat.even_or_odd length with he | ho
    · exact h2 length he hge
    · exact h1 length ho hge

end OMA.R_oeis_a098058_R1
