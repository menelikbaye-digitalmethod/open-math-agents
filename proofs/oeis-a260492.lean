import OMAStatements.S_oeis_a260492
/-! Support bounds and boundary values of the powers of R and C by induction, then the stabilized rows. -/
open OMA.S_oeis_a260492 Finset

lemma r (n d j : ℕ) (h : d < 2^n * j) : rPow n d j = 0 := by
  induction n generalizing d with
  | zero => simp [rPow, matrixPow]; omega
  | succ n ih =>
    rw [pow_succ', mul_assoc] at h
    rw [rPow, matrixPow]
    exact sum_eq_zero fun k hk => mul_eq_zero_of_right _ (ih k (by simp at hk; omega))

lemma c (n d j : ℕ) (h : 2^n * d < j) : cPow n d j = 0 := by
  induction n generalizing d with
  | zero => simp [cPow, matrixPow]; omega
  | succ n ih =>
    rw [pow_succ, mul_assoc] at h
    exact sum_eq_zero fun k hk => mul_eq_zero_of_right _
      (ih k ((Nat.mul_le_mul_left _ (mem_range_succ_iff.1 hk)).trans_lt h))

lemma rb (n j : ℕ) : rPow n (2^n * j) j = 1 := by
  induction n with
  | zero => simp [rPow, matrixPow]
  | succ n ih =>
    rw [pow_succ', mul_assoc, rPow, matrixPow, ← rPow, sum_range_succ,
      sum_eq_zero fun k hk => mul_eq_zero_of_right _ (r n k j (by simpa using hk))]
    simp [R, ih]

lemma cb (n d : ℕ) : cPow n d (2^n * d) = 1 := by
  induction n generalizing d with
  | zero => simp [cPow, matrixPow]
  | succ n ih =>
    rw [pow_succ, mul_assoc, cPow, matrixPow, ← cPow, sum_range_succ,
      sum_eq_zero fun k hk => mul_eq_zero_of_right _ (c n k _ (by simpa using hk))]
    simp [C, ih]

lemma rs (n d : ℕ) (h : d < 2^n) : rPow n d 0 = aer d := by
  induction n generalizing d with
  | zero => simp_all [rPow, matrixPow, aer, a]
  | succ n ih =>
    rw [pow_succ] at h
    obtain ⟨t, rfl|rfl⟩ := d.even_or_odd'
    · rw [rPow, matrixPow, ← rPow, sum_congr rfl fun k hk => by rw [ih k (by simp at hk; omega)]]
      rcases t with _|t <;> simp [aer, a, R, ← Fin.sum_univ_eq_sum_range]
    · simp [rPow, matrixPow, R, aer]

lemma es (n d j : ℕ) (hd : d < 2^n) : entry n d j = if j = 0 then aer d else 0 := by
  rw [entry, sum_range_succ', sum_eq_zero fun k _ => by simp [r n d (k+1) (by nlinarith)]]
  split_ifs with h
  · subst h; simp [rs n d hd, show cPow n 0 0 = 1 from cb n 0]
  · simp [c n 0 j (by omega)]

theorem OMA.solution : type_of% @OMA.S_oeis_a260492.main :=
  ⟨es, fun n => by
    rw [entry, sum_eq_single 1 (fun k hk hne => ?_) (by simp)]
    · simpa using congrArg₂ (· * ·) (rb n 1) (cb n 1)
    · obtain rfl | h : k = 0 ∨ 1 < k := by omega
      · simp [c]
      · simp [r n (2^n) k (by simpa)],
   fun d => ⟨d, fun n hn j => es n d j (hn.trans_lt n.lt_two_pow_self)⟩⟩
