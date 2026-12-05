import OMAReductions.R_oeis_a258661_R1

open OMA.S_oeis_a258661

private def bitUnion {α : Type} (xs : List α) (f : α → ℕ) : ℕ :=
  xs.foldr (fun x acc => f x ||| acc) 0

private theorem bitUnion_test {α : Type} (xs : List α) (f : α → ℕ) (i : ℕ) :
    (bitUnion xs f).testBit i = true ↔ ∃ x ∈ xs, (f x).testBit i = true := by
  induction xs with
  | nil => simp [bitUnion]
  | cons x xs ih =>
      change ((f x ||| bitUnion xs f).testBit i = true) ↔ _
      rw [Nat.testBit_or, Bool.or_eq_true, ih]
      simp only [List.mem_cons]
      constructor
      · rintro (atHead | ⟨y, hy, bit⟩)
        · exact ⟨x, Or.inl rfl, atHead⟩
        · exact ⟨y, Or.inr hy, bit⟩
      · rintro ⟨y, (rfl | hy), bit⟩
        · exact Or.inl bit
        · exact Or.inr ⟨y, hy, bit⟩

-- Repeated doubling marks the first 2^k multiples of d.
private def repeatBits (d : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
      let word := repeatBits d k
      word ||| (word <<< (d * 2 ^ k))

private theorem repeatBits_marks (d k : ℕ) {i : ℕ} (hi : i < 2 ^ k) :
    (repeatBits d k).testBit (d * i) = true := by
  induction k generalizing i with
  | zero =>
      have : i = 0 := by simpa using hi
      simp [this, repeatBits]
  | succ k ih =>
      change ((repeatBits d k ||| (repeatBits d k <<< (d * 2 ^ k))).testBit (d * i)) = true
      rw [Nat.testBit_or]
      by_cases low : i < 2 ^ k
      · simp [ih low]
      · have hle : 2 ^ k ≤ i := Nat.le_of_not_gt low
        have hlt : i - 2 ^ k < 2 ^ k := by
          rw [pow_succ] at hi
          omega
        rw [Nat.testBit_shiftLeft, ← Nat.mul_sub_left_distrib,
          decide_eq_true (Nat.mul_le_mul_left d hle), ih hlt]
        simp

-- The shift skips zero and d itself, so the marked multiples start at 2*d.
private def compositeMask : ℕ :=
  bitUnion (List.range 317) fun d =>
    if 2 ≤ d then repeatBits d (Nat.log 2 (100003 / d) + 1) <<< (2 * d) else 0

private theorem composite_bit {n : ℕ} (bound : n ≤ 100003)
    (hn : 2 ≤ n) (notPrime : ¬ n.Prime) : compositeMask.testBit n = true := by
  let d := n.minFac
  have hd : d.Prime := Nat.minFac_prime (by omega : n ≠ 1)
  have hdSmall : d < 317 := by
    by_contra! h
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) notPrime
    have hl := Nat.pow_le_pow_left h 2
    change d ^ 2 ≤ n at hsq
    omega
  obtain ⟨k, hk⟩ := Nat.minFac_dvd n
  change n = d * k at hk
  have two : 2 ≤ k := by
    by_contra! h
    interval_cases k
    · simp at hk
      omega
    · simp at hk
      exact notPrime (hk ▸ hd)
  apply (bitUnion_test _ _ _).mpr
  refine ⟨d, List.mem_range.mpr hdSmall, ?_⟩
  have hal : 2 * d ≤ n := by
    rw [hk, Nat.mul_comm 2 d]
    exact Nat.mul_le_mul_left d two
  have hdiv : k ≤ 100003 / d := (Nat.le_div_iff_mul_le hd.pos).2 (by
    rwa [Nat.mul_comm k d, ← hk])
  have hlt : k - 2 < 2 ^ (Nat.log 2 (100003 / d) + 1) :=
    (Nat.sub_le k 2).trans_lt (hdiv.trans_lt (Nat.lt_pow_succ_log_self (by decide) _))
  have heq : n - 2 * d = d * (k - 2) := by
    rw [hk, Nat.mul_comm 2 d, Nat.mul_sub_left_distrib]
  rw [if_pos hd.two_le, Nat.testBit_shiftLeft, decide_eq_true hal, heq, repeatBits_marks _ _ hlt]
  rfl

private def primeMask : ℕ :=
  (2 ^ 100004 - 1) ^^^ ((compositeMask ||| 3) % 2 ^ 100004)

private theorem primeMask_sound {n : ℕ} (bound : n ≤ 100003) (h : primeMask.testBit n = true) :
    n.Prime := by
  have hn : n < 100004 := by omega
  simp only [primeMask, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow,
    hn, decide_true, Bool.true_and, Nat.testBit_or] at h
  have hbad : compositeMask.testBit n = false ∧ (3 : ℕ).testBit n = false := by
    cases hc : compositeMask.testBit n <;> cases h3 : (3 : ℕ).testBit n <;> simp_all
  have n2 : 2 ≤ n := by
    by_contra! hlt
    interval_cases n <;> exact (by decide : ¬ (3 : ℕ).testBit _ = false) hbad.2
  by_contra composite
  exact Bool.false_ne_true (hbad.1.symm.trans (composite_bit bound n2 composite))

private def representationMask : ℕ :=
  let mask := primeMask
  bitUnion (List.range 317) fun p => if p.Prime then mask <<< p ^ 2 else 0

private theorem rep_of_bit {n : ℕ} (bound : n ≤ 100003) (h : representationMask.testBit n = true) : Rep n := by
  obtain ⟨p, _, hbit⟩ := (bitUnion_test _ _ _).mp h
  by_cases hp : p.Prime
  · rw [if_pos hp, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hbit
    exact ⟨p, n - p ^ 2, hp, primeMask_sound ((Nat.sub_le n (p ^ 2)).trans bound) hbit.2, (Nat.add_sub_of_le hbit.1).symm⟩
  · simp [hp] at hbit

private def windowMask : ℕ :=
  let mask := representationMask
  bitUnion (List.range 4) fun s => mask >>> s

private theorem window_of_bit {m : ℕ} (bound : m ≤ 100000) (h : windowMask.testBit m = true) :
    ∃ s < 4, Rep (m + s) := by
  obtain ⟨s, hs, bit⟩ := (bitUnion_test _ _ _).mp h
  rw [Nat.testBit_shiftRight, Nat.add_comm] at bit
  exact ⟨s, List.mem_range.mp hs, rep_of_bit (by have := List.mem_range.mp hs; omega) bit⟩

private def exceptions : List ℕ := [0, 1, 2, 1009, 15051, 15052, 21772]

private def exceptionMask : ℕ := bitUnion exceptions fun m => 2 ^ m

private theorem exception_of_bit {m : ℕ} (h : exceptionMask.testBit m = true) :
    m ∈ exceptions := by
  obtain ⟨t, ht, bit⟩ := (bitUnion_test _ _ _).mp h
  exact (of_decide_eq_true (Nat.testBit_two_pow ▸ bit) : t = m) ▸ ht

private def squareMask : ℕ :=
  bitUnion (List.range 52) fun j =>
    2 ^ (36 * (j + 1) ^ 2 - 2) ||| 2 ^ (36 * (j + 1) ^ 2 - 3)

private theorem square_of_bit {m : ℕ} (h : squareMask.testBit m = true) :
    ∃ k : ℕ, 0 < k ∧ (m + 2 = 36 * k ^ 2 ∨ m + 3 = 36 * k ^ 2) := by
  obtain ⟨j, _, bit⟩ := (bitUnion_test _ _ _).mp h
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, Nat.testBit_two_pow,
    decide_eq_true_eq, decide_eq_true_eq] at bit
  have positive : 0 < (j + 1) ^ 2 := pow_pos (Nat.succ_pos j) _
  have lo : 3 ≤ 36 * (j + 1) ^ 2 := by omega
  exact ⟨j + 1, Nat.succ_pos _, bit.imp (by omega) (by omega)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem full_coverage :
    (exceptionMask ||| squareMask ||| windowMask) % 2 ^ 100001 = 2 ^ 100001 - 1 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a258661_R1.H1 := by
  intro m hbound hseq hex
  have hlt : m < 100001 := by omega
  have hbit := congrArg (fun mask : ℕ => mask.testBit m) full_coverage
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, hlt, decide_true,
    Bool.true_and, Nat.testBit_or, Bool.or_eq_true] at hbit
  rcases hbit with (h | h) | h
  · have he := exception_of_bit h
    simp only [exceptions, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Nat.lt_irrefl 0 hseq.1).elim
    all_goals exact False.elim (hex (by decide))
  · exact square_of_bit h
  · obtain ⟨s, hs, hr⟩ := window_of_bit hbound h
    exact False.elim (by interval_cases s <;> first
      | exact hseq.2.1 hr
      | exact hseq.2.2.1 hr
      | exact hseq.2.2.2.1 hr
      | exact hseq.2.2.2.2 hr)
