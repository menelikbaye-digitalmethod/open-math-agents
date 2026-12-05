import OMAStatements.S_oeis_a238939

/-!
The finite check searches only decimal positions that really exist. Beyond exponent
10000, a counterexample must have no zero among its last 120 digits. The two
remaining hypotheses cover even and odd exponents with this restriction.
-/

namespace OMA.R_oeis_a238939_R2

def H1 : Prop := ∀ k : ℕ, 10000 < k → Even k →
  (∀ i < 120, (3 ^ k % 10 ^ 120) / 10 ^ i % 10 ≠ 0) →
  0 ∈ Nat.digits 10 (3 ^ k)

def H2 : Prop := ∀ k : ℕ, 10000 < k → Odd k →
  (∀ i < 120, (3 ^ k % 10 ^ 120) / 10 ^ i % 10 ≠ 0) →
  0 ∈ Nat.digits 10 (3 ^ k)

/- The digit induction is the same as in the first reduction. -/
lemma digit_mem (i : ℕ) : ∀ x : ℕ,
    10 ^ (i + 1) ≤ x → x / 10 ^ i % 10 = 0 → 0 ∈ Nat.digits 10 x := by
  induction i with
  | zero =>
    intro x hx hd
    have hx0 : 0 < x := by simp at hx; omega
    rw [Nat.digits_def' (by norm_num) hx0]
    simp only [pow_zero, Nat.div_one] at hd
    rw [hd]
    exact List.mem_cons_self
  | succ i ih =>
    intro x hx hd
    have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
    rw [Nat.digits_def' (by norm_num) hx0]
    apply List.mem_cons_of_mem
    apply ih (x / 10)
    · rw [Nat.le_div_iff_mul_le (by norm_num), ← pow_succ]
      exact hx
    · rw [Nat.div_div_eq_div_mul, ← pow_succ']
      exact hd

lemma last_digit (x i : ℕ) (hi : i < 120) :
    x / 10 ^ i % 10 = (x % 10 ^ 120) / 10 ^ i % 10 := by
  have hd : 10 ^ i * 10 ∣ 10 ^ 120 := by
    rw [← pow_succ]
    exact Nat.pow_dvd_pow 10 (by omega)
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (x % 10 ^ 120),
    Nat.mod_mod_of_dvd x hd]

lemma digit_exists (k i : ℕ) (hi : i < k / 3) : 10 ^ (i + 1) ≤ 3 ^ k := by
  calc
    10 ^ (i + 1) ≤ (3 ^ 3) ^ (i + 1) := Nat.pow_le_pow_left (by decide) _
    _ = 3 ^ (3 * (i + 1)) := by rw [pow_mul]
    _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) (by omega)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma middle_checked : (List.range' 69 9932).all (fun k =>
    let x := 3 ^ k
    let tail := x % 10 ^ 120
    (List.range 120).any (fun i => (tail / 10 ^ i % 10 == 0) && decide (10 ^ (i + 1) ≤ x))) = true := by
  decide +kernel

lemma middle (k : ℕ) (hk : 68 < k) (hupper : k ≤ 10000) :
    0 ∈ Nat.digits 10 (3 ^ k) := by
  have hc := List.all_eq_true.mp middle_checked k (List.mem_range'_1.mpr (by omega))
  obtain ⟨i, hi, hz⟩ := List.any_eq_true.mp hc
  rw [List.mem_range] at hi
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hz
  apply digit_mem i (3 ^ k) hz.2
  rw [last_digit _ _ hi]
  exact hz.1

set_option maxRecDepth 10000 in
lemma small_checked : (List.range 69).all (fun k =>
    ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 19, 23, 24, 26, 27, 28, 31, 34, 68] : List ℕ).contains k ||
      (Nat.digits 10 (3 ^ k)).contains 0) = true := by
  decide +kernel

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a238939.main := by
  intro he ho
  ext m
  constructor
  · rintro ⟨⟨k, rfl⟩, hn⟩
    refine ⟨k, ?_, rfl⟩
    have hk : k ≤ 68 := by
      by_contra! hlarge
      by_cases hupper : k ≤ 10000
      · exact hn (middle k hlarge hupper)
      have htail (i : ℕ) (hi : i < 120) : (3 ^ k % 10 ^ 120) / 10 ^ i % 10 ≠ 0 := by
        intro hz
        apply hn (digit_mem i (3 ^ k) (digit_exists k i (by omega)) ?_)
        rwa [last_digit _ _ hi]
      rcases Nat.even_or_odd k with hev | hod
      · exact hn (he k (by omega) hev htail)
      · exact hn (ho k (by omega) hod htail)
    have keep := List.all_eq_true.mp small_checked k (List.mem_range.mpr (by omega))
    rcases Bool.or_eq_true_iff.mp keep with h | h
    · simpa using h
    · exact (hn (by simpa using h)).elim
  · rintro ⟨k, hk, rfl⟩
    refine ⟨⟨k, rfl⟩, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

end OMA.R_oeis_a238939_R2
