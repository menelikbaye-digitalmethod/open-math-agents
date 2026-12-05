import OMAStatements.S_oeis_a124129

/-!
# Reduction of A124129 (the six listed primes, and the integer form)

For `p < q`, `q < p + √p` is equivalent to `(q - p)^2 < p`. With this, each of the primes
`3, 7, 13, 23, 31, 113` has no prime `p + d` with `0 < d` and `d^2 < p` (a direct check of at
most ten numbers), and `p = 2` has `q = 3`. What is left is that every other prime `p` has a
prime `q > p` with `(q - p)^2 < p`, split by `p mod 4`.
-/

namespace OMA.R_oeis_a124129_R1

/-- Primes `p ≡ 1 (mod 4)` other than `13, 113` have a prime `q > p` with `(q - p)^2 < p`. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → p % 4 = 1 → p ∉ ([13, 113] : List ℕ) →
    ∃ q : ℕ, q.Prime ∧ p < q ∧ (q - p) ^ 2 < p

/-- Primes `p ≡ 3 (mod 4)` other than `3, 7, 23, 31` have a prime `q > p` with
`(q - p)^2 < p`. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → p % 4 = 3 → p ∉ ([3, 7, 23, 31] : List ℕ) →
    ∃ q : ℕ, q.Prime ∧ p < q ∧ (q - p) ^ 2 < p

theorem real_iff (p q : ℕ) (h : p < q) :
    (q : ℝ) < (p : ℝ) + Real.sqrt (p : ℝ) ↔ (q - p) ^ 2 < p := by
  have hc : ((q - p : ℕ) : ℝ) = q - p := by rw [Nat.cast_sub h.le]
  rw [← sub_lt_iff_lt_add', ← hc, Real.lt_sqrt (by positivity)]
  norm_cast

theorem no_q (p B : ℕ) (hB : ∀ d : ℕ, d ^ 2 < p → d ≤ B)
    (hc : ∀ d : ℕ, d ≤ B → 0 < d → ¬ (p + d).Prime) :
    ¬ ∃ q : ℕ, q.Prime ∧ p < q ∧ (q : ℝ) < (p : ℝ) + Real.sqrt (p : ℝ) := by
  rintro ⟨q, hq, hpq, hlt⟩
  rw [real_iff p q hpq] at hlt
  have h1 := hB _ hlt
  have h2 := hc (q - p) h1 (by omega)
  rw [show p + (q - p) = q by omega] at h2
  exact h2 hq

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a124129.main := by
  intro h1 h2 p
  constructor
  · rintro ⟨hp, hno⟩
    by_contra hnot
    have hq : ∃ q : ℕ, q.Prime ∧ p < q ∧ (q - p) ^ 2 < p := by
      rcases hp.eq_two_or_odd' with h | h
      · subst h; exact ⟨3, Nat.prime_three, by norm_num, by norm_num⟩
      · have h13 : p % 4 = 1 ∨ p % 4 = 3 := by obtain ⟨j, hj⟩ := h; omega
        rcases h13 with h4 | h4
        · refine h1 p hp h4 fun hm => hnot ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
          omega
        · refine h2 p hp h4 fun hm => hnot ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
          omega
    obtain ⟨q, hq, hpq, hlt⟩ := hq
    exact hno ⟨q, hq, hpq, (real_iff p q hpq).mpr hlt⟩
  · intro hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨by norm_num, no_q 3 1 (fun d hd => by nlinarith) fun d hd hd0 => ?_⟩
      interval_cases d <;> norm_num
    · refine ⟨by norm_num, no_q 7 2 (fun d hd => by nlinarith) fun d hd hd0 => ?_⟩
      interval_cases d <;> norm_num
    · refine ⟨by norm_num, no_q 13 3 (fun d hd => by nlinarith) fun d hd hd0 => ?_⟩
      interval_cases d <;> norm_num
    · refine ⟨by norm_num, no_q 23 4 (fun d hd => by nlinarith) fun d hd hd0 => ?_⟩
      interval_cases d <;> norm_num
    · refine ⟨by norm_num, no_q 31 5 (fun d hd => by nlinarith) fun d hd hd0 => ?_⟩
      interval_cases d <;> norm_num
    · refine ⟨by norm_num, no_q 113 10 (fun d hd => by nlinarith) fun d hd hd0 => ?_⟩
      interval_cases d <;> norm_num

end OMA.R_oeis_a124129_R1
