import OMAStatements.S_oeis_a216495

-- Reduction oeis-a216495.R1 of A216495: primes p with p - d and p - 2 * d prime for some d > 0.
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a216495_R1

/-- Every prime above 37 heads a decreasing three-term arithmetic progression of primes
(the open core of the conjecture). -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 37 < p → _root_.OMA.S_oeis_a216495.IsTerm p

/-- Below 38 the exceptions are exactly the five listed (a finite check). -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p < 38 →
    (¬ _root_.OMA.S_oeis_a216495.IsTerm p ↔
      (p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 13 ∨ p = 37))

lemma prime_lt38 {p : ℕ} (hp : p.Prime) (h : p < 38) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 23 ∨ p = 29 ∨
      p = 31 ∨ p = 37 := by
  have h2 := hp.two_le
  interval_cases p <;> revert hp <;> norm_num

/-- None of 2, 3, 5, 13, 37 heads such a progression. -/
lemma not_term {p : ℕ} (hr : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 13 ∨ p = 37) :
    ¬ _root_.OMA.S_oeis_a216495.IsTerm p := by
  rintro ⟨hp, d, hd, h1, h2⟩
  have hb1 := h1.two_le
  have hb2 := h2.two_le
  have hple : p ≤ 37 := by rcases hr with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hdle : d ≤ 17 := by omega
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> interval_cases d <;> revert h1 h2 <;> norm_num

lemma h2_true : H2 := by
  intro p hp hlt
  constructor
  · intro hnt
    rcases prime_lt38 hp hlt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact absurd ⟨by norm_num, 2, by norm_num, by norm_num, by norm_num⟩ hnt
    · exact absurd ⟨by norm_num, 4, by norm_num, by norm_num, by norm_num⟩ hnt
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact absurd ⟨by norm_num, 6, by norm_num, by norm_num, by norm_num⟩ hnt
    · exact absurd ⟨by norm_num, 6, by norm_num, by norm_num, by norm_num⟩ hnt
    · exact absurd ⟨by norm_num, 6, by norm_num, by norm_num, by norm_num⟩ hnt
    · exact absurd ⟨by norm_num, 6, by norm_num, by norm_num, by norm_num⟩ hnt
    · exact absurd ⟨by norm_num, 12, by norm_num, by norm_num, by norm_num⟩ hnt
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · exact not_term

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a216495.main := by
  intro h1 h2
  ext p
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hp, hnt⟩
    by_cases hlt : p < 38
    · exact (h2 p hp hlt).1 hnt
    · exact absurd (h1 p hp (by omega)) hnt
  · intro hr
    have hp : p.Prime := by rcases hr with rfl | rfl | rfl | rfl | rfl <;> norm_num
    have hlt : p < 38 := by rcases hr with rfl | rfl | rfl | rfl | rfl <;> norm_num
    exact ⟨hp, (h2 p hp hlt).2 hr⟩

end OMA.R_oeis_a216495_R1
