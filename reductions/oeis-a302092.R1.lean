import OMAStatements.S_oeis_a302092

-- Reduction oeis-a302092.R1 of A302092: product of the n-th Bell number and its reversal.
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The conjecture is that 4 and 25 are the only semiprimes in the sequence. The split is the
-- witness/exclusion seam: H2 is the finite half, that 4 and 25 really are semiprime terms
-- (Bell 2 = 2 gives 2 * 2 = 4, Bell 3 = 5 gives 5 * 5 = 25), and is proved here; H1 is the
-- open half, that the sequence has no other semiprime term.

namespace OMA.R_oeis_a302092_R1

/-- The open half: no term outside `{4, 25}` is a semiprime. -/
def H1 : Prop :=
  ∀ x : ℕ, ((∃ n, _root_.OMA.S_oeis_a302092.a n = x) ∧
    _root_.OMA.S_oeis_a302092.IsSemiprime x) → x = 4 ∨ x = 25

/-- The finite half: 4 and 25 are semiprime terms. -/
def H2 : Prop :=
  ((∃ n, _root_.OMA.S_oeis_a302092.a n = 4) ∧ _root_.OMA.S_oeis_a302092.IsSemiprime 4) ∧
  ((∃ n, _root_.OMA.S_oeis_a302092.a n = 25) ∧ _root_.OMA.S_oeis_a302092.IsSemiprime 25)

/-- Bell 3 = 5, by one step of the Bell recurrence. -/
lemma bell_three : Nat.bell 3 = 5 := by
  have e : Finset.Iic 2 = ({0, 1, 2} : Finset ℕ) := Finset.eq_of_veq rfl
  have h0 : (0 : ℕ) ∉ ({1, 2} : Finset ℕ) := by decide
  have h1 : (1 : ℕ) ∉ ({2} : Finset ℕ) := by decide
  rw [show (3 : ℕ) = 2 + 1 from rfl, Nat.bell_succ, e,
    Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_singleton]
  norm_num [Nat.bell_two, Nat.bell_one, Nat.bell_zero]

/-- H2 is a finite check, with the witnesses `n = 2` and `n = 3`. -/
lemma h2_true : H2 := by
  have hs4 : Nat.primeFactorsList 4 = List.replicate 2 2 := by
    have h : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [h, Nat.Prime.primeFactorsList_pow Nat.prime_two]
  have hs25 : Nat.primeFactorsList 25 = List.replicate 2 5 := by
    have h : (25 : ℕ) = 5 ^ 2 := by norm_num
    rw [h, Nat.Prime.primeFactorsList_pow (by norm_num)]
  refine ⟨⟨⟨2, ?_⟩, ?_⟩, ⟨⟨3, ?_⟩, ?_⟩⟩
  · simp [_root_.OMA.S_oeis_a302092.a, _root_.OMA.S_oeis_a302092.reverseDigits]
  · simp [_root_.OMA.S_oeis_a302092.IsSemiprime, hs4]
  · simp [_root_.OMA.S_oeis_a302092.a, _root_.OMA.S_oeis_a302092.reverseDigits, bell_three]
  · simp [_root_.OMA.S_oeis_a302092.IsSemiprime, hs25]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a302092.main := by
  intro h1 h2
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    exact h1 x hx
  · rintro (rfl | rfl)
    · exact h2.1
    · exact h2.2

end OMA.R_oeis_a302092_R1
