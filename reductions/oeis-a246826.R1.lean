import OMAStatements.S_oeis_a246826

-- Reduction oeis-a246826.R1 of A246826: n with no twin prime member strictly between
-- n^2 + n and n^2 + 3n + 2.
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a246826_R1

/-- Every n outside the eight listed ones does have a twin prime member in that gap
(the open core; it is a Brocard-type statement about twin primes between consecutive squares). -/
def H1 : Prop :=
  ∀ n : ℕ, (∀ p : ℕ, n ^ 2 + n < p → p < n ^ 2 + 3 * n + 2 →
      ¬ _root_.OMA.S_oeis_a246826.IsTwinPrimeMember p) → (n = 0 ∨ n = 10 ∨ n = 26 ∨ n = 30 ∨ n = 36 ∨ n = 136 ∨ n = 156 ∨ n = 433)

/-- None of the eight listed n has one (a finite check: the interval has 2n + 1 integers, so the
quantifier is already bounded). -/
def H2 : Prop :=
  ∀ n : ℕ, (n = 0 ∨ n = 10 ∨ n = 26 ∨ n = 30 ∨ n = 36 ∨ n = 136 ∨ n = 156 ∨ n = 433) → (∀ p : ℕ, n ^ 2 + n < p → p < n ^ 2 + 3 * n + 2 →
      ¬ _root_.OMA.S_oeis_a246826.IsTwinPrimeMember p)

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
lemma h2_true : H2 := by
  intro n hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · intro p hlo hhi
    interval_cases p <;> simp only [_root_.OMA.S_oeis_a246826.IsTwinPrimeMember] <;> norm_num
  · intro p hlo hhi
    interval_cases p <;> simp only [_root_.OMA.S_oeis_a246826.IsTwinPrimeMember] <;> norm_num
  · intro p hlo hhi
    interval_cases p <;> simp only [_root_.OMA.S_oeis_a246826.IsTwinPrimeMember] <;> norm_num
  · intro p hlo hhi
    interval_cases p <;> simp only [_root_.OMA.S_oeis_a246826.IsTwinPrimeMember] <;> norm_num
  · intro p hlo hhi
    interval_cases p <;> simp only [_root_.OMA.S_oeis_a246826.IsTwinPrimeMember] <;> norm_num
  · intro p hlo hhi
    interval_cases p <;> simp only [_root_.OMA.S_oeis_a246826.IsTwinPrimeMember] <;> norm_num
  · intro p hlo hhi
    interval_cases p <;> simp only [_root_.OMA.S_oeis_a246826.IsTwinPrimeMember] <;> norm_num
  · intro p hlo hhi
    interval_cases p <;> simp only [_root_.OMA.S_oeis_a246826.IsTwinPrimeMember] <;> norm_num

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a246826.main := by
  intro h1 h2
  ext n
  simp only [_root_.OMA.S_oeis_a246826.S, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h => h1 n h, fun h => h2 n h⟩

end OMA.R_oeis_a246826_R1
