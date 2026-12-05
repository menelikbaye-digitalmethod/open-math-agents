import OMAStatements.S_oeis_a337924

-- Reduction oeis-a337924.R1 of A337924: odd x such that every x = p + 2q with p, q prime has
-- x + 2p and x + 2q both composite.
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a337924_R1

/-- Every odd number outside the five listed ones admits a representation x = p + 2q with p and q
prime for which x + 2p or x + 2q is prime (the open core). -/
def H1 : Prop :=
  ∀ x : ℕ, (Odd x ∧ ∀ p q : ℕ, p.Prime → q.Prime → x = p + 2 * q →
      ¬ (x + 2 * p).Prime ∧ ¬ (x + 2 * q).Prime) → (x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 59 ∨ x = 151)

/-- Each of the five listed numbers really has the property (a finite check: x = p + 2q forces
q at most x / 2 and determines p). -/
def H2 : Prop :=
  ∀ x : ℕ, (x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 59 ∨ x = 151) → (Odd x ∧ ∀ p q : ℕ, p.Prime → q.Prime → x = p + 2 * q →
      ¬ (x + 2 * p).Prime ∧ ¬ (x + 2 * q).Prime)

set_option maxHeartbeats 1000000 in
lemma h2_true : H2 := by
  intro x hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · refine ⟨by norm_num, ?_⟩
    intro p q hp hq hpq
    have hpv : p = 1 - 2 * q := by omega
    subst hpv
    have hqb : q ≤ 0 := by omega
    interval_cases q <;> revert hp hq <;> norm_num
  · refine ⟨by norm_num, ?_⟩
    intro p q hp hq hpq
    have hpv : p = 3 - 2 * q := by omega
    subst hpv
    have hqb : q ≤ 1 := by omega
    interval_cases q <;> revert hp hq <;> norm_num
  · refine ⟨by norm_num, ?_⟩
    intro p q hp hq hpq
    have hpv : p = 5 - 2 * q := by omega
    subst hpv
    have hqb : q ≤ 2 := by omega
    interval_cases q <;> revert hp hq <;> norm_num
  · refine ⟨by norm_num, ?_⟩
    intro p q hp hq hpq
    have hpv : p = 59 - 2 * q := by omega
    subst hpv
    have hqb : q ≤ 29 := by omega
    interval_cases q <;> revert hp hq <;> norm_num
  · refine ⟨by norm_num, ?_⟩
    intro p q hp hq hpq
    have hpv : p = 151 - 2 * q := by omega
    subst hpv
    have hqb : q ≤ 75 := by omega
    interval_cases q <;> revert hp hq <;> norm_num

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a337924.main := by
  intro h1 h2
  ext x
  simp only [Set.mem_setOf_eq, Finset.coe_insert, Set.mem_insert_iff, Finset.coe_singleton,
    Set.mem_singleton_iff]
  exact ⟨fun h => h1 x h, fun h => h2 x h⟩

end OMA.R_oeis_a337924_R1
