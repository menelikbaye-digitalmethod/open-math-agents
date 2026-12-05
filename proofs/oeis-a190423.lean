import OMAStatements.S_oeis_a190423

-- Problem: oeis-a190423
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a190423.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace A190423

open OMA.S_oeis_a190423

theorem not_works_two (k : ℕ) : ¬ works 2 k := by
  rintro ⟨hk, _, hprime⟩
  have hd : 2 ∣ 2 + 2 * k := ⟨k + 1, by omega⟩
  rcases (Nat.dvd_prime hprime).mp hd with h | h <;> omega

theorem not_isRecord (p : ℕ) : ¬ isRecord p := by
  rintro ⟨hp, k, hleast, hbelow⟩
  by_cases heq : p = 2
  · subst p
    exact not_works_two k hleast.1
  · have hmin := hp.two_le
    obtain ⟨j, _, hj⟩ := hbelow 2 Nat.prime_two (by omega)
    exact not_works_two j hj

theorem records_eq_empty : {p : ℕ | isRecord p} = ∅ := by
  ext p
  exact iff_false_intro (not_isRecord p)

end A190423

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a190423.main) := by
  intro hinf
  rw [A190423.records_eq_empty] at hinf
  exact hinf Set.finite_empty
