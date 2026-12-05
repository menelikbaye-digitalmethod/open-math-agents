import OMAStatements.S_oeis_a365060

-- Problem: A365060 disproof: the next-term set omits positivity, so a(2) = 0
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a365060.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_oeis_a365060

namespace A365060

lemma sopf_two : sopf 2 = 2 := by
  simp [sopf, Nat.prime_two.primeFactors]

lemma a_two : a 2 = 0 := by
  change sInf {m : ℕ | m ∉ ([2] : List ℕ) ∧ 1 < Nat.gcd m (sopf 2)} = 0
  apply Nat.le_zero.mp
  apply Nat.sInf_le
  change 0 ∉ ([2] : List ℕ) ∧ 1 < Nat.gcd 0 (sopf 2)
  rw [sopf_two]
  decide

end A365060

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a365060.main) := by
  intro h
  have h₂ : 2 ≤ a 2 := h.1 (show 2 ∈ {n : ℕ | 1 ≤ n} by decide)
  rw [A365060.a_two] at h₂
  exact (by decide : ¬ 2 ≤ (0 : ℕ)) h₂
