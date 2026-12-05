import OMAReductions.R_OeisA69922_conjecture_R1

/-!
# OeisA69922.conjecture.R1.H2: split by parity of `n` and reduce to prime offset

Reduces `OMA.R_OeisA69922_conjecture_R1.H2` (`∀ n, 9 < n → 1 ≤ OeisA69922.a n`)
by splitting `n > 9` according to parity (`n % 2 = 0` vs `n % 2 = 1`) and
requiring a prime offset `k ≤ n ^ 2` of opposite parity to `n ^ n` (with `2 ≤ k`
when `n` is odd, since `k = 0` gives a composite `n ^ n` for `n > 9`).
-/

namespace OMA.R_OeisA69922_conjecture_R1_H2_R1

private lemma one_le_a_of_prime_offset {n k : ℕ} (hk : k ≤ n ^ 2) (hp : (n ^ n + k).Prime) :
    1 ≤ OeisA69922.a n := by
  unfold OeisA69922.a
  exact Finset.card_pos.mpr ⟨n ^ n + k, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨Nat.le_add_right _ _, Nat.add_le_add_left hk _⟩, hp⟩⟩

/-- Even `n > 9`: there is an odd offset `k ≤ n ^ 2` such that `n ^ n + k` is prime. -/
def H1 : Prop :=
  ∀ n : ℕ, 9 < n → n % 2 = 0 → ∃ k : ℕ, k ≤ n ^ 2 ∧ k % 2 = 1 ∧ (n ^ n + k).Prime

/-- Odd `n > 9`: there is an even offset `2 ≤ k ≤ n ^ 2` such that `n ^ n + k` is prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 9 < n → n % 2 = 1 → ∃ k : ℕ, 2 ≤ k ∧ k ≤ n ^ 2 ∧ k % 2 = 0 ∧ (n ^ n + k).Prime

theorem main : H1 → H2 → OMA.R_OeisA69922_conjecture_R1.H2 := by
  intro h1 h2 n hn
  rcases Nat.mod_two_eq_zero_or_one n with hpar | hpar
  · obtain ⟨k, hk, _, hp⟩ := h1 n hn hpar
    exact one_le_a_of_prime_offset hk hp
  · obtain ⟨k, _, hk, _, hp⟩ := h2 n hn hpar
    exact one_le_a_of_prime_offset hk hp

end OMA.R_OeisA69922_conjecture_R1_H2_R1
