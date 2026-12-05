import OMAStatements.S_oeis_a088276
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic
open OMA.S_oeis_a088276
-- The admissible suffix 162207 is 0 mod 3, yet one of 11, 101, 73, 137 always divides
-- 10^k+162207 (the covering of Pierre Cami, OEIS A244348). Golfed version of the original.
def fac (j : ℕ) : ℕ := if j % 2 = 1 then 11 else if j % 4 = 2 then 101 else if j % 8 = 4 then 73 else 137
lemma tab : ∀ j < 8, fac j ∣ 10 ^ j + 162207 ∧ 10 ^ 8 ≡ 1 [MOD fac j] ∧ 1 < fac j ∧ fac j ≤ 137 := by
  decide +kernel
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a088276.main) := fun ⟨h, _⟩ => by
  have c (k : ℕ) : ¬ Nat.Prime (10 ^ k + 162207) := fun h => by
    obtain ⟨d, e, l, u⟩ := tab (k % 8) (Nat.mod_lt _ (by decide))
    have : 10 ^ k + 162207 ≡ 10 ^ (k % 8) + 162207 [MOD fac (k % 8)] := by
      refine Nat.ModEq.add_right _ ?_
      calc 10 ^ k = (10 ^ 8) ^ (k / 8) * 10 ^ (k % 8) := by rw [← pow_mul, ← pow_add, Nat.div_add_mod]
        _ ≡ 1 ^ (k / 8) * 10 ^ (k % 8) [MOD fac (k % 8)] := (e.pow _).mul_right _
        _ = _ := by simp
    have q : 0 < 10 ^ k := by positivity
    rcases (Nat.dvd_prime h).1 (Nat.modEq_zero_iff_dvd.1 (this.trans (Nat.modEq_zero_iff_dvd.2 d))) with h | h <;> omega
  have := h 162207 ⟨by decide, ⟨81103, by decide⟩, by decide⟩ (by simp [entry, show ¬∃ k, eligible 162207 k from fun ⟨k, p, _⟩ => c k p])
  omega
