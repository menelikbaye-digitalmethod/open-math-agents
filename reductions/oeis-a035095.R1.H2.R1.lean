import OMAReductions.R_oeis_a035095_R1

/-! Remove the smallest admissible multipliers before asking for larger prime witnesses. -/

namespace OMA.R_oeis_a035095_R1_H2_R1

open OMA.S_oeis_a035095

/-- In residue class 1 modulo 3, handle the failure of the multiplier 4. -/
def H1 : Prop := ∀ q : ℕ, q.Prime → 5 ≤ q → q % 3 = 1 →
  ¬ (4*q+1).Prime → ∃ k : ℕ, 6 ≤ k ∧ k ≤ q ∧ (k*q+1).Prime

/-- In residue class 2 modulo 3, handle the failure of the multiplier 2. -/
def H2 : Prop := ∀ q : ℕ, q.Prime → 5 ≤ q → q % 3 = 2 →
  ¬ (2*q+1).Prime → ∃ k : ℕ, 6 ≤ k ∧ k ≤ q ∧ (k*q+1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a035095_R1.H2 := by
  intro one two n
  let q := Nat.nth Nat.Prime n
  have hq : q.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
  have lower := hq.two_le
  have witness (k : ℕ) (hk : k ≤ q) (hp : (k*q+1).Prime) : a n ≤ q^2+1 := by
    have hm : (k*q+1) % q = 1 := by
      rw [Nat.add_mod, show (k*q) % q = 0 from Nat.mod_eq_zero_of_dvd ⟨k, Nat.mul_comm k q⟩]
      simp [Nat.mod_eq_of_lt (show 1 < q by omega)]
    exact (csInf_le (OrderBot.bddBelow _) (show k*q+1 ∈
      {p : ℕ | p.Prime ∧ p % Nat.nth Nat.Prime n = 1} from ⟨hp,hm⟩)).trans
      (by simpa [pow_two] using Nat.succ_le_succ (Nat.mul_le_mul_right q hk))
  by_cases hsmall : q < 5
  · rcases (show q = 2 ∨ q = 3 ∨ q = 4 by omega) with h | h | h
    · exact witness 1 (by omega) (by rw [h]; decide)
    · exact witness 2 (by omega) (by rw [h]; decide)
    · rw [h] at hq
      exact ((by decide : ¬ Nat.Prime 4) hq).elim
  have hbig : 5 ≤ q := by omega
  have notzero : q % 3 ≠ 0 := by
    intro hz
    have dvd : 3 ∣ q := Nat.dvd_of_mod_eq_zero hz
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp dvd
    omega
  by_cases residue : q % 3 = 1
  · by_cases small : (4*q+1).Prime
    · exact witness 4 (by omega) small
    · obtain ⟨k, _, hk, hp⟩ := one q hq hbig residue small
      exact witness k hk hp
  · by_cases small : (2*q+1).Prime
    · exact witness 2 (by omega) small
    · obtain ⟨k, _, hk, hp⟩ := two q hq hbig (by omega) small
      exact witness k hk hp

end OMA.R_oeis_a035095_R1_H2_R1
