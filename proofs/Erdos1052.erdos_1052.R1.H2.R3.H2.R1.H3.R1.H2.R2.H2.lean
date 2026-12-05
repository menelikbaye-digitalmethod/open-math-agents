import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R1_H2_R2

-- Credit: @quenzburn
-- Proof adapted from the merged proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R3.H2.R2.H2 (credit there: @cristian-frunze, PR #64620); same statement.
import Mathlib

-- Mod-4 and mod-8 laws for the 2-adic valuation of p + 1 and 1 + q ^ e (q an odd prime).
-- Unitary perfectness is not needed.

namespace D1R20

theorem le_fact_two_of_dvd {x k : ℕ} (hx : x ≠ 0) (h : 2 ^ k ∣ x) : k ≤ x.factorization 2 :=
  (Nat.prime_two.pow_dvd_iff_le_factorization hx).mp h

theorem fact_two_eq_one {x : ℕ} (h : x % 4 = 2) : x.factorization 2 = 1 := by
  have hx : x ≠ 0 := by omega
  apply le_antisymm
  · by_contra hc
    have h4 : 2 ^ 2 ∣ x := (Nat.prime_two.pow_dvd_iff_le_factorization hx).mpr (by omega)
    omega
  · exact le_fact_two_of_dvd hx (by omega)

theorem odd_sq_mod_four {q : ℕ} (hq : q % 2 = 1) (e : ℕ) : (q ^ (2 * e)) % 4 = 1 := by
  have h2 : q ^ 2 % 4 = 1 := by
    have : q % 4 = 1 ∨ q % 4 = 3 := by omega
    rcases this with h | h <;> simp [Nat.pow_mod, h]
  rw [pow_mul, Nat.pow_mod, h2, one_pow]; rfl

end D1R20

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R3_H2_R1_H3_R1_H2_R2.H2 := by
  intro n _
  have hodd : ∀ q ∈ n.primeFactors.erase 2, q % 2 = 1 := by
    intro q hq
    rw [Finset.mem_erase, Nat.mem_primeFactors] at hq
    exact Nat.odd_iff.mp (hq.2.1.odd_of_ne_two hq.1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p _ _ h
    exact D1R20.le_fact_two_of_dvd (by omega) (by norm_num; omega)
  · intro p _ _ h
    exact D1R20.le_fact_two_of_dvd (by omega) (by norm_num; omega)
  · intro q _ h
    apply D1R20.fact_two_eq_one
    have : q ^ n.factorization q % 4 = 1 := by
      rw [Nat.pow_mod, h, one_pow]; rfl
    omega
  · intro q hq h
    apply D1R20.fact_two_eq_one
    obtain ⟨e, he⟩ := h
    have : q ^ n.factorization q % 4 = 1 := by
      rw [he, ← two_mul]
      exact D1R20.odd_sq_mod_four (hodd q hq) e
    omega
