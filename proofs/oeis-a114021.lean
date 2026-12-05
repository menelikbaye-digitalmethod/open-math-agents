import OMAStatements.S_oeis_a114021
import Mathlib

/-! Disproof for OEIS A114021: the claim fails at n = 39. Since sqrt 39 < 7, a semiprime m in the
interval would satisfy 40 <= m <= 45, but 40, 42, 44, 45 have at least three prime factors and
41, 43 are prime, so none of them is a product of two primes.
Credit: Sudharsan Rajendiran -/

namespace OMA.P114021
open OMA.S_oeis_a114021

lemma no_semi (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (h1 : 40 ≤ p * q) (h2 : p * q ≤ 45) :
    False := by
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hpl : p ≤ 22 := by nlinarith
  have hql : q ≤ 22 := by nlinarith
  interval_cases p <;> norm_num at hp <;> interval_cases q <;> first | omega | norm_num at hq

end OMA.P114021

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a114021.main) := by
  intro h
  obtain ⟨m, ⟨p, q, hp, hq, rfl⟩, h1, h2⟩ := h 39 (by norm_num)
  have hs : Real.sqrt (39 : ℕ) < 7 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h1' : 39 < p * q := by exact_mod_cast h1
  have h2' : ((p * q : ℕ) : ℝ) < 46 := by
    have : ((39 : ℕ) : ℝ) = 39 := by norm_num
    linarith
  have h2'' : p * q < 46 := by exact_mod_cast h2'
  exact OMA.P114021.no_semi p q hp hq (by omega) (by omega)
