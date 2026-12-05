import OMAStatements.S_mo_474615
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_474615.main := by
  intro x n hn h8 h
  have t (m d : ℕ) (hd : 1 < d) (ho : d % 2 = 1) (hc : n ≡ m ^ 2 [MOD d])
      (hb : d ≤ 4 * n.sqrt + 4) : x < 4 * (n.sqrt : ℝ) + 4 := by
    have hp := Nat.minFac_prime hd.ne'
    have hv := Nat.minFac_dvd d
    have := hp.two_le
    refine lt_of_not_ge fun hx => h _ hp ?_ (le_trans ?_ hx) m (hc.of_dvd hv)
    · by_contra
      rw [show d.minFac = 2 by omega] at hv
      omega
    · exact_mod_cast (Nat.le_of_dvd (by omega) hv).trans hb
  obtain ⟨k, hk⟩ : ∃ k, k = 2 * (n.sqrt / 2) := ⟨_, rfl⟩
  have h1 := (Nat.pow_le_pow_left (show k ≤ n.sqrt by omega) 2).trans (Nat.sqrt_le' n)
  have h2 := (Nat.lt_succ_sqrt' n).trans_le (Nat.pow_le_pow_left (show n.sqrt + 1 ≤ k + 2 by omega) 2)
  have h3 : (k + 2) ^ 2 = k ^ 2 + 4 * k + 4 := by ring
  have h4 : k ^ 2 = 4 * (n.sqrt / 2) ^ 2 := by rw [hk]; ring
  by_cases h5 : k ^ 2 + 1 < n
  · exact t k (n - k ^ 2) (by omega) (by omega) (Nat.modEq_sub h1) (by omega)
  · exact t (k + 2) _ (by omega) (by omega) (Nat.modEq_sub h2.le).symm (by omega)
