import OMAStatements.S_oeis_a118006
import Mathlib

namespace OMA.A118006proof

open OMA.S_oeis_a118006

lemma sym3 (m j : ℕ) (hj : j < 3 := by norm_num) (h : 0 < 3 * m + j := by omega) :
    symbol (3 * m + j) = image (symbol m) ⟨j, hj⟩ := by
  obtain ⟨n, hn⟩ : ∃ n, 3 * m + j = n + 1 := ⟨3 * m + j - 1, by omega⟩
  rw [hn, symbol]
  have e1 : (n + 1) / 3 = m := by omega
  have e2 : (n + 1) % 3 = j := by omega
  simp only [e1, e2]

lemma sym0 : symbol 0 = 0 := by rw [symbol]

/-- The parity invariant: `symbol k ∈ {1, 3}` exactly for odd `k`. -/
lemma J (k : ℕ) : (symbol k = 1 ∨ symbol k = 3) ↔ k % 2 = 1 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [sym0]; decide
    obtain ⟨t, j, hj, rfl⟩ : ∃ t j, j < 3 ∧ k = 3 * t + j := ⟨k / 3, k % 3, Nat.mod_lt _ (by norm_num), by omega⟩
    rw [sym3 t j hj hk]
    have := ih t (by omega)
    generalize symbol t = s at this
    interval_cases j <;> fin_cases s <;> simp_all [image] <;> omega

/-- The second invariant. -/
lemma I (m : ℕ) (hm : 1 ≤ m) :
    ((if symbol m = 1 then 1 else 0) + (if symbol (m - 1) = 2 then 1 else 0) : ℕ) = m % 2 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    obtain ⟨k, j, hj, rfl⟩ : ∃ k j, j < 3 ∧ m = 3 * k + j := ⟨m / 3, m % 3, Nat.mod_lt _ (by norm_num), by omega⟩
    have hJ := J k
    interval_cases j
    · -- m = 3k, k ≥ 1
      have hk : 1 ≤ k := by omega
      rw [sym3 k 0, show 3 * k + 0 - 1 = 3 * (k - 1) + 2 by omega,
        sym3 (k - 1) 2]
      have := ih k (by omega) hk
      generalize symbol k = s at this hJ
      generalize symbol (k - 1) = t at this
      fin_cases s <;> fin_cases t <;> simp_all [image] <;> omega
    · rw [sym3 k 1, show 3 * k + 1 - 1 = 3 * k + 0 by omega]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp [sym0, image]
      rw [sym3 k 0]
      generalize symbol k = s at hJ
      fin_cases s <;> simp_all [image] <;> omega
    · rw [sym3 k 2, show 3 * k + 2 - 1 = 3 * k + 1 by omega,
        sym3 k 1]
      generalize symbol k = s at hJ
      fin_cases s <;> simp_all [image] <;> omega

theorem a118006 : type_of% @OMA.S_oeis_a118006.main := by
  intro n
  unfold leftCoefficient previous composed periodic coefficient
  rcases Nat.lt_or_ge n 3 with h | h
  · interval_cases n
    · simp [sym0, bit]
    · rw [show (1 : ℕ) = 3 * 0 + 1 by rfl, sym3 0 1]
      simp [sym0, image, bit]
    · rw [show (2 : ℕ) = 3 * 0 + 2 by rfl, show (2 - 1 : ℕ) = 3 * 0 + 1 by rfl,
        sym3 0 2, sym3 0 1]
      simp [sym0, image, bit]
  obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < 3 ∧ n = 3 * m + r := ⟨n / 3, n % 3, Nat.mod_lt _ (by norm_num), by omega⟩
  have hm : 1 ≤ m := by omega
  have hI := I m hm
  have hJ := J m
  interval_cases r
  · rw [if_pos (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega),
      sym3 m 0, show 3 * m + 0 - 1 = 3 * (m - 1) + 2 by omega,
      show 3 * m + 0 - 2 = 3 * (m - 1) + 1 by omega, sym3 (m - 1) 2,
      sym3 (m - 1) 1]
    have hp : (3 * m + 0) % 6 = 3 * (m % 2) := by omega
    generalize symbol m = s at hI hJ
    generalize symbol (m - 1) = t at hI
    fin_cases s <;> fin_cases t <;> simp_all [image, bit] <;> omega
  · rw [if_pos (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega),
      sym3 m 1, show 3 * m + 1 - 1 = 3 * m + 0 by omega,
      show 3 * m + 1 - 2 = 3 * (m - 1) + 2 by omega, sym3 m 0,
      sym3 (m - 1) 2]
    generalize symbol m = s at hI hJ
    generalize symbol (m - 1) = t at hI
    fin_cases s <;> fin_cases t <;> simp_all [image, bit] <;> omega
  · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), if_neg (by omega),
      show (3 * m + 2 - 2) / 3 = m by omega,
      sym3 m 2, show 3 * m + 2 - 1 = 3 * m + 1 by omega,
      show 3 * m + 2 - 2 = 3 * m + 0 by omega,
      sym3 m 1, sym3 m 0]
    generalize symbol m = s at hJ
    fin_cases s <;> simp_all [image, bit] <;> omega

end OMA.A118006proof

theorem OMA.solution : type_of% @OMA.S_oeis_a118006.main := OMA.A118006proof.a118006
