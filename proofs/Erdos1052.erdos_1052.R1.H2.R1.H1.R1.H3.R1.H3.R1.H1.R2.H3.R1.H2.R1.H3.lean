import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H3_R1_H2_R1
import Mathlib

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_pow_dvd_of_odd_mul)

private theorem separateFactors {a b p q : ℕ} (rel : a.Coprime b) (primeP : p.Prime)
    (leftDiv : p ∣ a) (rightDiv : q ∣ b) : p ≠ q := by
  rintro rfl
  exact primeP.ne_one (Nat.eq_one_of_dvd_coprimes rel leftDiv rightDiv)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R2_H3_R1_H2_R1.H3 := by
  refine ⟨0, ?_⟩
  intro n _ S _ _ room budget includePrime _ _ _ _ _ _ exponent mem257 _
  exfalso
  let u : ℕ := 278174343833594068481
  let v : ℕ := 18211911279109580438028380542026088481
  let w : ℕ := (2 ^ 2056 + 1) / (257 ^ 2 * u * v)
  have seed : 2 ^ 2056 + 1 ∣ 2 ^ padicValNat 2 n + 1 := by
    simpa only [Nat.add_comm 1] using
      (one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 2056) exponent)
  obtain ⟨i, pi, di, ri⟩ := exists_prime_mod3 u (by decide +kernel)
  obtain ⟨j, pj, dj, rj⟩ := exists_prime_mod3 v (by decide +kernel)
  obtain ⟨k, pk, dk, rk⟩ := exists_prime_mod3 w (by decide +kernel)
  have iu := includePrime i pi ri ((di.trans (by decide +kernel : u ∣ 2^2056+1)).trans seed)
  have jv := includePrime j pj rj ((dj.trans (by decide +kernel : v ∣ 2^2056+1)).trans seed)
  have kw := includePrime k pk rk ((dk.trans (by decide +kernel : w ∣ 2^2056+1)).trans seed)
  have i0 : i ≠ 257 := separateFactors (by decide +kernel : u.Coprime 257) pi di dvd_rfl
  have j0 : j ≠ 257 := separateFactors (by decide +kernel : v.Coprime 257) pj dj dvd_rfl
  have k0 : k ≠ 257 := separateFactors (by decide +kernel : w.Coprime 257) pk dk dvd_rfl
  have ij := separateFactors (by decide +kernel : u.Coprime v) pi di dj
  have ik := separateFactors (by decide +kernel : u.Coprime w) pi di dk
  have jk := separateFactors (by decide +kernel : v.Coprime w) pj dj dk
  have sub : ({i,j,k,257} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have four := Finset.card_le_card sub
  simp [ij, ik, jk, i0, j0, k0] at four
  let weight (z : ℕ) : ℚ := (z + 1) / ((z : ℚ) - 2 - S.card)
  have heavy (z : ℕ) (hz : z ∈ S) : 1 ≤ weight z := by
    have clearance : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast room z hz
    apply (le_div_iff₀ (by linarith : (0 : ℚ) < z - 2 - S.card)).mpr
    linarith
  have rest : 1 ≤ ∏ z ∈ S.erase 257, weight z :=
    Finset.one_le_prod fun z hz => heavy z (Finset.mem_of_mem_erase hz)
  have single : weight 257 ≤ 41 / 40 := calc
    weight 257 ≤ (∏ z ∈ S.erase 257, weight z) * weight 257 :=
      le_mul_of_one_le_left (by linarith [heavy 257 mem257]) rest
    _ = ∏ z ∈ S, weight z := Finset.prod_erase_mul _ _ mem257
    _ ≤ _ := budget
  have lim : (S.card : ℚ) + 3 ≤ 257 := by exact_mod_cast room 257 mem257
  have low : (4 : ℚ) ≤ S.card := by exact_mod_cast four
  change ((257 : ℚ) + 1) / (257 - 2 - S.card) ≤ 41 / 40 at single
  have := (div_le_iff₀ (by linarith : (0 : ℚ) < 257 - 2 - S.card)).mp single
  linarith
