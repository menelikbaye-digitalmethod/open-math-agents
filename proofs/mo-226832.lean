import OMAStatements.S_mo_226832
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_226832.main := by
  intro a b c ha hb hc hab hca
  obtain ⟨m, rfl⟩ := hb
  obtain ⟨j, rfl⟩ := hc
  obtain ⟨t, ht⟩ := ha
  have h1 : 2 * m + 1 - (j + j) - 1 = 2 * (m - j) := by omega
  have h2 : a - 2 * (j + j) = 2 * (t - 2 * j) + 1 := by omega
  rw [h1, h2]
  rcases Nat.eq_zero_or_pos (m - j) with h0 | hpos
  · rw [h0]; simp
  · obtain ⟨r, hr⟩ : ∃ r, m - j = r + 1 := ⟨m - j - 1, by omega⟩
    rw [hr]
    have key := Nat.add_one_mul_choose_eq (2 * r + 1) (2 * (t - 2 * j))
    have e : 2 * (r + 1) = 2 * r + 1 + 1 := by ring
    rw [e]
    have hdiv : 2 ∣ (2 * r + 1 + 1).choose (2 * (t - 2 * j) + 1) * (2 * (t - 2 * j) + 1) := by
      rw [← key]; exact ⟨(r + 1) * (2 * r + 1).choose (2 * (t - 2 * j)), by ring⟩
    have hcop : Nat.Coprime 2 (2 * (t - 2 * j) + 1) := by
      exact (Nat.prime_two.coprime_iff_not_dvd).2 (by omega)
    exact hcop.dvd_of_dvd_mul_right hdiv
