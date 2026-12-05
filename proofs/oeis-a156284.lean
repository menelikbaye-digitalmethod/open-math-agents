import OMAStatements.S_oeis_a156284
import Mathlib

open OMA.S_oeis_a156284

private lemma not_sum_pow_two_of_lt {k p q : ℕ} (hp : p ∈ A156284) (hq : q ∈ A156284)
    (hlt : q < p) (hsum : p + q = 2 ^ k) : False := by
  have hp3 : 3 ≤ p := by
    have h2 := hp.1.two_le
    rcases hp.2.1 with ⟨r, hr⟩
    omega
  have hq3 : 3 ≤ q := by
    have h2 := hq.1.two_le
    rcases hq.2.1 with ⟨r, hr⟩
    omega
  have hk3 : 3 ≤ k := by
    by_contra hk
    push Not at hk
    interval_cases k <;> omega
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hlo : 2 ^ (k - 1) < p := by omega
  have hhi : p < 2 ^ k := by omega
  have hsub : 2 ^ k - p = q := by omega
  have hsurv := hp.2.2
  rw [Survives] at hsurv
  exact hsurv k hk3 hlo hhi ⟨hsub ▸ hq.1, hsub ▸ hq.2.2⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a156284.main := by
  intro k p q hp hq hsum
  rcases lt_trichotomy q p with hlt | heq | hgt
  · exact not_sum_pow_two_of_lt hp hq hlt hsum
  · subst heq
    have hq3 : 3 ≤ q := by
      have h2 := hq.1.two_le
      rcases hq.2.1 with ⟨r, hr⟩
      omega
    have hk2 : 2 ≤ k := by
      by_contra hk
      push Not at hk
      interval_cases k <;> omega
    have hk_eq : (k - 2) + 2 = k := by omega
    have hpow : 2 ^ k = 4 * 2 ^ (k - 2) := by
      calc 2 ^ k = 2 ^ ((k - 2) + 2) := by rw [hk_eq]
        _ = 2 ^ (k - 2) * 2 ^ 2 := pow_add 2 (k - 2) 2
        _ = 4 * 2 ^ (k - 2) := by ring
    rcases hq.2.1 with ⟨r, hr⟩
    omega
  · exact not_sum_pow_two_of_lt hq hp hgt (add_comm q p ▸ hsum)
