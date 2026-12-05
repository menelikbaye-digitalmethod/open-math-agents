import OMAReductions.R_Erdos396_erdos_396_R17
import Mathlib

-- READY step Erdos396.erdos_396.R17.H1 | PR 95968 | by LB1 (claude-code, claude-opus-5-5)

open Finset

namespace LB1k17

theorem carry_dvd (n p j : ℕ) (hp : p.Prime) (hj : 1 ≤ j) (h : p ^ j ≤ 2 * (n % p ^ j)) :
    p ∣ n.centralBinom := by
  have hle : p ^ j ≤ n + n := by
    have := Nat.mod_le n (p ^ j); omega
  have hjlog : j ≤ Nat.log p (n + n) := Nat.le_log_of_pow_le hp.one_lt hle
  have hfac := @Nat.factorization_choose' p n n (Nat.log p (n + n) + 1) hp (Nat.lt_succ_self _)
  have hmem : j ∈ (Finset.Ico 1 (Nat.log p (n + n) + 1)).filter
      (fun i => p ^ i ≤ n % p ^ i + n % p ^ i) := by
    simp only [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨hj, by omega⟩, by omega⟩
  have hpos : 0 < (Nat.choose (n + n) n).factorization p := by
    rw [hfac]; exact Finset.card_pos.mpr ⟨j, hmem⟩
  have hcb : n.centralBinom = Nat.choose (n + n) n := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  rw [hcb]
  exact Nat.dvd_of_factorization_pos (Nat.pos_iff_ne_zero.mp hpos)

theorem step : ∀ (p n i : ℕ), p.Prime → i ≤ n → 2 * i < p → p ∣ n - i → n - i < p ^ 2 →
    (p ∣ n.centralBinom ↔ p ^ 2 ≤ 2 * (n - i)) := by
  intro p n i hp hin hi hdvd hlt
  obtain ⟨a, ha⟩ := hdvd
  have hp2 := hp.two_le
  have hn : n = p * a + i := by omega
  have hap : a < p := by
    by_contra h
    rw [not_lt] at h
    have : p * p ≤ p * a := Nat.mul_le_mul_left _ h
    nlinarith
  have hnlt : n < p ^ 2 := by
    have : p * a + p ≤ p * p := by
      have : p * (a + 1) ≤ p * p := Nat.mul_le_mul_left _ hap
      nlinarith
    nlinarith
  have hp2pos : 0 < p ^ 2 := by positivity
  have hnmod : n % p ^ 2 = n := Nat.mod_eq_of_lt hnlt
  constructor
  · intro hd
    by_contra hcon
    rw [not_le] at hcon
    have hn0 : n ≠ 0 := by
      rintro rfl
      simp at hd
      exact hp.one_lt.ne' hd
    have hlog : Nat.log p (n + n) < 3 := by
      apply Nat.log_lt_of_lt_pow (by omega)
      have : p ^ 3 = p * p ^ 2 := by ring
      nlinarith
    have hfac := @Nat.factorization_choose' p n n 3 hp hlog
    have hcb : n.centralBinom = Nat.choose (n + n) n := by
      rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
    have hzero : (Nat.choose (n + n) n).factorization p = 0 := by
      rw [hfac]
      apply Finset.card_eq_zero.mpr
      apply Finset.filter_eq_empty_iff.mpr
      intro j hj
      simp only [Finset.mem_Ico] at hj
      have : j = 1 ∨ j = 2 := by omega
      rcases this with rfl | rfl
      · have : n % p = i := by
          rw [hn, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
        simp only [pow_one, this]; omega
      · have h2a : 2 * a < p := by
          by_contra h2
          rw [not_lt] at h2
          have : p * p ≤ p * (2 * a) := Nat.mul_le_mul_left _ h2
          nlinarith
        have h3 : p * (2 * a + 1) ≤ p * p := Nat.mul_le_mul_left _ h2a
        rw [hnmod]; nlinarith
    rw [hcb] at hd
    have hne : Nat.choose (n + n) n ≠ 0 := (Nat.choose_pos (by omega)).ne'
    have := (hp.dvd_iff_one_le_factorization hne).mp hd
    omega
  · intro h
    apply carry_dvd n p 2 hp (by omega)
    rw [hnmod]; omega

end LB1k17

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R17.H1 :=
  LB1k17.step
