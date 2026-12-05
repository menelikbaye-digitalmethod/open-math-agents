import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3
import Mathlib

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R3.H2.R3
-- Credit: @futurum-dev

/-! By Legendre's digit-sum formula the left side says that p divides C(2n, n), and by Kummer's theorem this means
that some position j >= 1 carries: p^j <= 2 (n mod p^j). Position 1 does not carry because 2 (n mod p) < p, and a
carry at position j is the same as a jump of the quotient: 2 floor(n / p^j) < floor(2n / p^j). A carry at j >= 2
gives p^2 <= p^j <= 2n. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3.H1 := by
  intro n p hp h1
  haveI := Fact.mk hp
  have hK := sub_one_mul_padicValNat_choose_eq_sub_sum_digits' (p := p) (k := n) (n := n)
  have hC := padicValNat_choose (p := p) (n := n + n) (k := n) (b := 2 * n + 1) (by omega)
    (lt_of_le_of_lt (Nat.log_le_self p (n + n)) (by omega))
  rw [Nat.add_sub_cancel] at hC
  have hp1 : 0 < p - 1 := by
    have := hp.two_le
    omega
  have carry : ∀ j, (p ^ j ≤ n % p ^ j + n % p ^ j ↔ 2 * (n / p ^ j) < (n + n) / p ^ j) := by
    intro j
    have hq : 0 < p ^ j := pow_pos hp.pos j
    rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hq]
    have := Nat.div_add_mod n (p ^ j)
    constructor <;> intro h <;> nlinarith
  rw [two_mul n]
  constructor
  · intro hlt
    have hpos : 0 < padicValNat p ((n + n).choose n) := by
      by_contra h0
      simp only [not_lt, Nat.le_zero] at h0
      rw [h0] at hK
      omega
    rw [hC] at hpos
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
    rw [Finset.mem_filter, Finset.mem_Ico] at hj
    have hj2 : 2 ≤ j := by
      by_contra h
      have hj1 : j = 1 := by omega
      subst hj1
      rw [pow_one] at hj
      omega
    refine ⟨?_, j, hj2, (carry j).mp hj.2⟩
    have h2 := Nat.pow_le_pow_right hp.pos hj2
    have h3 := Nat.mod_le n (p ^ j)
    omega
  · rintro ⟨_, j, hj2, hj⟩
    have hc := (carry j).mpr hj
    have hjb : j < 2 * n + 1 := by
      have h2 : j < p ^ j := Nat.lt_pow_self hp.one_lt
      have h3 := Nat.mod_le n (p ^ j)
      omega
    have hpos : 0 < padicValNat p ((n + n).choose n) := by
      rw [hC]
      exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, hjb⟩, hc⟩⟩
    have h4 := Nat.mul_pos hp1 hpos
    rw [hK] at h4
    omega
