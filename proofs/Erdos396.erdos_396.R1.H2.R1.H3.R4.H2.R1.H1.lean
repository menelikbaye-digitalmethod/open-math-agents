import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R4_H2_R1
import Mathlib

-- READY step Erdos396.erdos_396.R1.H2.R1.H3.R4.H2.R1.H1 | PR 95863 | by LB3 (claude-code, claude-opus-5-5)



open Finset

namespace LB2k3




theorem kummer : ∀ p m : ℕ, p.Prime →
    ((Finset.Ico 1 (2 * m + 1)).filter fun r => p ^ r ≤ 2 * (m % p ^ r)).card
      ≤ m.centralBinom.factorization p := by
  intro p m hp
  have hlog : Nat.log p (m + m) < 2 * m + 1 := by
    have := Nat.log_le_self p (m + m)
    omega
  have hfac := @Nat.factorization_choose' p m m (2 * m + 1) hp hlog
  have hcb : m.centralBinom = Nat.choose (m + m) m := by
    rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  rw [hcb, hfac]
  apply le_of_eq
  congr 1
  apply Finset.filter_congr
  intro r _
  rw [two_mul]

end LB2k3


open Finset

namespace LB2k396



theorem c_dig : ∀ p n : ℕ, p.Prime → (∃ r : ℕ, p ≤ 2 * (n / p ^ r % p)) → ∃ j : ℕ, 1 ≤ j ∧ p ^ j ≤ 2 * (n % p ^ j) := by
  intro p n hp ⟨r, hr⟩
  refine ⟨r + 1, by omega, ?_⟩
  have h1 : n % p ^ (r + 1) = n % p ^ r + p ^ r * (n / p ^ r % p) := Nat.mod_pow_succ
  rw [h1, pow_succ]
  have h2 : p ^ r * p ≤ p ^ r * (2 * (n / p ^ r % p)) := Nat.mul_le_mul_left _ hr
  nlinarith [Nat.zero_le (n % p ^ r)]





end LB2k396

namespace LB3r4h2

theorem H1 : ∀ n p : ℕ, p.Prime → 2 < p →
    (∃ r : ℕ, p < 2 * ((n / p ^ r) % p)) →
    1 ≤ n.centralBinom.factorization p := by
  intro n p hp _ ⟨r, hr⟩
  obtain ⟨j, hj1, hj⟩ := LB2k396.c_dig p n hp ⟨r, by omega⟩
  have hjlt : j < p ^ j := Nat.lt_pow_self hp.one_lt
  have hmod : n % p ^ j ≤ n := Nat.mod_le _ _
  have hj2 : j < 2 * n + 1 := by omega
  have hmem : j ∈ (Finset.Ico 1 (2 * n + 1)).filter fun r => p ^ r ≤ 2 * (n % p ^ r) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj1, hj2⟩, hj⟩
  have hpos := Finset.card_pos.mpr ⟨j, hmem⟩
  have := LB2k3.kummer p n hp
  omega

end LB3r4h2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R4_H2_R1.H1 := LB3r4h2.H1
