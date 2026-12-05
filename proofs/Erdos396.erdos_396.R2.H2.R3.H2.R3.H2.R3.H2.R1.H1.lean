import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R3.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R2.H2.R3.H2.R3.H2.R3.H2.R1
-- Credit: @futurum-dev

/-! Kummer in two forms: a carry position j gives v_p C(2n, n) >= 1, and
(p - 1) v_p C(2n, n) = 2 s_p(n) - s_p(2n), so s_p(2n) < 2 s_p(n). -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R1.H1 := by
  rintro p n hp ⟨j, hj1, hj⟩
  haveI := Fact.mk hp
  have hp2 := hp.two_le
  have hkey := sub_one_mul_padicValNat_choose_eq_sub_sum_digits (p := p) (k := n) (n := 2 * n) (by omega)
  have h2 : 2 * n - n = n := by omega
  rw [h2] at hkey
  have key2 := Nat.factorization_choose' (p := p) (n := n) (k := n)
    (b := max (Nat.log p (n + n) + 1) (j + 1)) hp (by omega)
  have hmem : j ∈ (Finset.Ico 1 (max (Nat.log p (n + n) + 1) (j + 1))).filter
      (fun i => p ^ i ≤ n % p ^ i + n % p ^ i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj1, by omega⟩, by
      show p ^ j ≤ n % p ^ j + n % p ^ j
      omega⟩
  have hfac : 1 ≤ ((n + n).choose n).factorization p := by
    rw [key2]
    exact Finset.card_pos.mpr ⟨j, hmem⟩
  rw [Nat.factorization_def _ hp] at hfac
  have e : n + n = 2 * n := by ring
  rw [e] at hfac
  have h3 : 1 * padicValNat p (Nat.choose (2 * n) n) ≤ (p - 1) * padicValNat p (Nat.choose (2 * n) n) :=
    Nat.mul_le_mul_right _ (by omega)
  omega
