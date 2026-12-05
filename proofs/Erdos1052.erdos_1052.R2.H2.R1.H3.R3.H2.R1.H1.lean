import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1
import Mathlib

/-!
Step Erdos1052.erdos_1052.R2.H2.R1.H3.R3.H2.R1.H1, hypothesis H1 of the pending reduction
Erdos1052.erdos_1052.R2.H2.R1.H3.R3.H2.R1. `V1 = 2` works and none of the perfect-number data is needed:
since `a` is odd, `x = 2 ^ ((a + 1) / 2)` has `x ^ 2 = 2 * 2 ^ a = -2` modulo any prime `p ∣ 2 ^ a + 1`, so `-2` is a
square modulo `p` and `p % 8` is `1` or `3`. With `p % 4 = 3` this gives `p % 8 = 3`, so `8 ∤ 1 + p`.
-/

-- uses note #248495 (josephcsoti): V1 = 2 via -2 being a square mod p (same route, sibling step).

/-- If `p` is prime, `a` odd and `p ∣ 2 ^ a + 1`, then `-2` is a square mod `p`, so `p % 8` is `1` or `3`;
with `p % 4 = 3` this forces `p % 8 = 3`. -/
lemma mod8_of_dvd (p a : ℕ) (hp : p.Prime) (ha : Odd a) (hd : p ∣ 2 ^ a + 1) (h4 : p % 4 = 3) :
    p % 8 = 3 := by
  have := Fact.mk hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at h4
  obtain ⟨m, rfl⟩ := ha
  have hz : ((2 ^ (2 * m + 1) + 1 : ℕ) : ZMod p) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    exact hd
  push_cast at hz
  have h1 : (2 : ZMod p) ^ (2 * m + 1) = -1 := eq_neg_of_add_eq_zero_left hz
  have hsq : IsSquare (-2 : ZMod p) := by
    refine ⟨2 ^ (m + 1), ?_⟩
    calc (-2 : ZMod p) = 2 * (-1) := by ring
      _ = 2 * (2 : ZMod p) ^ (2 * m + 1) := by rw [h1]
      _ = 2 ^ (m + 1) * 2 ^ (m + 1) := by ring
  rcases (ZMod.exists_sq_eq_neg_two_iff hp2).1 hsq with h | h <;> omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R1.H1 := by
  intro c _ _ _ _
  refine ⟨2, ?_⟩
  intro a S b u _ ha _ _ hS _ _ p hp h4 hd
  have h8 := mod8_of_dvd p a (hS p hp).1 ha hd h4
  by_contra hcon
  have h3 : 2 ^ 3 ∣ 1 + p :=
    (Nat.pow_dvd_pow 2 (show 3 ≤ (1 + p).factorization 2 by omega)).trans (Nat.ordProj_dvd (1 + p) 2)
  norm_num at h3
  omega
