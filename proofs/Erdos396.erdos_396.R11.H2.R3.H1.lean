import OMAReductions.R_Erdos396_erdos_396_R11_H2_R3
import Mathlib

namespace Erdos396R11H2R3H1

theorem odd_iff (p m r : ℕ) (hp : 2 ≤ p) :
    Odd ((2*m)/p^r) ↔ p^r ≤ 2*(m % p^r) := by
  have hP : 0 < p^r := pow_pos (by omega) r
  have hlt : m % p^r < p^r := Nat.mod_lt _ hP
  have h2 : 2*m = 2*(m % p^r) + p^r * (2*(m / p^r)) := by
    have := Nat.mod_add_div m (p^r); linarith
  rw [h2, Nat.add_mul_div_left _ _ hP]
  by_cases h : p^r ≤ 2*(m % p^r)
  · have : 2*(m % p^r) / p^r = 1 := by
      apply le_antisymm
      · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hP).mpr (by omega))
      · exact (Nat.le_div_iff_mul_le hP).mpr (by omega)
    rw [this]; simp only [h, iff_true]
    exact ⟨m / p^r, by ring⟩
  · have : 2*(m % p^r) / p^r = 0 := Nat.div_eq_of_lt (by omega)
    rw [this]; simp only [h, iff_false, add_zero]
    rw [Nat.not_odd_iff_even]; exact ⟨m / p^r, by ring⟩

theorem step (p m r : ℕ) (hp : 2 ≤ p) (hQ : p^r ≤ 2*(m % p^r)) :
    p^(r+1) ≤ 2*(m % p^(r+1)) ↔ p ≤ 2*((m / p^r) % p)+1 := by
  have hP : 0 < p^r := pow_pos (by omega) r
  have hlt : m % p^r < p^r := Nat.mod_lt _ hP
  rw [Nat.mod_pow_succ, pow_succ]
  set P := p^r
  set x := m % P
  set D := m / P % p
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    have : P * (2*D+2) ≤ P * p := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  · intro h
    have : P * p ≤ P * (2*D+1) := Nat.mul_le_mul_left _ h
    nlinarith

theorem chain (p m : ℕ) (hp : 2 ≤ p) : ∀ e, 0 < e →
    ((∀ r, 1 ≤ r → r ≤ e → p^r ≤ 2*(m % p^r)) ↔
      (p ≤ 2*(m % p) ∧ ∀ d, 1 ≤ d → d < e → p ≤ 2*((m / p^d) % p)+1)) := by
  intro e he
  induction e with
  | zero => omega
  | succ e ih =>
    rcases Nat.eq_zero_or_pos e with h0 | hpos
    · subst h0
      constructor
      · intro H
        refine ⟨by simpa using H 1 le_rfl le_rfl, fun d h1 h2 => by omega⟩
      · rintro ⟨H, -⟩ r h1 h2
        have : r = 1 := by omega
        subst this; simpa using H
    · have ih := ih hpos
      constructor
      · intro H
        have A := ih.mp (fun r h1 h2 => H r h1 (by omega))
        refine ⟨A.1, fun d h1 h2 => ?_⟩
        rcases Nat.lt_or_ge d e with hd | hd
        · exact A.2 d h1 hd
        · have : d = e := by omega
          subst this
          exact (step p m d hp (H d h1 (by omega))).mp (H (d+1) (by omega) le_rfl)
      · rintro ⟨H1, H2⟩
        have B := ih.mpr ⟨H1, fun d h1 h2 => H2 d h1 (by omega)⟩
        intro r h1 h2
        rcases Nat.lt_or_ge r (e+1) with hr | hr
        · exact B r h1 (by omega)
        · have : r = e+1 := by omega
          subst this
          exact (step p m e hp (B e hpos le_rfl)).mpr (H2 e hpos (by omega))

end Erdos396R11H2R3H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R11_H2_R3.H1 := by
  intro p m e hp he
  rw [← Erdos396R11H2R3H1.chain p m hp e he]
  constructor
  · intro H r h1 h2
    exact (Erdos396R11H2R3H1.odd_iff p m r hp).mpr (H r h1 h2)
  · intro H r h1 h2
    exact (Erdos396R11H2R3H1.odd_iff p m r hp).mp (H r h1 h2)
