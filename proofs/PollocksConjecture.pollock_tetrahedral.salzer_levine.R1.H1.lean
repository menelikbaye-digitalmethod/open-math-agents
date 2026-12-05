import OMAReductions.R_PollocksConjecture_pollock_tetrahedral_salzer_levine_R1
import Mathlib

/-! Step H1: 343867 is not a sum of four tetrahedral numbers. `sOr B n` is the bitmask of the sums
of a member of `B` and one of the first `n` tetrahedral numbers; the kernel checks that bit 343867
of the four-fold sumset is clear. -/

open PollocksConjecture

def sOr (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sOr B k ||| B <<< tetrahedral k

theorem sOr_bit {B N k n : ℕ} (hk : k < n) (h : tetrahedral k ≤ N)
    (hB : B.testBit (N - tetrahedral k)) : (sOr B n).testBit N := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [sOr, Nat.testBit_lor, Nat.testBit_shiftLeft, Bool.or_eq_true]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · exact .inl (ih hk)
    · simp [h, hB]

theorem OMA.solution : OMA.R_PollocksConjecture_pollock_tetrahedral_salzer_levine_R1.H1 := by
  intro f hf
  have hT (i) : f i < 127 := by
    by_contra hc
    have : tetrahedral 127 ≤ tetrahedral (f i) := by unfold tetrahedral; gcongr <;> omega
    have := hf ▸ Finset.single_le_sum (fun j _ => Nat.zero_le (tetrahedral (f j))) (Finset.mem_univ i)
    rw [show tetrahedral 127 = 349504 by rfl] at *
    omega
  simp only [Fin.sum_univ_four] at hf
  have h : (sOr (sOr (sOr (sOr 1 127) 127) 127) 127).testBit 343867 = false := by decide +kernel
  rw [sOr_bit (hT 3) (by omega) <| sOr_bit (hT 2) (by omega) <| sOr_bit (hT 1) (by omega) <|
    sOr_bit (hT 0) (by omega) (by rw [show 343867 - _ - _ - _ - _ = 0 by omega]; rfl)] at h
  cases h
