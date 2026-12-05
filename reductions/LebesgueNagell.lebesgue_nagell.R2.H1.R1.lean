import OMAReductions.R_LebesgueNagell_lebesgue_nagell_R2

namespace OMA.R_LebesgueNagell_lebesgue_nagell_R2_H1_R1

def H1 : Prop := ∀ (p : ℕ) (x y : ℤ), p.Prime → Odd p → p < 17 → 1 < y →
    x ^ 2 - 2 ≠ y ^ p

def H2 : Prop := ∀ (p : ℕ) (x y : ℤ), p.Prime → Odd p → 911 < p → 1 < y →
    x ^ 2 - 2 ≠ y ^ p

def H3 : Prop := ∀ (p : ℕ) (x y : ℤ), p.Prime → Odd p →
    p % 24 ∉ ([13, 17, 19, 23] : List ℕ) → 1 < y →
    x ^ 2 - 2 ≠ y ^ p

theorem main : H1 → H2 → H3 → OMA.R_LebesgueNagell_lebesgue_nagell_R2.H1 := by
  intro small large residue p x y hp hodd hcases hy
  rcases hcases with hsmall | hrest
  · exact small p x y hp hodd hsmall hy
  rcases hrest with hlarge | hresidue
  · exact large p x y hp hodd hlarge hy
  · exact residue p x y hp hodd hresidue hy

end OMA.R_LebesgueNagell_lebesgue_nagell_R2_H1_R1
