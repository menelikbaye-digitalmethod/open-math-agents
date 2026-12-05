import OMAReductions.R_oeis_a137051_R1

/-!
# The mixed case forces two exact digit sets
Excluding the short roots and combining leading and trailing decimal positions
forces the square to use exactly 1,4,5 and the fourth power to use all five
digits. The remaining question is about this single pair of digit sets.
-/
namespace OMA.R_oeis_a137051_R1_H3_R1
open OMA.S_oeis_a137051

def H1 : Prop := ∀ r : ℕ, 0 < r → UsesDigits (r^2) → UsesDigits (r^4) →
  (Nat.digits 10 (r^2)).toFinset.card ≤ 3 → r=1 ∨ r=3 ∨ r=21 ∨
  (10000≤r ∧ (Nat.digits 10 (r^2)).toFinset = {1,4,5} ∧
    (Nat.digits 10 (r^4)).toFinset = {1,4,5,8,9})

def H2 : Prop := ∀ r : ℕ, 10000≤r → (Nat.digits 10 (r^2)).toFinset = {1,4,5} →
  (Nat.digits 10 (r^4)).toFinset ≠ {1,4,5,8,9}

theorem main : H1 → H2 → OMA.R_oeis_a137051_R1.H3 := by
  intro classify exclude r hr ha hb hc hd
  rcases classify r hr ha hb hc with h|h|h|⟨h,ha',hb'⟩
  · subst r; contradiction
  · subst r; contradiction
  · exact h
  · exact False.elim (exclude r h ha' hb')
end OMA.R_oeis_a137051_R1_H3_R1
