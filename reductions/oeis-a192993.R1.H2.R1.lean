import OMAReductions.R_oeis_a192993_R1

/-!
# Consecutive cuts in a square concatenation
If three cuts are consecutive, their three prefixes have to be 1, 16,
and 169. The two-prime length bound leaves finitely many divisor pairs for
the primitive suffix, each excluded modulo 13 or 29.
-/
namespace OMA.R_oeis_a192993_R1_H2_R1

/-- Exclude three consecutive cuts. -/
def H1 : Prop := ∀ N x y z : ℕ,
  (0<x ∧ ∃ a : ℕ, 0<a ∧ a^2*10^((Nat.digits 10 (x^2)).length)+x^2=N) →
  (0<y ∧ ∃ a : ℕ, 0<a ∧ a^2*10^((Nat.digits 10 (y^2)).length)+y^2=N) →
  (0<z ∧ ∃ a : ℕ, 0<a ∧ a^2*10^((Nat.digits 10 (z^2)).length)+z^2=N) →
  x<y → y<z → ¬10 ∣ x → (∀ k : ℕ, 2*k+2 ≤ (Nat.digits 10 (x^2)).length →
    if 5 ∣ x then 2^(2*k+1)*5^(k+1) ≤ 2*z else 5^(2*k+2) ≤ 2*z) →
  (Nat.digits 10 (y^2)).length=(Nat.digits 10 (x^2)).length+1 → (Nat.digits 10 (z^2)).length=(Nat.digits 10 (x^2)).length+2 → False

/-- Exclude triples for which one pair of cuts is farther apart. -/
def H2 : Prop := ∀ N x y z : ℕ,
  (0<x ∧ ∃ a : ℕ, 0<a ∧ a^2*10^((Nat.digits 10 (x^2)).length)+x^2=N) →
  (0<y ∧ ∃ a : ℕ, 0<a ∧ a^2*10^((Nat.digits 10 (y^2)).length)+y^2=N) →
  (0<z ∧ ∃ a : ℕ, 0<a ∧ a^2*10^((Nat.digits 10 (z^2)).length)+z^2=N) →
  x<y → y<z → ¬10 ∣ x → (∀ k : ℕ, 2*k+2 ≤ (Nat.digits 10 (x^2)).length →
    if 5 ∣ x then 2^(2*k+1)*5^(k+1) ≤ 2*z else 5^(2*k+2) ≤ 2*z) →
  ¬((Nat.digits 10 (y^2)).length=(Nat.digits 10 (x^2)).length+1 ∧ (Nat.digits 10 (z^2)).length=(Nat.digits 10 (x^2)).length+2) → False

theorem main : H1 → H2 → OMA.R_oeis_a192993_R1.H2 := by
  intro near far N x y z sx sy sz xy yz primitive bound
  by_cases h : (Nat.digits 10 (y^2)).length=(Nat.digits 10 (x^2)).length+1 ∧ (Nat.digits 10 (z^2)).length=(Nat.digits 10 (x^2)).length+2
  · exact near _ _ _ _ sx sy sz xy yz primitive bound h.1 h.2
  · exact far _ _ _ _ sx sy sz xy yz primitive bound h
end OMA.R_oeis_a192993_R1_H2_R1
