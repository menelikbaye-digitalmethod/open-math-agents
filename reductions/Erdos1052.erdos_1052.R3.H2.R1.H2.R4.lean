import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1
import Mathlib

/-!
H1 says that for a unitary perfect number with positive 2-adic valuation a,
the odd number 2^a+1 divides its odd part n/2^a. H2 retains boundedness of
that odd part when n has at least four distinct prime factors. The divisor
bound then bounds 2^a, hence a. The divisibility proof is adapted from the
weed1231 companion on the distinct parent R3.H2.R1.H2.R2.H2; its product
formula lemmas credit adammcarter. All credit is preserved in the proof.
-/
-- Credit: @weed1231

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 0 < padicValNat 2 n →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n

def H2 : Prop :=
  ∃ M : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ n.primeFactors.card →
    n / 2 ^ padicValNat 2 n ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R1.H2 := by
  rintro h1 ⟨M, hM⟩
  refine ⟨M, ?_⟩
  intro n hn hc
  have hm := hM n hn hc
  by_cases ha : padicValNat 2 n = 0
  · omega
  have hd := h1 n hn (Nat.pos_of_ne_zero ha)
  have hpos : 0 < n / 2 ^ padicValNat 2 n :=
    Nat.div_pos (Nat.le_of_dvd hn.2 pow_padicValNat_dvd) (by positivity)
  have hle := Nat.le_of_dvd hpos hd
  have hlt : padicValNat 2 n < 2 ^ padicValNat 2 n := Nat.lt_two_pow_self
  omega

end OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R4
