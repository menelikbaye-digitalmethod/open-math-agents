import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R1.H2
-- Credit: @PetrouilFan

/-!
H1 is the step target with one substantive extra premise, `271 ∣ n`, inserted before
the bound: deleting that premise recovers the target verbatim. The listed sets all
contain 271, so the existential premise of the target hands us 271 ∣ n directly.
H2 is that proved bridge; main feeds it to H1.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R2

def H1 : Prop := ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    256 ∣ n.factorization 17 → n.factorization 17 % 8192 ≠ 4096 → n.factorization 17 % 16384 ≠ 8192 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 12 ≠ 6 → 64 ≤ padicValNat 2 n →
    (∀ d, d ∣ padicValNat 2 n / 2 → d % 8 = 1 ∨ d % 8 = 3) →
    7 ∣ n → 13 ∣ n → 103 ∣ n → ¬ 31 ∣ n → ¬ 67 ∣ n → ¬ 127 ∣ n →
    (∃ C ∈ ([{7, 13, 103, 271, 541, 4327}, {7, 13, 103, 271, 541, 8191}, {7, 13, 103, 271, 823, 1087},
      {7, 13, 103, 271, 823, 2311}] : List (Finset ℕ)),
      ∀ p ∈ C, p ∣ n) → 271 ∣ n → padicValNat 2 n ≤ B

def H2 : Prop := ∀ n : ℕ, (∃ C ∈ ([{7, 13, 103, 271, 541, 4327}, {7, 13, 103, 271, 541, 8191}, {7, 13, 103, 271, 823, 1087},
      {7, 13, 103, 271, 823, 2311}] : List (Finset ℕ)),
      ∀ p ∈ C, p ∣ n) → 271 ∣ n

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
  rintro ⟨A, hf⟩ hbr
  exact ⟨A, fun n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 =>
    hf n a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 (hbr n a15)⟩

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R2
