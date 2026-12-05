import OMAReductions.R_Selfridge_selfridge_seq_conjecture_R1

-- Reduction Selfridge.selfridge_seq_conjecture.R1.H2.R1 of step Selfridge.selfridge_seq_conjecture.R1.H2
-- Credit: @Oceanswave

/-!
# Explicit Seven-Factor Lucas-Filtered Prime-Power Representation (`Selfridge`)

Unfolds `Selfridge.fermatFactors n ≤ 7` (`(2 ^ (2 ^ n) + 1).primeFactors.card ≤ 7`) in
`OMA.R_Selfridge_selfridge_seq_conjecture_R1.H2` into an explicit seven-slot prime-power
factorization `2 ^ (2 ^ n) + 1 = ∏ i : Fin 7, (ps i) ^ (es i)` for some `13 ≤ n`, incorporating
Lucas's theorem (`2 ^ (n + 2) ∣ ps i - 1` whenever `es i ≠ 0`) for every nontrivial prime factor
of `F_n`.
-/

namespace OMA.R_Selfridge_selfridge_seq_conjecture_R1_H2_R1

def H1 : Prop :=
  (∃ n : ℕ, 13 ≤ n ∧ ∃ ps es : Fin 7 → ℕ,
    (∀ i : Fin 7, (ps i).Prime ∧ (es i = 0 ∨ 2 ^ (n + 2) ∣ ps i - 1)) ∧
    2 ^ (2 ^ n) + 1 = ∏ i : Fin 7, (ps i) ^ (es i)) →
  (∃ n : ℕ, 12 < n ∧ Selfridge.fermatFactors n ≤ 7)

def H2 : Prop :=
  ∃ n : ℕ, 13 ≤ n ∧ ∃ ps es : Fin 7 → ℕ,
    (∀ i : Fin 7, (ps i).Prime ∧ (es i = 0 ∨ 2 ^ (n + 2) ∣ ps i - 1)) ∧
    2 ^ (2 ^ n) + 1 = ∏ i : Fin 7, (ps i) ^ (es i)

theorem main : H1 → H2 → OMA.R_Selfridge_selfridge_seq_conjecture_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Selfridge_selfridge_seq_conjecture_R1_H2_R1
