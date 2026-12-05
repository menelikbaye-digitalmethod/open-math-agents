import OMAReductions.R_oeis_a342839_R1

namespace OMA.R_oeis_a342839_R1_H1_R1

section

private lemma log_pos_of_gt {n : ℕ} (hn : 88_783 < n) : 0 < Real.log (n : ℝ) := by
  apply Real.log_pos
  exact_mod_cast (by omega : 1 < n)

private lemma dusart_of_cleared {n : ℕ} {z : ℝ} (hz : 0 < z)
    (h : (n : ℝ) * (z ^ 2 + z + 2) ≤ (Nat.primeCounting n : ℝ) * z ^ 3) :
    (n : ℝ) * (1 / z + 1 / z ^ 2 + 2 / z ^ 3) ≤ (Nat.primeCounting n : ℝ) := by
  have hz3 : 0 < z ^ 3 := pow_pos hz 3
  have heq : (n : ℝ) * (1 / z + 1 / z ^ 2 + 2 / z ^ 3) =
      ((n : ℝ) * (z ^ 2 + z + 2)) / z ^ 3 := by
    field_simp
  rw [heq, div_le_iff₀ hz3]
  exact h

end

/-- Finite Dusart range: cleared-denominator prime-counting lower bound for `88_783 < n ≤ 1_000_000`. -/
def H1 : Prop :=
  ∀ n : ℕ, 88_783 < n → n ≤ 1_000_000 →
    let z := Real.log n
    (n : ℝ) * (z ^ 2 + z + 2) ≤ (Nat.primeCounting n : ℝ) * z ^ 3

/-- Asymptotic tail: cleared-denominator prime-counting lower bound for `1_000_000 < n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1_000_000 < n →
    let z := Real.log n
    (n : ℝ) * (z ^ 2 + z + 2) ≤ (Nat.primeCounting n : ℝ) * z ^ 3

theorem main : H1 → H2 → OMA.R_oeis_a342839_R1.H1 := by
  intro h1 h2 n hn
  dsimp only
  apply dusart_of_cleared (log_pos_of_gt hn)
  by_cases hle : n ≤ 1_000_000
  · exact h1 n hn hle
  · exact h2 n (by omega)

end OMA.R_oeis_a342839_R1_H1_R1
